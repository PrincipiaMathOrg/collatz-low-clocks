import Collatz.Ledger.OddBlockSums

/-! # Locating a carry from a single changed count -/

namespace CollatzConjecture.OddBlock
open Finset
noncomputable section
set_option maxHeartbeats 3000000

variable {q N t i : ℕ} {A B S : Finset ℕ}

/-- An orientation of a last index where two subsets differ. -/
def Last (A B : Finset ℕ) (i : ℕ) : Prop :=
  i ∈ A \ B ∧ (∀ j ∈ A \ B, j ≤ i) ∧ (∀ j ∈ B \ A, j < i)

theorem last_index (ha : A.card = 4) (hb : B.card = 4) (hne : A ≠ B) :
    ∃ i > 0, Last A B i ∨ Last B A i := by
  have pa : (A \ B).Nonempty := by
    by_contra h
    apply hne
    exact eq_of_subset_of_card_le
      (fun j hj => by by_contra hj'; exact h ⟨j,mem_sdiff.mpr ⟨hj,hj'⟩⟩) (by omega)
  have pb : (B \ A).Nonempty := by
    by_contra h
    apply hne
    symm
    exact eq_of_subset_of_card_le
      (fun j hj => by by_contra hj'; exact h ⟨j,mem_sdiff.mpr ⟨hj,hj'⟩⟩) (by omega)
  let a := (A \ B).max' pa
  let b := (B \ A).max' pb
  have ma : a ∈ A \ B := max'_mem _ _
  have mb : b ∈ B \ A := max'_mem _ _
  have na : a ≠ b := by
    intro e
    exact (mem_sdiff.mp mb).2 (e ▸ (mem_sdiff.mp ma).1)
  rcases lt_or_gt_of_ne na with h|h
  · exact ⟨b,by omega,Or.inr ⟨mb,fun j hj => le_max' _ _ hj,
      fun j hj => lt_of_le_of_lt (le_max' _ _ hj) h⟩⟩
  · exact ⟨a,by omega,Or.inl ⟨ma,fun j hj => le_max' _ _ hj,
      fun j hj => lt_of_le_of_lt (le_max' _ _ hj) h⟩⟩

namespace Rows

variable (r : Rows q N)

/-- The first change across index order on one row. -/
def jump (t i : ℕ) : Prop :=
  r.J t i ≠ r.J t 0 ∧ ∀ j < i, r.J t j = r.J t 0

def cluster (t : ℕ) : Prop :=
  2 ≤ t ∧ ¬r.flat (t-2) ∧ ¬r.flat t ∧ ¬r.flat (t+2)

theorem unit_gap (ha : Four q A) (hb : Four q B) (last : Last A B i)
    (ht : t ≤ N) (change : r.jump t i) :
    gap A B r.bit t = 1 ∨ gap A B r.bit t = -1 := by
  let f := fun j => r.bit t j - r.bit t 0
  have van : ∀ j < i, f j = 0 := by
    intro j hj
    simp only [f,bit,change.2 j hj,sub_self]
  have sa : (∑ j ∈ A \ B, f j) = f i := by
    refine sum_eq_single_of_mem i last.1 ?_
    intro j hj ne
    exact van j (lt_of_le_of_ne (last.2.1 j hj) ne)
  have sb : (∑ j ∈ B \ A, f j) = 0 :=
    sum_eq_zero fun j hj => van j (last.2.2 j hj)
  have aa := sum_inter_add_sum_sdiff A B f
  have bb := sum_inter_add_sum_sdiff B A f
  rw [sa] at aa
  rw [sb,inter_comm B A] at bb
  have value : gap A B r.bit t = f i := by
    have eq : (∑ j ∈ A, f j) - (∑ j ∈ B, f j) = f i := by omega
    simp only [f, sum_sub_distrib, sum_const, ha.1, hb.1] at eq
    unfold gap f
    omega
  rw [value]
  have hi := ha.2 i (mem_sdiff.mp last.1).1
  have p := r.window ht hi
  have z := r.window ht (show 0 < q by omega)
  have ne := change.1
  unfold f bit
  omega

theorem force (ha : Four q A) (hb : Four q B) (last : Last A B i)
    (eq : (∑ j ∈ A, r.x j) = ∑ j ∈ B, r.x j)
    (ht : t+2 ≤ N) (change : r.jump t i) : r.cluster t :=
  (r.carry ha hb eq).unit ht (r.unit_gap ha hb last (by omega) change)

/-- Retain any columns with a first change not centered in a triple.
Every four-subset of these columns has its own integer sum. -/
theorem inject (hs : ∀ i ∈ S, i < q)
    (hx : ∀ i ∈ S, 0 < i → ∃ t, t+2 ≤ N ∧ r.jump t i ∧ ¬r.cluster t)
    (ha : A ∈ S.powersetCard 4) (hb : B ∈ S.powersetCard 4)
    (eq : (∑ j ∈ A, r.x j) = ∑ j ∈ B, r.x j) : A = B := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  have fa : Four q A := ⟨ca, fun j hj => hs j (sa hj)⟩
  have fb : Four q B := ⟨cb, fun j hj => hs j (sb hj)⟩
  by_contra ne
  obtain ⟨i, hi, li⟩ := last_index ca cb ne
  rcases li with l|l
  · obtain ⟨t,h,c,f⟩ := hx i (sa (mem_sdiff.mp l.1).1) hi
    exact f (r.force fa fb l eq h c)
  · obtain ⟨t,h,c,f⟩ := hx i (sb (mem_sdiff.mp l.1).1) hi
    exact f (r.force fb fa l eq.symm h c)

theorem count {M : ℕ} (hs : ∀ i ∈ S, i < q)
    (size : ∀ i ∈ S, 0 < r.x i ∧ r.x i ≤ M)
    (hx : ∀ i ∈ S, 0 < i → ∃ t, t+2 ≤ N ∧ r.jump t i ∧ ¬r.cluster t) :
    S.card.choose 4 ≤ 4*M := by
  let F := fun A : Finset ℕ => ∑ i ∈ A, r.x i
  have hm : Set.MapsTo F (S.powersetCard 4) (Icc 1 (4*M)) := by
    intro A ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
    apply mem_Icc.mpr
    constructor
    · have p : (∑ _i ∈ A, (1:ℕ)) ≤ F A :=
        sum_le_sum fun j hj => (size j (sa hj)).1
      simp only [sum_const,ca,smul_eq_mul,mul_one] at p
      omega
    · have p : F A ≤ ∑ _i ∈ A, M :=
        sum_le_sum fun j hj => (size j (sa hj)).2
      simpa only [sum_const,ca,smul_eq_mul] using p
  have hi : Set.InjOn F (S.powersetCard 4) :=
    fun _ ha _ hb eq => r.inject hs hx ha hb eq
  have h := card_le_card_of_injOn F hm hi
  rw [card_powersetCard,Nat.card_Icc] at h
  omega

end Rows
end

#print axioms Rows.force
#print axioms Rows.inject
#print axioms Rows.count

end CollatzConjecture.OddBlock
