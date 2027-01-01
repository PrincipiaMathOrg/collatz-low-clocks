import Collatz.Community.Ledger.BankCRTKeys

namespace CollatzConjecture.BankCRTKeys
open BankOriginalPurchases BankExitWords
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

private theorem clean {d l : ℕ} {xs : List ℕ} (h : scan d l xs = true) :
    xs.Nodup ∧ ∀ a ∈ xs, l ≤ a := by
  induction xs generalizing l with
  | nil => simp
  | cons b xs ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨nd,ge⟩ := ih h.2
    have le := h.1.1.1
    constructor
    · exact List.nodup_cons.mpr ⟨fun mem => (Nat.lt_irrefl b) (ge b mem),nd⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | m
    · exact le
    · exact le.trans (Nat.le_succ b |>.trans (ge a m))

private theorem length_of_scan {d l N : ℕ} {xs : List ℕ}
    (h : xs.length = N ∧ scan d l xs = true) : xs.toFinset.card = N :=
  (List.toFinset_card_of_nodup (clean h.2).1).trans h.1

def count (s : Slot) : ℕ := if s.1 then 3977 else 1473
theorem word_count (s : Slot) : (words s).toFinset.card = count s := by
  unfold words count
  split
  · exact length_of_scan checked14
  · exact length_of_scan checked15

def span : ℕ := 3^77
def stride (i : Fin 5) (s : Slot) := period (families i) (k i s) (n s)
def reps (i : Fin 5) (s : Slot) := span / stride i s
def totals : Fin 5 → ℕ := ![18147402,2016378,982332,224042,8840988]

theorem divides : ∀ i s, stride i s * reps i s = span := by decide +kernel
theorem counts (i : Fin 5) : ∑ s : Slot, count s * reps i s = totals i := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> decide +kernel

open scoped Classical
noncomputable def cell (i : Fin 5) (s : Slot) (a : ℕ) :=
  (Finset.range span).filter (Hit i s a)
noncomputable def row (i : Fin 5) (s : Slot) :=
  (words s).toFinset.biUnion (cell i s)
noncomputable def bank (i : Fin 5) := Finset.univ.biUnion (row i)

private theorem residue_count {m r L T : ℕ} (lt : r < m) (E : m * L = T)
    (X : Finset ℕ) (mem : ∀ z, z ∈ X ↔ z < T ∧ z % m = r) :
    X.card = L := by
  have pos : 0 < m := Nat.zero_lt_of_lt lt
  let f := fun j : ℕ => r + m*j
  have same : X = (Finset.range L).image f := by
    ext z
    simp only [mem z,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hz,hr⟩
      refine ⟨z/m,(Nat.div_lt_iff_lt_mul pos).mpr ?_,?_⟩
      · rwa [mul_comm,E]
      · change z%m=r at hr
        unfold f
        rw [← hr,Nat.mod_add_div]
    · rintro ⟨j,hj,rfl⟩
      constructor
      · calc
          f j < m*(j+1) := by unfold f; rw [Nat.mul_succ]; omega
          _ ≤ m*L := Nat.mul_le_mul_left m hj
          _ = T := E
      · change (r + m*j)%m = r
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have injf : Function.Injective f := by
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel he)
  rw [same,Finset.card_image_of_injective _ injf,Finset.card_range]

theorem cell_count (i : Fin 5) (s : Slot) {a : ℕ} (ha : a ∈ words s) :
    (cell i s a).card = reps i s := by
  obtain ⟨r,lt,eq,_⟩ := purchase i s.2 (member ha)
  change r < stride i s at lt
  change ∀ z, Hit i s a z ↔ z % stride i s = r at eq
  apply residue_count lt (divides i s)
  intro z
  simp only [cell,Finset.mem_filter,Finset.mem_range,eq z]

theorem row_mem {i s z} : z ∈ row i s ↔ ∃ a ∈ words s, z < span ∧ Hit i s a z := by
  simp only [row,Finset.mem_biUnion,List.mem_toFinset,cell,Finset.mem_filter,Finset.mem_range]

theorem row_count (i : Fin 5) (s : Slot) : (row i s).card = count s * reps i s := by
  unfold row
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _a ∈ (words s).toFinset, reps i s :=
        Finset.sum_congr rfl fun _ ha => cell_count i s (List.mem_toFinset.mp ha)
      _ = _ := by rw [Finset.sum_const,word_count,smul_eq_mul]
  · intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro z za zb
    unfold cell at za zb
    exact ne (disjoint (i:=i) (s:=s) (t:=s) (z:=z) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      (Finset.mem_filter.mp za).2 (Finset.mem_filter.mp zb).2).2

theorem bank_count (i : Fin 5) : (bank i).card = totals i := by
  unfold bank
  rw [Finset.card_biUnion]
  · simp only [row_count]
    exact counts i
  · intro s _ t _ ne
    apply Finset.disjoint_left.mpr
    intro z zs zt
    obtain ⟨a,ha,_,x⟩ := row_mem.mp zs
    obtain ⟨b,hb,_,y⟩ := row_mem.mp zt
    exact ne (disjoint ha hb x y).1

theorem bank_mem (i : Fin 5) (w : ℕ) :
    w ∈ bank i ↔ ∃ s : Slot, ∃ a ∈ words s, w < span ∧ Hit i s a w := by
  simp only [bank,Finset.mem_biUnion,Finset.mem_univ,true_and,row_mem]

private theorem positive_span : 0 < span := by decide +kernel

attribute [local irreducible] span

/-- Membership of any owner index is periodic with the displayed period. -/
theorem bank_iff (i : Fin 5) (z : ℕ) :
    z % span ∈ bank i ↔ ∃ s : Slot, ∃ a ∈ words s, Hit i s a z := by
  have H (s : Slot) (a : ℕ) (ha : a ∈ words s) :
      Hit i s a (z % span) ↔ Hit i s a z := by
    obtain ⟨r,_,eq,_⟩ := purchase i s.2 (member ha)
    change ∀ j, Hit i s a j ↔ j % stride i s = r at eq
    have dv : stride i s ∣ span := ⟨reps i s,(divides i s).symm⟩
    rw [eq,eq,Nat.mod_mod_of_dvd z dv]
  rw [bank_mem]
  refine exists_congr fun s => exists_congr fun a => ?_
  constructor
  · intro h
    exact ⟨h.1,(H s a h.1).mp h.2.2⟩
  · intro h
    exact ⟨h.1,Nat.mod_lt z positive_span,(H s a h.1).mpr h.2⟩

theorem hit_paid {i : Fin 5} {z l : ℕ}
    (loc : Row314CommonRank.parent l = buyer (families i) z)
    (s : Slot) (a : ℕ) (ha : a ∈ words s) (hit : Hit i s a z) :
    Row314CommonRank.Paid Row314PrepaidFrontier.old l := by
  obtain ⟨_,_,eq,pay⟩ := purchase i s.2 (member ha)
  exact (pay z ((eq z).mp hit)).elim fun _ h => h.2.2.2 l loc

/-- Apply this to (bank_iff i z).mp hz for a residue belonging to the bank. -/
theorem paid {i : Fin 5} {z l : ℕ}
    (loc : Row314CommonRank.parent l = buyer (families i) z)
    (hits : ∃ s : Slot, ∃ a ∈ words s, Hit i s a z) :
    Row314CommonRank.Paid Row314PrepaidFrontier.old l := by
  exact hits.elim fun s hs =>
    hs.elim fun a h => @hit_paid i z l loc s a h.1 h.2

#print axioms bank_iff
#print axioms bank_count
#print axioms paid
end CollatzConjecture.BankCRTKeys
