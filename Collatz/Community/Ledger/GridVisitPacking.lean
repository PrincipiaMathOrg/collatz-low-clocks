import Collatz.Community.Ledger.MomentTailDigits

/-! A non-dyadic visit bound. The two thresholds and the time shift are
independent. At fixed remainder the lifts form an interval, with every
third lift forbidden. Pack each triple toward the larger values, which
can only increase the allowable image. -/
namespace CollatzConjecture.GridVisitPacking
open Finset Function VisitShellCompression
set_option autoImplicit false
set_option maxHeartbeats 2500000

def reverseIndex (a m x : ℕ) := a-1-x/m

def shift (a m x : ℕ) :=
  if reverseIndex a m x % 3 = 2 then
    if (x+m)%3=0 then 1 else 2
  else 0

def slot (a m x : ℕ) := reverseIndex a m x - shift a m x

private theorem shifted (a m x : ℕ) (hm : m%3 ≠ 0) (hx : x%3 ≠ 0) :
    let v := shift a m x
    v ≤ 2 ∧ v ≤ reverseIndex a m x ∧ slot a m x % 3 ≠ 2 ∧
      (v ≠ 0 ↔ (x+m*v)%3 = 0) ∧ (v ≠ 0 → reverseIndex a m x % 3 = 2) := by
  dsimp only [slot,shift]
  have hmod : (x+m)%3=0 ∨ (x+m*2)%3=0 := by
    rw [Nat.add_mod,Nat.add_mod x (m*2),Nat.mul_mod m 2]
    have hu : x%3 = 1 ∨ x%3 = 2 := by omega
    have hv : m%3 = 1 ∨ m%3 = 2 := by omega
    rcases hu with h|h <;> rcases hv with g|g <;> rw [h,g] <;> decide
  split_ifs <;> omega

theorem same_slot (a m x y : ℕ) (hm : m%3 ≠ 0) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0)
    (hl : x/m < a) (hr : y/m < a)
    (he : (slot a m x,x%m) = (slot a m y,y%m)) : x=y := by
  obtain ⟨hs,ht⟩ := Prod.mk.inj he
  obtain ⟨hx1,hx2,_,hx4,hx5⟩ := shifted a m x hm hx
  obtain ⟨hy1,hy2,_,hy4,hy5⟩ := shifted a m y hm hy
  unfold slot reverseIndex at hs
  unfold reverseIndex at hx2 hy2 hx5 hy5
  have hq : x/m+shift a m x = y/m+shift a m y := by omega
  have he' : x+m*shift a m x = y+m*shift a m y := by
    have h := congrArg (fun z => m*z) hq
    simp only [mul_add] at h
    have u := Nat.mod_add_div x m
    have v := Nat.mod_add_div y m
    omega
  rw [he'] at hx4
  have : shift a m x = shift a m y := by omega
  rw [this] at he'
  exact Nat.add_right_cancel he'

def allowed (a c b T : ℕ) : Finset (ℕ × ℕ) :=
  ((range (a-c)) ×ˢ (range (2^b))).filter fun p =>
    p.1%3 ≠ 2 ∧ T < shortcutSlope b p.2 * (a-p.1)

theorem per_word (a c b T x : ℕ) (hu : x%3 ≠ 0)
    (hc : c ≤ x / 2^b) (ha : x / 2^b < a) (hy : T ≤ shortcutStep^[b] x) :
    (slot a (2^b) x,x%2^b) ∈ allowed a c b T := by
  have hm : 2^b%3 ≠ 0 := by
    have h := (show Nat.Coprime 2 3 by decide).pow_left b
    intro he
    have hd := Nat.dvd_of_mod_eq_zero he
    have h1 := h.gcd_eq_one
    rw [Nat.gcd_eq_right hd] at h1
    omega
  obtain ⟨_,_,hs,_⟩ := shifted a _ x hm hu
  have hl : slot a (2^b) x ≤ a-1-x/2^b := Nat.sub_le _ _
  refine mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (Nat.mod_lt _ (by positivity))⟩,hs,?_⟩
  change T < shortcutSlope b (x%2^b) * (a-slot a (2^b) x)
  rw [shortcutSlope_eq_three_pow,shortcutOddCount_mod_pow,←shortcutSlope_eq_three_pow]
  apply hy.trans_lt
  apply (shortcutIterate_lt_slope_mul_iff b x _).mpr
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^b)).mp (by omega)

def count (x : ℕ → ℕ) (L S : ℕ) : ℕ :=
  ((range L).filter fun i => x i < S).card

theorem cut (x : ℕ → ℕ) (L S T b a c : ℕ)
    (hinj : Set.InjOn x ↑(range L)) (hu : ∀ i < L, x i % 3 ≠ 0)
    (horb : ∀ i, x (i+b) = shortcutStep^[b] (x i))
    (hc : ∀ i < L, c ≤ x i / 2^b) (ha : S ≤ a*2^b) :
    count x L S ≤ count x L T + b + (allowed a c b T).card := by
  let U := (range L).filter (fun i => x i < S)
  let V := (range L).filter (fun i => x i < T)
  let P := fun i => x (i+b) < T
  let _ : DecidablePred P := fun i => Nat.decLt _ _
  have hlo : (U.filter P).card ≤ V.card + b := by
    apply le_trans (b:=(V ∪ Ico L (L+b)).card)
    · apply card_le_card_of_injOn (fun i => i+b)
      · intro i hi
        obtain ⟨hi,hp⟩ := mem_filter.mp hi
        have h := mem_range.mp (mem_filter.mp hi).1
        apply mem_union.mpr
        by_cases ht : i+b < L
        · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr ht,hp⟩)
        · exact Or.inr (mem_Ico.mpr ⟨Nat.le_of_not_lt ht,Nat.add_lt_add_right h b⟩)
      · intro i _ j _ hij
        exact Nat.add_right_cancel hij
    · simpa using card_union_le V (Ico L (L+b))
  have ha' (i : ℕ) (hi : i ∈ U) : x i / 2^b < a :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^b)).mpr ((mem_filter.mp hi).2.trans_le ha)
  have hhi : (U.filter (fun i => ¬P i)).card ≤ (allowed a c b T).card := by
    apply card_le_card_of_injOn (fun i => (slot a (2^b) (x i), x i % 2^b))
    · intro i h
      obtain ⟨hi,hp⟩ := mem_filter.mp h
      have hl := mem_range.mp (mem_filter.mp hi).1
      apply per_word _ _ _ _ _ (hu _ hl) (hc _ hl) (ha' i hi)
      rw [←horb]
      exact le_of_not_gt hp
    · intro i hi j hj he
      have li := (mem_filter.mp (mem_filter.mp hi).1).1
      have lj := (mem_filter.mp (mem_filter.mp hj).1).1
      have hm : 2^b%3 ≠ 0 := by
        have h := (show Nat.Coprime 2 3 by decide).pow_left b
        intro hu'
        have h1 := h.gcd_eq_one
        rw [Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hu')] at h1
        omega
      exact hinj li lj (same_slot a _ _ _ hm (hu _ (mem_range.mp li)) (hu _ (mem_range.mp lj))
        (ha' i (mem_filter.mp hi).1) (ha' j (mem_filter.mp hj).1) he)
  change U.card ≤ V.card + b + _
  rw [← card_filter_add_card_filter_not (s:=U) P]
  exact Nat.add_le_add hlo hhi

#print axioms same_slot
#print axioms per_word
#print axioms cut
end CollatzConjecture.GridVisitPacking
