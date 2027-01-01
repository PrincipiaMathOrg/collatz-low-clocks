import Collatz.Ledger.ATGExcursionPrice

/-!
# Genuine crossing prefixes and the final crossing tail

The last event counts both arms even if they happen to merge. The
offspring charge removes such events. Both calculations condition on
the prescribed low bits. The inequalities hold for every finite horizon.
-/

namespace CollatzConjecture.ATGExcursionTail
noncomputable section

open Finset ATGFirstExitTrim ATGExcursionEdges ATGExcursionPrice
open scoped Classical

def Large (B t z : ℕ) : Prop :=
  B*2^t < shortcutSlope t z ∨ B*2^t < shortcutSlope t (z+1)

def Cross (B t z : ℕ) : Prop := Large B t z ∧ ∀ j < t, ¬ Large B j z

def Met (t z : ℕ) : Prop :=
  shortcutStep^[t] z = shortcutStep^[t] (z+1) ∧
    shortcutOddCount t z = shortcutOddCount t (z+1)

def lastSet (k : Kind) (B t : ℕ) : Finset ℕ :=
  (range (2^t)).filter fun z => 2^k.bits ∣ z ∧ Cross B t z

def liveSet (k : Kind) (B t : ℕ) : Finset ℕ :=
  (lastSet k B t).filter fun z => ¬ Met t z

theorem cross_unique {B t u z : ℕ} (h : Cross B t z) (g : Cross B u z) : t = u := by
  rcases lt_trichotomy t u with htu | htu | htu
  · exact False.elim (g.2 t htu h.1)
  · exact htu
  · exact False.elim (h.2 u htu g.1)

theorem large_period {t j : ℕ} (B z u : ℕ) (hj : j ≤ t) :
    Large B j (z+2^t*u) ↔ Large B j z := by
  obtain ⟨w,hw⟩ := pow_dvd_pow (2 : ℕ) hj
  rw [Large, Large, show z+2^t*u+1 = z+1+2^t*u by omega, hw,
    Nat.mul_assoc, shortcutSlope_add_pow, shortcutSlope_add_pow]

theorem cross_period (B t z u : ℕ) : Cross B t (z+2^t*u) ↔ Cross B t z := by
  unfold Cross
  rw [large_period B z u le_rfl]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj =>
    not_congr (large_period _ _ _ hj.le)

theorem met_period (t z u : ℕ) : Met t (z+2^t*u) ↔ Met t z := by
  rw [Met, Met, show z+2^t*u+1 = z+1+2^t*u by omega, shortcutOddCount_add_pow,
    shortcutOddCount_add_pow, shortcutIterate_add_pow, shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow]
  by_cases h : shortcutOddCount t z = shortcutOddCount t (z+1) <;> simp [h]

theorem large_of_mem {k : Kind} {B t z : ℕ} (h : z ∈ lastSet k B t) :
    z < 2^t ∧ Large B t z :=
  ⟨mem_range.mp (mem_filter.mp h).1, (mem_filter.mp h).2.2.1⟩

theorem arm_high {B t z : ℕ} (hB : 1 ≤ B) (h : B*2^t < shortcutSlope t z) :
    z % 2^t ∈ high t := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
  have hp := shortcutSlope_add_pow t (z%2^t) (z/2^t)
  rw [Nat.mod_add_div] at hp
  rw [← hp]
  exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (2^t) hB) h

theorem last_card {B : ℕ} (hB : 1 ≤ B) (k : Kind) (t : ℕ) :
    ((lastSet k B t).card : ℝ) ≤ 2*(29/15:ℝ)^t := by
  let back := fun z : ℕ => if z = 0 then 2^t-1 else z-1
  have hs : lastSet k B t ⊆ high t ∪ (high t).image back := by
    intro z hz
    obtain ⟨hlt,hc⟩ := large_of_mem hz
    rcases hc with h|h
    · have H := arm_high hB h
      rw [Nat.mod_eq_of_lt hlt] at H
      exact mem_union_left _ H
    · apply mem_union_right
      refine mem_image.mpr ⟨_, arm_high hB h, ?_⟩
      unfold back
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h'|h'
      · rw [Nat.mod_eq_of_lt h']
        simp
      · rw [← h']
        simp
  have hh : (lastSet k B t).card ≤ (high t).card+(high t).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hreal : ((lastSet k B t).card : ℝ) ≤ ((high t).card : ℝ)+(high t).card :=
    by exact_mod_cast hh
  linarith [high_card t]

def orderPair (t z : ℕ) : ℕ × ℕ :=
  if shortcutOddCount t z ≤ shortcutOddCount t (z+1) then (z,z+1) else (z+1,z)

def childList (t z : ℕ) : List Edge :=
  let x := (orderPair t z).1
  let y := (orderPair t z).2
  let p := shortcutOddCount t x
  edges p (shortcutOddCount t y-p) (shortcutStep^[t] x) (shortcutStep^[t] y)

def charge (t z : ℕ) : ℕ :=
  let x := (orderPair t z).1
  let y := (orderPair t z).2
  let p := shortcutOddCount t x
  price p (shortcutOddCount t y-p) (shortcutStep^[t] x) (shortcutStep^[t] y)

theorem child_charge (t z : ℕ) :
    (childList t z).length ≤ charge t z ∧ charge t z ≤ 2*t+3 := by
  unfold childList charge orderPair
  split
  · rename_i h
    exact price_on_pair (t := t) (x := z) (y := z+1) (by omega) le_rfl rfl
      (Nat.add_sub_of_le h).symm
  · rename_i h
    exact price_on_pair (t := t) (x := z+1) (y := z) le_rfl (by omega) rfl
      (Nat.add_sub_of_le (le_of_not_ge h)).symm

def prefixMass (k : Kind) (β : ℝ) (t : ℕ) : ℝ :=
  2^k.bits * β^t / 2^t

def exits (k : Kind) (B : ℕ) (β : ℝ) (t : ℕ) : ℝ :=
  prefixMass k β t * (lastSet k B t).card

def children (k : Kind) (B : ℕ) (β : ℝ) (t : ℕ) : ℝ :=
  prefixMass k β t * ∑ z ∈ liveSet k B t, (charge t z : ℝ)

theorem exits_le {B : ℕ} (hB : 1 ≤ B) {β : ℝ} (hb : 0 ≤ β) (k : Kind) (t : ℕ) :
    exits k B β t ≤ 2^(k.bits+1) * (29*β/30)^t := by
  unfold exits prefixMass
  refine (mul_le_mul_of_nonneg_left (last_card hB k t) (by positivity)).trans_eq ?_
  rw [show 29*β/30 = (29/15)*β/2 by ring, div_pow ((29/15)*β), mul_pow, pow_succ]
  ring

theorem children_le (B : ℕ) {β : ℝ} (hb : 0 ≤ β) (k : Kind) (t : ℕ) :
    children k B β t ≤ exits k B β t * (2*t+3) := by
  unfold children exits
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold prefixMass; positivity)
  calc
    _ ≤ ∑ _ ∈ liveSet k B t, (2*(t:ℝ)+3) := by
      apply sum_le_sum
      intro z _
      exact_mod_cast (child_charge t z).2
    _ = ((liveSet k B t).card : ℝ)*(2*t+3) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hh : liveSet k B t ⊆ lastSet k B t := filter_subset _ _
      gcongr


def remainder (k : Kind) (r : ℝ) (t : ℕ) : ℝ :=
  2^(k.bits+1)*r^t*((2*t+3)/(1-r)+2*r/(1-r)^2)

theorem remainder_step (k : Kind) {r : ℝ} (hr : r < 1) (t : ℕ) :
    2^(k.bits+1)*r^t*(2*t+3) + remainder k r (t+1) = remainder k r t := by
  have hn : (1:ℝ)-r ≠ 0 := (sub_pos.mpr hr).ne'
  unfold remainder
  rw [pow_succ r, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem consecutive (f v : ℕ → ℝ) (h : ∀ t, f t + v (t+1) ≤ v t)
    (H n : ℕ) :
    (∑ t ∈ range (H+n), f t) + v (H+n) ≤ (∑ t ∈ range H, f t) + v H := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, sum_range_succ, add_assoc]
    exact (add_le_add le_rfl (h _)).trans ih

theorem children_tail {B : ℕ} (hB : 1 ≤ B) {β : ℝ} (hb : 0 ≤ β)
    (hr : 29*β/30 < 1) (k : Kind) (H n : ℕ) :
    (∑ t ∈ range (H+n), children k B β t) ≤
      (∑ t ∈ range H, children k B β t) + remainder k (29*β/30) H := by
  have hh : ∀ t, children k B β t + remainder k (29*β/30) (t+1)
      ≤ remainder k (29*β/30) t := by
    intro t
    refine (add_le_add_left ?_ _).trans_eq (remainder_step k hr t)
    exact (children_le B hb k t).trans (mul_le_mul_of_nonneg_right (exits_le hB hb k t)
      (by positivity))
  have hn : 0 ≤ remainder k (29*β/30) (H+n) := by
    have hd := sub_pos.mpr hr
    unfold remainder
    positivity
  exact (le_add_of_nonneg_right hn).trans (consecutive _ _ hh _ _)

theorem exits_total {B : ℕ} (hB : 1 ≤ B) {β : ℝ} (hb : 0 ≤ β)
    (hr : 29*β/30 < 1) (k : Kind) (n : ℕ) :
    (∑ t ∈ range n, exits k B β t) ≤ 2^(k.bits+1)/(1-29*β/30) := by
  let r := 29*β/30
  have hd : 0 < 1-r := sub_pos.mpr hr
  let v (t : ℕ) := (2:ℝ)^(k.bits+1)*r^t/(1-r)
  have hh : ∀ t, exits k B β t + v (t+1) ≤ v t := by
    intro t
    refine (add_le_add (exits_le hB hb k t) le_rfl).trans_eq ?_
    unfold v
    change (2:ℝ)^(k.bits+1)*r^t + _ = _
    rw [pow_succ r]
    field_simp
    ring
  have hv : 0 ≤ v n := by
    have : 0 ≤ r := by unfold r; positivity
    unfold v
    positivity
  have h := consecutive _ _ hh 0 n
  simp only [range_zero, sum_empty, zero_add] at h
  simpa [v,r] using (le_add_of_nonneg_right hv).trans h

def beta : ℝ := 10001/10000

theorem last_23 (k : Kind) (n : ℕ) :
    (∑ t ∈ range n, exits k 23 beta t) ≤ 241 := by
  refine (exits_total (by decide : 1 ≤ 23) (β := beta) (by norm_num [beta])
    (by norm_num [beta]) _ _).trans ?_
  cases k <;> norm_num [Kind.bits, beta]

end
end CollatzConjecture.ATGExcursionTail

#print axioms CollatzConjecture.ATGExcursionTail.cross_unique
#print axioms CollatzConjecture.ATGExcursionTail.large_period
#print axioms CollatzConjecture.ATGExcursionTail.cross_period
#print axioms CollatzConjecture.ATGExcursionTail.met_period
#print axioms CollatzConjecture.ATGExcursionTail.large_of_mem
#print axioms CollatzConjecture.ATGExcursionTail.arm_high
#print axioms CollatzConjecture.ATGExcursionTail.last_card
#print axioms CollatzConjecture.ATGExcursionTail.child_charge
#print axioms CollatzConjecture.ATGExcursionTail.exits_le
#print axioms CollatzConjecture.ATGExcursionTail.children_le
#print axioms CollatzConjecture.ATGExcursionTail.remainder_step
#print axioms CollatzConjecture.ATGExcursionTail.consecutive
#print axioms CollatzConjecture.ATGExcursionTail.children_tail
#print axioms CollatzConjecture.ATGExcursionTail.exits_total
#print axioms CollatzConjecture.ATGExcursionTail.last_23
