import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CollatzConjecture.PhaseSixParityMass

inductive ThresholdTree where
  | leaf (capital : ℚ) (hit : Bool)
  | fork (capital : ℚ) (evenBranch oddBranch : ThresholdTree)

namespace ThresholdTree

def capital : ThresholdTree → ℚ
  | leaf value _ | fork value _ _ => value

def hitMass (p : ℚ) : ThresholdTree → ℚ
  | leaf _ hit => if hit then 1 else 0
  | fork _ evenBranch oddBranch =>
    (1 - p) * evenBranch.hitMass p + p * oddBranch.hitMass p

def Respects (p threshold : ℚ) : ThresholdTree → Prop
  | leaf value hit => 0 ≤ value ∧ (hit = true → threshold ≤ value)
  | fork value evenBranch oddBranch =>
    (1 - p) * evenBranch.capital + p * oddBranch.capital ≤ value ∧
    evenBranch.Respects p threshold ∧ oddBranch.Respects p threshold

/-- A finite stopped tree bounds the mass that reached the threshold. -/
theorem threshold_mul_hitMass_le (p threshold : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (tree : ThresholdTree) (h : tree.Respects p threshold) :
    threshold * tree.hitMass p ≤ tree.capital := by
  induction tree with
  | leaf value hit =>
    cases hit with
    | false => simpa [hitMass, capital] using h.1
    | true => simpa [hitMass, capital] using h.2 rfl
  | fork value evenBranch oddBranch ihEven ihOdd =>
    change threshold * ((1 - p) * evenBranch.hitMass p + p * oddBranch.hitMass p) ≤ value
    calc
      _ = (1 - p) * (threshold * evenBranch.hitMass p) +
          p * (threshold * oddBranch.hitMass p) := by ring
      _ ≤ (1 - p) * evenBranch.capital + p * oddBranch.capital :=
        add_le_add
          (mul_le_mul_of_nonneg_left (ihEven h.2.1) (sub_nonneg.mpr hp'))
          (mul_le_mul_of_nonneg_left (ihOdd h.2.2) hp)
      _ ≤ value := h.1

end ThresholdTree

theorem lower_mean_check :
    16 * (1000 : ℕ)^11 + 9 * 1001^11 ≤ 25 * 1001^4 * 1000^7 := by norm_num

theorem paired_threshold_check : 8 * (9 : ℕ)^4 ≤ 16^4 := by norm_num

theorem word_weight_check : ((16 : ℕ)^13 * 9^7)^3 * 2^56 ≤ 25^60 := by norm_num

#print axioms ThresholdTree.threshold_mul_hitMass_le
#print axioms lower_mean_check
#print axioms paired_threshold_check
#print axioms word_weight_check

end CollatzConjecture.PhaseSixParityMass
