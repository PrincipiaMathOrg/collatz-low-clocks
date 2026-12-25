import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SupportsProxyCriterion

/-- Abstract Supports: rank of `c` at most budget. -/
def Supports (rankC budget : ℚ) : Prop := rankC ≤ budget

/-- Proxy criterion: `c < B` iff `N ≤ 17` (concrete relation is a
hypothesis, per note n-d52bc89214), and the alpha/beta rank comparison
gives Supports at budget `beta * B`. -/
theorem certificate {c B alpha beta : ℚ} {N : ℕ}
    (hiff : c < B ↔ N ≤ 17) (hN : N ≤ 17)
    (hc : 0 ≤ c) (hB : c ≤ B) (hab : alpha ≤ beta) (hbeta : 0 ≤ beta) :
    c < B ∧ Supports (alpha * c) (beta * B) := by
  refine ⟨hiff.mpr hN, ?_⟩
  unfold Supports
  calc alpha * c ≤ beta * c := by
        apply mul_le_mul_of_nonneg_right hab hc
    _ ≤ beta * B := mul_le_mul_of_nonneg_left hB hbeta

theorem not_below_of_N_gt {c B : ℚ} {N : ℕ}
    (hiff : c < B ↔ N ≤ 17) (hN : 18 ≤ N) : ¬ c < B := by
  intro h
  have := hiff.mp h
  omega

theorem sanity : (17 : ℕ) ≤ 17 ∧ ¬ (18 : ℕ) ≤ 17 := by norm_num

end SupportsProxyCriterion
