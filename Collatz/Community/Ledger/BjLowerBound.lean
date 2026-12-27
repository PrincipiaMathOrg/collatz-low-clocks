import Mathlib
import Collatz.Community.Ledger.BjDefinitions

namespace BjLowerBound

open BjDefinitions

/-- If one pair `(m, e)` in `pairs j` has both branch counts at least
`c * 2^j`, then `M_j ≥ c * 2^j` and `B_j ≥ c^2 * 4^j`. -/
theorem lower_bound_of_pair {j m e : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hx : (m, e) ∈ pairs j)
    (hU : c * 2 ^ j ≤ U j m e) (hV : c * 2 ^ j ≤ V j m e) :
    c * 2 ^ j ≤ M j ∧ c ^ 2 * 4 ^ j ≤ B j := by
  have hmin : min (U j m e) (V j m e) ≤ M j :=
    Finset.le_sup (f := fun x => min (U j x.1 x.2) (V j x.1 x.2)) hx
  have hmin' : (min (U j m e) (V j m e) : ℝ) ≤ M j := by exact_mod_cast hmin
  constructor
  · have hle : c * 2 ^ j ≤ min (U j m e : ℝ) (V j m e : ℝ) := le_min hU hV
    linarith
  · have hterm : U j m e * V j m e ≤ B j :=
      Finset.single_le_sum (f := fun x => U j x.1 x.2 * V j x.1 x.2)
        (fun y _ => Nat.zero_le _) hx
    have hterm' : ((U j m e * V j m e : ℕ) : ℝ) ≤ B j := by exact_mod_cast hterm
    rw [Nat.cast_mul] at hterm'
    have hc : 0 ≤ c * 2 ^ j := by positivity
    have hprod : (c * 2 ^ j) * (c * 2 ^ j) ≤ (U j m e : ℝ) * V j m e :=
      mul_le_mul hU hV hc (by positivity)
    have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
      rw [sq, ← mul_pow]; norm_num
    rw [h4]
    nlinarith [hprod, hterm']

end BjLowerBound
