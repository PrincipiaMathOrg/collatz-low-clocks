import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.MerleFiniteBridge

/-!
# Kernel-checked leaves for the q41, 169-minimum computation

This file checks the exceptional start's actual convergence and the final
logarithmic mass comparison. It does NOT formalize the census completeness,
the published minima-chain/arc argument, or the whole cycle exclusion.
Those boundaries are recorded in the accompanying research report.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

namespace CollatzConjecture.Q41MinimaCertificate

def oddCount : ℕ := 77692117359936589403
def shortcutPeriod : ℕ := 123139092617126647266
def exceptionalStart : ℕ := 65450527329884175294463

noncomputable def logDefect : ℝ :=
  (shortcutPeriod:ℝ)*Real.log 2-(oddCount:ℝ)*Real.log 3

/-- The complete literal trajectory is checked, without any convergence-range hypothesis. -/
theorem exceptional_iterate : shortcutStep^[751] exceptionalStart = 1 := by
  decide +kernel

theorem exceptional_reachesOne : ReachesOne exceptionalStart :=
  (reachesOne_iff_shortcut _).mpr ⟨751, exceptional_iterate⟩

def massBudget : ℚ :=
  8+1/32+2/512+2/2048+1/8192+155/2^29

theorem massBudget_exact : massBudget=4314431643/536870912 := by decide +kernel

private theorem rational_log_certificate :
    (80385/10000:ℚ) < (2:ℚ)^71*
      ((shortcutPeriod:ℚ)*Logs23.L2lo-(oddCount:ℚ)*(Logs23.L2hi+Logs23.L32hi)) := by
  decide +kernel

theorem scaled_defect_gt : (80385/10000:ℝ)<2^71*logDefect := by
  have hr : (80385/10000:ℝ) < (2:ℝ)^71*
      ((shortcutPeriod:ℝ)*(Logs23.L2lo:ℝ)-
       (oddCount:ℝ)*((Logs23.L2hi:ℝ)+(Logs23.L32hi:ℝ))) := by
    have hc := (Rat.cast_lt (K:=ℝ)).mpr rational_log_certificate
    push_cast at hc
    exact hc
  have h2 := Logs23.log_two_bounds.1
  have h3 := Logs23.log_three_bounds.2
  push_cast at h3
  have hp : (0:ℝ) ≤ shortcutPeriod := by positivity
  have hk : (0:ℝ) ≤ oddCount := by positivity
  have hh := sub_le_sub (mul_le_mul_of_nonneg_left h2 hp)
    (mul_le_mul_of_nonneg_left h3 hk)
  exact hr.trans_le (mul_le_mul_of_nonneg_left hh (by positivity))

theorem massBudget_lt_scaled_defect : (massBudget:ℝ)<2^71*logDefect := by
  have hq : massBudget<(80385/10000:ℚ) := by decide +kernel
  have hr : (massBudget:ℝ)<80385/10000 := by
    have hc := (Rat.cast_lt (K:=ℝ)).mpr hq
    push_cast at hc
    exact hc
  exact hr.trans scaled_defect_gt

#print axioms exceptional_reachesOne
#print axioms scaled_defect_gt
#print axioms massBudget_lt_scaled_defect

end CollatzConjecture.Q41MinimaCertificate
