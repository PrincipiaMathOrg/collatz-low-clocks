import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.PsiFiberCore

/- Psi fiber bound deep donor tail core for lean-4ac69c315723.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem tail_const : (384:ℚ)/10000000 = 48/1250000 := by norm_num
theorem union_subadd {a b c : ℚ} (h : a ≤ b + c) : a - c ≤ b := by linarith
theorem fiber_bound {f c : ℚ} (h : f ≤ c) (hc : c ≤ 1) : f ≤ 1 := le_trans h hc
theorem tail_pos {t : ℚ} (ht : 0 ≤ t) : 0 ≤ t + t := by linarith
theorem donor_mono {a b : ℚ} (h : a ≤ b) : a + 1 ≤ b + 1 := by linarith
theorem fiber_ratio : (3:ℚ)/4 < 1 := by norm_num

end CollatzConjecture.PsiFiberCore
