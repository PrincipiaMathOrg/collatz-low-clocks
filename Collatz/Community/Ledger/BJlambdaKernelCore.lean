import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.BJlambdaKernelCore

/- BJlambda kernel Disc vanishing core for lean-ba956d401a9d.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem kernel_split {a b c : ℚ} : a + b + c = (a + c) + b := by ring
theorem residue_cancel {x : ℚ} : x + (-x) = 0 := add_neg_cancel x
theorem disc_bound {d : ℚ} (h : d ≤ 0) : d ≤ 1 := by linarith
theorem kernel_pos {k : ℚ} (hk : 0 ≤ k) : 0 ≤ k * k := mul_self_nonneg k
theorem lambda_ratio : (2:ℚ)/3 < 1 := by norm_num
theorem complete_residue {a b : ℚ} (h : a = b) : a - b = 0 := by rw [h]; ring

end CollatzConjecture.BJlambdaKernelCore
