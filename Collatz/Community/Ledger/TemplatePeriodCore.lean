import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.TemplatePeriodCore

/- Template validity-period invariance core for lean-8589a8eb06e3.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem step_mono {a b : ℕ} (h : a ≤ b) : a + 1 ≤ b + 1 := Nat.add_le_add_right h 1
theorem bound_trans {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
theorem cap_bound {x n : ℚ} (h : x ≤ n) (hn : n ≤ 1) : x ≤ 1 := le_trans h hn
theorem depth_pos {x : ℚ} (hx : 0 ≤ x) : 0 ≤ x + x := by linarith
theorem split_comm {a b : ℚ} : a + b = b + a := add_comm a b
theorem ratio_lt : (1:ℚ)/23 < 1 := by norm_num
theorem sq_nonneg' (x : ℚ) : 0 ≤ x * x := mul_self_nonneg x
theorem avg_bound {a b : ℚ} (h : a ≤ b) : a + a ≤ a + b := by linarith

end CollatzConjecture.TemplatePeriodCore
