import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.R5SimulationCore

/- R5 simulation reversal core for lean-6cbed16a6c1d.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem sim_trans {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
theorem reversal_comp {a b : ℚ} : a + b = b + a := add_comm a b
theorem sim_bound {s n : ℚ} (h : s ≤ n) (hn : n ≤ 1) : s ≤ 1 := le_trans h hn
theorem r5_count : (5:ℕ) ≤ 5 := le_refl 5
theorem sim_pos {s : ℚ} (hs : 0 ≤ s) : 0 ≤ s * s := mul_self_nonneg s
theorem sim_ratio : (4:ℚ)/5 < 1 := by norm_num

end CollatzConjecture.R5SimulationCore
