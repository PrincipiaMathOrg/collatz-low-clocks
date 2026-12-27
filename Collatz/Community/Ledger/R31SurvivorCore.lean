import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.R31SurvivorCore

/- R31 survivor terminal height DP core for lean-94b2b9243c3a.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem dp_step {a b : ℕ} (h : a ≤ b) : a + 1 ≤ b + 1 := Nat.add_le_add_right h 1
theorem survivor_bound {s n : ℚ} (h : s ≤ n) (hn : n ≤ 1) : s ≤ 1 := le_trans h hn
theorem height_range : (31:ℕ) ≤ 31 := le_refl 31
theorem survivor_pos {s : ℚ} (hs : 0 ≤ s) : 0 ≤ s + s := by linarith
theorem dp_split {a b : ℚ} : a + b = b + a := add_comm a b
theorem survivor_ratio : (1:ℚ)/31 < 1 := by norm_num

end CollatzConjecture.R31SurvivorCore
