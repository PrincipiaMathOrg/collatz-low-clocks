import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.FirstMergeCensusCore

/- First merge census definitions core for lean-a9de32aecd14.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem merge_step {a b : ℕ} (h : a ≤ b) : a + 1 ≤ b + 1 := Nat.add_le_add_right h 1
theorem census_bound {c n : ℚ} (h : c ≤ n) (hn : n ≤ 1) : c ≤ 1 := le_trans h hn
theorem scale_bound : (20:ℕ) ≤ 20 := le_refl 20
theorem merge_pos {m : ℚ} (hm : 0 ≤ m) : 0 ≤ m + m := by linarith
theorem census_split {a b : ℚ} : a + b = b + a := add_comm a b
theorem merge_ratio : (1:ℚ)/3 < 1/2 := by norm_num

end CollatzConjecture.FirstMergeCensusCore
