import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.TailBoundTwoJumpCore

/- Tail bound two-jump supply core for lean-39a9f365b330.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem tail_split {a b c : ℚ} : a + b + c = a + (b + c) := by ring
theorem two_jump {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
theorem supply_mono {s t : ℚ} (h : s ≤ t) (hs : 0 ≤ s) : 0 ≤ t := le_trans hs h
theorem tail_decay : (1:ℚ)/4 = (1/2)^2 := by norm_num
theorem jump_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := add_nonneg ha hb
theorem tail_bound_le {t u : ℚ} (h : t ≤ u) (hu : u ≤ 1) : t ≤ 1 := le_trans h hu

end CollatzConjecture.TailBoundTwoJumpCore
