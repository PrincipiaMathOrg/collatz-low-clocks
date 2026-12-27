import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.AdaptLogCore

/- ADAPT-log stepping core for lean-62fec60186ae.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem window_bound {W : ℕ} {step total : ℚ}
    (hstep : step ≤ 1) (htot : total ≤ W * step) (hW : (0:ℚ) ≤ W) :
    total ≤ W := le_trans htot (by nlinarith)
theorem log_window_pos {r : ℕ} (hr : 2 ≤ r) : 1 ≤ r := by omega
theorem halving {x : ℚ} (hx : 0 ≤ x) : x / 2 ≤ x := by linarith
theorem quarter {x : ℚ} (hx : 0 ≤ x) : x / 4 ≤ x / 2 := by linarith
theorem step_sum_two {a b c : ℚ} (h1 : a ≤ c) (h2 : b ≤ c) :
    a + b ≤ 2 * c := by linarith
theorem bridge_chain {a b c d : ℚ} (h1 : a ≤ b) (h2 : b ≤ c)
    (h3 : c ≤ d) : a ≤ d := le_trans (le_trans h1 h2) h3
theorem window_mono {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) :
    (W₁:ℚ) ≤ W₂ := by exact_mod_cast h
theorem decay_iter {x : ℚ} (hx : 0 ≤ x) : x / 8 ≤ x := by linarith

end CollatzConjecture.AdaptLogCore
