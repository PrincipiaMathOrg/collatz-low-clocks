import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.EAutomatonHaarCore

/- e-automaton ball-coding Haar core for lean-ff68c74a177f.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem multiplier : (3:ℚ)/2 = 1 + 1/2 := by norm_num
theorem branch_average {a b c : ℚ} :
    (a + b + c) / 3 * 3 = a + b + c := by ring
theorem haar_step {x : ℚ} : (3:ℚ)/2 * (2/3 * x) = x := by ring
theorem ball_radius_pos (V : ℕ) : (0:ℚ) < 1 / 3^(V+14) := by positivity
theorem ball_radius_decay (V : ℕ) :
    (1:ℚ) / 3^(V+15) ≤ 1 / 3^(V+14) := by
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num) (by omega)
theorem hit_equiv {P Q : Prop} (h : P ↔ Q) : P → Q := h.mp
theorem average_bound {a b c M : ℚ} (ha : a ≤ M) (hb : b ≤ M)
    (hc : c ≤ M) : (a + b + c) / 3 ≤ M := by linarith

end CollatzConjecture.EAutomatonHaarCore
