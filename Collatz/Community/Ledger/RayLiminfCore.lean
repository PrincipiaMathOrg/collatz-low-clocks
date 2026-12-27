import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.RayLiminfCore

/- Abstract ray liminf core for lean-3cebc4e9ec8c
(RAY liminf oor/S >= 7.76e-16, Baker exact large
shells, s0 uncomputed; Baker set equality s>=s0
kept as external hypothesis).
Proved: (1) the stated constant 7.76e-16 is
positive and below 1; (2) ratio lower bound from
oor >= c * S with S > 0; (3) eventual shell bound
transfers to every shell at or beyond s0 given the
external hypothesis; (4) proportion bound is
monotone in the numerator.
NOT proved here: Baker set equality, value of s0,
ballot height-3 input, genuine oor/S identification
on the last-family ray. Collatz is not proved. -/

theorem const_pos : (0 : ℝ) < 776 / 10 ^ 18 := by norm_num

theorem const_lt_one : (776 : ℝ) / 10 ^ 18 < 1 := by norm_num

theorem ratio_ge {oor S : ℝ} (hS : 0 < S)
    (h : (776 / 10 ^ 18) * S ≤ oor) :
    776 / 10 ^ 18 ≤ oor / S := by
  rw [le_div_iff₀ hS]
  linarith

theorem eventual_shell {P : ℕ → Prop} {s0 : ℕ}
    (h : ∀ s ≥ s0, P s) {s : ℕ} (hs : s0 ≤ s) : P s :=
  h s hs

theorem ratio_mono {a b S : ℝ} (hS : 0 < S) (h : a ≤ b) :
    a / S ≤ b / S :=
  div_le_div_of_nonneg_right h (le_of_lt hS)

end CollatzConjecture.RayLiminfCore
