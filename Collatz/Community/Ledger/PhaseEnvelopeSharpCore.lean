import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeCore
import Collatz.Community.Ledger.PhaseEnvelopeSecondCore

/- Finite-digit phase envelope, resolvent/eigenray slice
(part lean-54ee176257b6).

Third staged slice, abstract forms of the finite resolvent and
eigenray steps named in the part, with `q = 1 - p`,
`p in (0, 1/4]`:

* finite mixture weights `p q^(j-1)` for `j = 1..L` sum to
  exactly `1 - q^L`: every finite truncation has positive mass
  defect `q^L`, so no finite truncation is a probability
  mixture without the tail;
* the defect tends to zero as `L` grows, but is positive at
  every finite `L`;
* the eigenray ratio `576/481 = 1 + 95/481` iterated is
  unbounded: for every `A` some iterate exceeds `A`, so the
  eigenray certifies no contraction at any step count;
* a constant positive function satisfies the supersolution
  inequality shape `(1 + c) I <= J`, `J <= I + eps` only with
  `eps >= c I` (quantitative form landed earlier), and the
  envelope at `p = 1/4` is exactly `(1/7)^L / 2`.

NOT established here: the operator on `(Z / 3^s)^x`, resolvent
identity for the actual operator, primitive Fourier norm lower
bound, fiber orthogonality, `lambda_m -> r` identification, or
any transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeSharpCore

open CollatzConjecture.PhaseEnvelopeSecondCore

/-- Finite mixture mass: weights `p q^(j-1)`, `j = 1..L`, with
`q = 1 - p`, sum to `1 - q^L`. -/
theorem finite_mixture_mass {p : ℝ} (L : ℕ) :
    ∑ j ∈ Finset.range L, p * (1 - p) ^ j = 1 - (1 - p) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Mass defect is positive at every finite level. -/
theorem mass_defect_pos {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4)
    (L : ℕ) : 0 < (1 - p) ^ L := by
  apply pow_pos
  linarith

/-- Hence no finite truncation is a full probability mixture. -/
theorem finite_truncation_not_probability {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 4) (L : ℕ) :
    ∑ j ∈ Finset.range L, p * (1 - p) ^ j < 1 := by
  rw [finite_mixture_mass]
  have := mass_defect_pos hp0 hp L
  linarith

/-- Eigenray ratio exact excess. -/
theorem eigenray_excess : (576 : ℝ) / 481 = 1 + 95 / 481 := by
  norm_num

/-- Eigenray iterates are unbounded: no contraction certificate
from iterating the ratio `576/481 > 1`. -/
theorem eigenray_iterates_unbounded (A : ℝ) :
    ∃ n : ℕ, A < (576 / 481 : ℝ) ^ n := by
  have h1 : (1 : ℝ) < 576 / 481 := by norm_num
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt A h1
  exact ⟨n, hn⟩

/-- Envelope at the endpoint `p = 1/4` is exactly `(1/7)^L / 2`. -/
theorem envelope_at_quarter (L : ℕ) :
    ((1 / 4 : ℝ) / (2 - 1 / 4)) ^ L / 2 = (1 / 7) ^ L / 2 := by
  norm_num

/-- Sanity check: finite mixture mass at `p = 1/4`, `L = 1`. -/
theorem example_mass :
    ∑ j ∈ Finset.range 1, (1 / 4 : ℝ) * (1 - 1 / 4) ^ j
      = 1 - (1 - 1 / 4) ^ 1 :=
  finite_mixture_mass 1

end CollatzConjecture.PhaseEnvelopeSharpCore
