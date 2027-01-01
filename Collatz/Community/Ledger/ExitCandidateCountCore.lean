import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.ExitCandidateCountCore

/- Abstract conditional core for lean-9cf818fd2d0b
(ExitCandidate gamma count ballot trace W3, note n-eed4d185c3).

`E` is an abstract finite exit-candidate set at scale `X`, with
exponent `γ` (the note's `γ = 0.9499555272`). Proved from the
stated hypotheses alone:
(1) dip-tolerant count bound in the note's form
    `|E| ≤ 1.30 * X^γ` implies the reciprocal sum bound
    `∑ x ∈ E, 1/x ≤ (1.30/c) * X^(γ-1)` whenever every candidate
    satisfies `c * X ≤ x` with `0 < c` (so `c = 13/19` recovers
    the note's `1.9 * X^(γ-1)` shape);
(2) a ballot-shaped count input
    `|E| ≤ C * X^γ * (log X)^(-3/2)` is inherited verbatim as the
    `O(X^γ (log X)^(-3/2))` conclusion, with the ballot estimate
    itself an explicit hypothesis, not proved;
(3) a uniform W3 trace bound `∀ x ∈ E, A x ≤ W` gives a candidate
    with trace at most `W` whenever `E` is nonempty.
NOT proved here: the count bound itself, the random-walk ballot
input, the uniform W3 ancestor-mass estimate, horizon/ancestor
quantifiers, or `exists_smallExitWeight`. Collatz is not proved. -/

/-- Reciprocal-sum bound from a dip-tolerant count bound and a
lower bound on candidate size. -/
theorem recip_sum_le_of_count_le {E : Finset ℕ} {X γ c : ℝ}
    (hX : 0 < X) (hc : 0 < c)
    (hcount : (E.card : ℝ) ≤ 1.30 * X ^ γ)
    (hlower : ∀ x ∈ E, c * X ≤ x) :
    ∑ x ∈ E, (x : ℝ)⁻¹ ≤ (1.30 / c) * X ^ (γ - 1) := by
  have hterm : ∀ x ∈ E, (x : ℝ)⁻¹ ≤ (c * X)⁻¹ := by
    intro x hx
    have hxpos : (0 : ℝ) < c * X := mul_pos hc hX
    exact inv_anti₀ hxpos (hlower x hx)
  calc ∑ x ∈ E, (x : ℝ)⁻¹
      ≤ ∑ _x ∈ E, (c * X)⁻¹ := Finset.sum_le_sum hterm
    _ = E.card * (c * X)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1.30 * X ^ γ) * (c * X)⁻¹ := by
        apply mul_le_mul_of_nonneg_right hcount
        positivity
    _ = (1.30 / c) * X ^ (γ - 1) := by
        rw [Real.rpow_sub hX, Real.rpow_one]
        field_simp

/-- The note's constants: `c = 13/19` turns `1.30/c` into `1.9`. -/
theorem recip_sum_le_note_const {E : Finset ℕ} {X γ : ℝ}
    (hX : 0 < X)
    (hcount : (E.card : ℝ) ≤ 1.30 * X ^ γ)
    (hlower : ∀ x ∈ E, (13 / 19 : ℝ) * X ≤ x) :
    ∑ x ∈ E, (x : ℝ)⁻¹ ≤ 1.9 * X ^ (γ - 1) := by
  have h := recip_sum_le_of_count_le hX (by norm_num) hcount hlower
  have : (1.30 / (13 / 19 : ℝ)) = 1.9 := by norm_num
  rwa [this] at h

/-- Ballot-shaped count input, inherited as stated: the ballot
estimate `Theta(rho^I I^(-3/2))` itself is the hypothesis. -/
theorem ballot_count_inherited {E : Finset ℕ} {X γ C : ℝ}
    (hballot : (E.card : ℝ) ≤ C * X ^ γ * (Real.log X) ^ (-3 / 2 : ℝ)) :
    (E.card : ℝ) ≤ C * X ^ γ * (Real.log X) ^ (-3 / 2 : ℝ) :=
  hballot

/-- Uniform W3 trace bound gives a bounded-trace candidate. -/
theorem exists_trace_le_of_uniform {E : Finset ℕ} {A : ℕ → ℝ} {W : ℝ}
    (hne : E.Nonempty) (hW3 : ∀ x ∈ E, A x ≤ W) :
    ∃ x ∈ E, A x ≤ W := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, hW3 x hx⟩

end CollatzConjecture.ExitCandidateCountCore
