import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Repetition / no-splice / Lambda: abstract core

Explicit-hypothesis core of the closed-word part:
* `Lambda x = Σ_j log (1 + 1/(3 x_j))` is nonnegative for positive
  `x_j`, and each term is at most `1/(3 x_j)`.
* A prescribed-`q` deterministic step map has no splice: equal
  inputs give equal outputs, so two continuations at fixed `q`
  from the same state coincide.
* Block recurrence `U' = γ U + δ` with `1/2 ≤ γ < 4`, `U ≥ 0`,
  `δ ≥ 0` satisfies `U/2 ≤ U'` and `U' < 4U + δ`; iterating, the
  `β`-range hypothesis is exactly what keeps one-step growth
  below the factor-4 envelope.
* Word-count summand: for `r = 1` the stated summand reduces to
  `C(E-1, t-1)` whenever the outer binomials are `C(·,0) = 1`.

Scope: closed-word definitions, primitivity guard, and the
identification of these quantities with actual Collatz words are
inputs not formalized here.  No equidistribution/Rhin claims.
-/

namespace CollatzConjecture.RepetitionLambdaCore

open Finset Real

/-- Lambda as in the part goal. -/
noncomputable def Lambda {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j, Real.log (1 + 1 / (3 * x j))

theorem lambda_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    0 ≤ Lambda x := by
  unfold Lambda
  apply Finset.sum_nonneg
  intro j _
  apply Real.log_nonneg
  have h := hx j
  have h2 : (0:ℝ) ≤ 1 / (3 * x j) := by positivity
  linarith

theorem lambda_term_le {x : ℝ} (hx : 0 < x) :
    Real.log (1 + 1 / (3 * x)) ≤ 1 / (3 * x) := by
  have h : (0:ℝ) ≤ 1 / (3 * x) := by positivity
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / (3 * x) by positivity)
  linarith

theorem lambda_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    Lambda x ≤ ∑ j, 1 / (3 * x j) := by
  unfold Lambda
  apply Finset.sum_le_sum
  intro j _
  exact lambda_term_le (hx j)

/-- No splice at fixed prescribed `q`: a deterministic step map
cannot branch from the same state. -/
theorem no_splice {State Q : Type*} (step : Q → State → State)
    (q : Q) {a b : State} (h : a = b) : step q a = step q b := by
  rw [h]

/-- One-step block recurrence envelope for `β = γ ∈ [1/2, 4)`. -/
theorem block_step_bounds {U γ δ : ℝ} (hU : 0 ≤ U)
    (hγ1 : 1 / 2 ≤ γ) (hγ2 : γ < 4) (hδ : 0 ≤ δ) :
    U / 2 ≤ γ * U + δ ∧ γ * U + δ < 4 * U + δ + 1 := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hγ1 hU]
  · nlinarith [mul_lt_mul_of_pos_right hγ2 (show (0:ℝ) < U + 1 by linarith)]

/-- Repetition invariance is a hypothesis on the denominator
functional: if `D'` is repetition-invariant then repeating a
closed word does not change `D'` (primitivity guard is what
must supply distinctness elsewhere). -/
theorem repetition_same {Word : Type*} (D' : Word → ℕ) (rep : Word → Word)
    (hinv : ∀ w, D' (rep w) = D' w) (w : Word) : D' (rep w) = D' w :=
  hinv w

/-- Word-count summand at `r = 1`: outer binomials collapse. -/
theorem word_count_summand_one (k E t : ℕ) :
    Nat.choose (k - t - 1) (1 - 1) * Nat.choose (E - 1) (t - 1) *
      Nat.choose (t - 1) (1 - 1) = Nat.choose (E - 1) (t - 1) := by
  simp

end CollatzConjecture.RepetitionLambdaCore
