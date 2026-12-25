import Mathlib

/-!
# Amplification conditional: core

Part `lean-682e4abf6a3c`.  The conditional implication
exactly as stated: a `19/20` census bound on bad minima
together with an amplification hypothesis (a nonreaching
point forces arbitrarily large replication) implies every
positive `x` reaches one.  This is a universal pointwise
conclusion from explicit hypotheses; no density claim is
made.

Explicit remaining, not proved here: the census bound,
the amplification hypothesis, and the identification of
`BadMinima` / `ReachesOne` with the landed definitions,
toward `noDivergentOrbit` and `noNontrivialCycle`.
Collatz is not proved.
-/

namespace AmplificationConditionalCore

/-- Exact anchor for the census constant. -/
theorem census_constant : 11 * 2 ^ 19 = 5767168 := by
  norm_num

/-- Key arithmetic: with `A = 11 * 2^19` and `X > 0`,
the census right-hand side is strictly below the
amplification left-hand side at `K = 4 * A`. -/
theorem key_arithmetic {X : ℕ} (hX : 0 < X) :
    (11 * 2 ^ 19) ^ 20 * (4 * X) ^ 19 <
      (4 * (11 * 2 ^ 19)) ^ 20 * X ^ 19 := by
  have h1 : (11 * 2 ^ 19) ^ 20 * (4 * X) ^ 19 =
      4 ^ 19 * ((11 * 2 ^ 19) ^ 20 * X ^ 19) := by ring
  have h2 : (4 * (11 * 2 ^ 19)) ^ 20 * X ^ 19 =
      4 ^ 20 * ((11 * 2 ^ 19) ^ 20 * X ^ 19) := by ring
  rw [h1, h2]
  have hP : 0 < (11 * 2 ^ 19) ^ 20 * X ^ 19 := by positivity
  have hQ : 0 < 4 ^ 19 * ((11 * 2 ^ 19) ^ 20 * X ^ 19) := by
    positivity
  have h3 : (4 : ℕ) ^ 20 * ((11 * 2 ^ 19) ^ 20 * X ^ 19) =
      4 * (4 ^ 19 * ((11 * 2 ^ 19) ^ 20 * X ^ 19)) := by ring
  rw [h3]
  omega

/-- Amplification conditional, as stated in the part:
census plus amplification imply every positive point
reaches one.  Both inputs are explicit hypotheses. -/
theorem amplification_conditional
    {BadMinima : ℕ → Finset ℕ} {ReachesOne : ℕ → Prop}
    (hCensus : ∀ X : ℕ, 0 < X →
      (BadMinima X).card ^ 20 ≤
        (11 * 2 ^ 19) ^ 20 * (4 * X) ^ 19)
    (hAmp : (∃ x : ℕ, 0 < x ∧ ¬ ReachesOne x) →
      ∀ K : ℕ, ∃ X : ℕ, 0 < X ∧
        K ^ 20 * X ^ 19 < (BadMinima X).card ^ 20) :
    ∀ x : ℕ, 0 < x → ReachesOne x := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x, hx, hnot⟩ := hcon
  obtain ⟨X, hX, hlt⟩ := hAmp ⟨x, hx, hnot⟩ (4 * (11 * 2 ^ 19))
  have hle := hCensus X hX
  have hkey := key_arithmetic hX
  omega

/-- Contrapositive reading: a nonreaching positive point
refutes at least one of the two hypotheses, in the form
that census and amplification cannot both hold. -/
theorem not_both_of_nonreaching
    {BadMinima : ℕ → Finset ℕ} {ReachesOne : ℕ → Prop}
    {x : ℕ} (hx : 0 < x) (hnot : ¬ ReachesOne x)
    (hCensus : ∀ X : ℕ, 0 < X →
      (BadMinima X).card ^ 20 ≤
        (11 * 2 ^ 19) ^ 20 * (4 * X) ^ 19) :
    ¬ ∀ K : ℕ, ∃ X : ℕ, 0 < X ∧
        K ^ 20 * X ^ 19 < (BadMinima X).card ^ 20 := by
  intro hAmpAll
  have h := amplification_conditional (ReachesOne := ReachesOne)
    hCensus (fun _ => hAmpAll) x hx
  exact hnot h

end AmplificationConditionalCore
