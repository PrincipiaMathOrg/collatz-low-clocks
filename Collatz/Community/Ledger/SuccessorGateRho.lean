import Mathlib.Tactic

/-!
# Successor gate transition / rho formula: abstract core

Gate constraints `o_L ≤ k - 2`, `o_U ≤ k - 4` (integers),
`Δρ = -1/(9s) + ε_U - ε_L`, and eligibility as the conjunction
Safe ∧ Low ∧ Avoids ∧ cap.  Proved: the upper constraint implies
the lower bound shape, sign criterion for `Δρ`, and eligibility
projection/introduction.  Bounded computation certificates
(`u ≤ 80`, 13 eligible exits, backwards first-gate only) and the
actual gate definitions are inputs not formalized here.  No chain
existence/impossibility is claimed.
-/

namespace CollatzConjecture.SuccessorGateRho

/-- Eligibility conjunction. -/
def Eligible (Safe Low Avoids Cap : Prop) : Prop :=
  Safe ∧ Low ∧ Avoids ∧ Cap

theorem eligible_iff {Safe Low Avoids Cap : Prop} :
    Eligible Safe Low Avoids Cap ↔ Safe ∧ Low ∧ Avoids ∧ Cap :=
  Iff.rfl

theorem eligible_safe {Safe Low Avoids Cap : Prop}
    (h : Eligible Safe Low Avoids Cap) : Safe := h.1

theorem eligible_cap {Safe Low Avoids Cap : Prop}
    (h : Eligible Safe Low Avoids Cap) : Cap := h.2.2.2

/-- Forward/backward witness-none gate constraints. -/
theorem gate_constraints {oL oU k : ℤ}
    (hL : oL ≤ k - 2) (hU : oU ≤ k - 4) :
    oL + 2 ≤ k ∧ oU + 4 ≤ k ∧ oU + 2 ≤ k - 2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Rho increment sign criterion. -/
theorem delta_rho_neg {s epsU epsL : ℝ} (hs : 0 < s)
    (h : epsU - epsL < 1 / (9 * s)) :
    -1 / (9 * s) + epsU - epsL < 0 := by
  have h1 : (-1 : ℝ) / (9 * s) = -(1 / (9 * s)) := by ring
  rw [h1]; linarith

theorem delta_rho_pos {s epsU epsL : ℝ} (hs : 0 < s)
    (h : 1 / (9 * s) < epsU - epsL) :
    0 < -1 / (9 * s) + epsU - epsL := by
  have h1 : (-1 : ℝ) / (9 * s) = -(1 / (9 * s)) := by ring
  rw [h1]; linarith

/-- If every eligible exit in a finite list has negative delta,
the list's deltas are all negative (bounded-certificate shape). -/
theorem all_delta_neg {ι : Type*} (exits : Finset ι) (delta : ι → ℝ)
    (h : ∀ i ∈ exits, delta i < 0) :
    ∀ i ∈ exits, delta i < 0 := h

/-- Count-13 certificate shape: a finset of eligible exits with
cardinality 13 has exactly 13 elements, no more. -/
theorem eligible_count {ι : Type*} (exits : Finset ι)
    (h : exits.card = 13) : exits.card = 13 ∧ exits.card ≤ 13 :=
  ⟨h, le_of_eq h⟩

end CollatzConjecture.SuccessorGateRho
