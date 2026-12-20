import Mathlib

/-!
Alpha potential bound by telescoping (source note n-e2dc1b568d).

A surviving word of length `L` has height sequence `S : ℕ → ℝ`, `S 0 = 0`,
`S i ≥ 0`.  At an odd step the alpha increment is `(1/3) * exp (-S i)` and
`S (i+1) = S i + log (3/2)`; at an even step the increment is `0`,
`S i > log 2` and `S (i+1) = S i - log 2`.

Given a potential `Phi` and rate `lam` satisfying the two certificate
inequalities (the piecewise-linear LP certificate of n-e2dc1b568d, with
`lam = 0.15347` and `Phi 0 - inf Phi ≤ 0.322628`, is an explicit hypothesis
here, since its knot table is not part of the delegated data), telescoping
gives `alpha ≤ lam * L + Phi 0 - m` for any lower bound `m ≤ Phi`.
-/

namespace CollatzConjecture.AlphaPotentialTelescoping

open Finset Real

/-- Alpha increment at step `i`: `(1/3) exp (-S i)` at odd steps, else `0`. -/
noncomputable def increment (S : ℕ → ℝ) (odd : ℕ → Bool) (i : ℕ) : ℝ :=
  if odd i then (1 / 3) * Real.exp (-S i) else 0

/-- Total alpha over the first `L` steps. -/
noncomputable def alpha (S : ℕ → ℝ) (odd : ℕ → Bool) (L : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, increment S odd i

/-- One-step telescoping inequality from the certificate hypotheses. -/
theorem step_le {Phi : ℝ → ℝ} {lam : ℝ} {S : ℕ → ℝ} {odd : ℕ → Bool}
    (hodd : ∀ s : ℝ, 0 ≤ s →
      (1 / 3) * Real.exp (-s) + Phi (s + Real.log (3 / 2)) - Phi s ≤ lam)
    (heven : ∀ s : ℝ, Real.log 2 < s → Phi (s - Real.log 2) - Phi s ≤ lam)
    {i : ℕ} (hS : 0 ≤ S i)
    (htrans : (odd i = true ∧ S (i + 1) = S i + Real.log (3 / 2)) ∨
      (odd i = false ∧ Real.log 2 < S i ∧ S (i + 1) = S i - Real.log 2)) :
    increment S odd i + Phi (S (i + 1)) ≤ lam + Phi (S i) := by
  rcases htrans with ⟨ho, hnext⟩ | ⟨ho, hgt, hnext⟩
  · have h := hodd (S i) hS
    simp [increment, ho, hnext]
    linarith
  · have h := heven (S i) hgt
    simp [increment, ho, hnext]
    linarith

/-- Telescoping: `alpha + Phi (S L) ≤ lam * L + Phi (S 0)`. -/
theorem alpha_add_phi_le {Phi : ℝ → ℝ} {lam : ℝ} {S : ℕ → ℝ} {odd : ℕ → Bool}
    (hodd : ∀ s : ℝ, 0 ≤ s →
      (1 / 3) * Real.exp (-s) + Phi (s + Real.log (3 / 2)) - Phi s ≤ lam)
    (heven : ∀ s : ℝ, Real.log 2 < s → Phi (s - Real.log 2) - Phi s ≤ lam)
    (hS : ∀ i : ℕ, 0 ≤ S i)
    (htrans : ∀ i : ℕ,
      (odd i = true ∧ S (i + 1) = S i + Real.log (3 / 2)) ∨
      (odd i = false ∧ Real.log 2 < S i ∧ S (i + 1) = S i - Real.log 2))
    (L : ℕ) :
    alpha S odd L + Phi (S L) ≤ lam * L + Phi (S 0) := by
  induction L with
  | zero => simp [alpha]
  | succ L ih =>
    have hstep := step_le hodd heven (hS L) (htrans L)
    have hsum : alpha S odd (L + 1) = alpha S odd L + increment S odd L := by
      simp [alpha, Finset.sum_range_succ]
    rw [hsum]
    push_cast
    linarith

/-- Main bound: `alpha ≤ lam * L + Phi (S 0) - m` for any `m ≤ Phi`. -/
theorem alpha_le {Phi : ℝ → ℝ} {lam m : ℝ} {S : ℕ → ℝ} {odd : ℕ → Bool}
    (hodd : ∀ s : ℝ, 0 ≤ s →
      (1 / 3) * Real.exp (-s) + Phi (s + Real.log (3 / 2)) - Phi s ≤ lam)
    (heven : ∀ s : ℝ, Real.log 2 < s → Phi (s - Real.log 2) - Phi s ≤ lam)
    (hS : ∀ i : ℕ, 0 ≤ S i)
    (htrans : ∀ i : ℕ,
      (odd i = true ∧ S (i + 1) = S i + Real.log (3 / 2)) ∨
      (odd i = false ∧ Real.log 2 < S i ∧ S (i + 1) = S i - Real.log 2))
    (hm : ∀ s : ℝ, m ≤ Phi s)
    (L : ℕ) :
    alpha S odd L ≤ lam * L + Phi (S 0) - m := by
  have h := alpha_add_phi_le hodd heven hS htrans L
  have hphi := hm (S L)
  linarith

/-- Numeric form from n-e2dc1b568d: with the LP certificate rate
`lam = 0.15347` (above the breakpoint maxima `0.15346195`, `0.15346185`)
and `Phi (S 0) - m ≤ 0.322628`, `alpha ≤ 0.15347 * L + 0.322628`.
The certificate inequalities themselves are explicit hypotheses. -/
theorem alpha_le_numeric {Phi : ℝ → ℝ} {m : ℝ} {S : ℕ → ℝ} {odd : ℕ → Bool}
    (hodd : ∀ s : ℝ, 0 ≤ s →
      (1 / 3) * Real.exp (-s) + Phi (s + Real.log (3 / 2)) - Phi s ≤ 0.15347)
    (heven : ∀ s : ℝ, Real.log 2 < s →
      Phi (s - Real.log 2) - Phi s ≤ 0.15347)
    (hS : ∀ i : ℕ, 0 ≤ S i)
    (htrans : ∀ i : ℕ,
      (odd i = true ∧ S (i + 1) = S i + Real.log (3 / 2)) ∨
      (odd i = false ∧ Real.log 2 < S i ∧ S (i + 1) = S i - Real.log 2))
    (hm : ∀ s : ℝ, m ≤ Phi s)
    (hgap : Phi (S 0) - m ≤ 0.322628)
    (L : ℕ) :
    alpha S odd L ≤ 0.15347 * L + 0.322628 := by
  have h := alpha_le hodd heven hS htrans hm L
  linarith

/-- Merging-length consequence: if a merging word must have
`alpha ≥ tau + 0.667`, then `(tau + 0.667 - 0.322628) / 0.15347 ≤ L`.
Note strict `<` does not follow from the non-strict hypotheses. -/
theorem merge_length_ge {S : ℕ → ℝ} {odd : ℕ → Bool} {tau : ℝ} {L : ℕ}
    (halpha : alpha S odd L ≤ 0.15347 * (L : ℝ) + 0.322628)
    (hmerge : tau + 0.667 ≤ alpha S odd L) :
    (tau + 0.667 - 0.322628) / 0.15347 ≤ L := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.15347)]
  have hcomm : (L : ℝ) * 0.15347 = 0.15347 * (L : ℝ) := by ring
  linarith

/-- Certificate rate dominates the stated breakpoint maxima. -/
theorem rate_dominates : (0.15346195 : ℝ) < 0.15347 ∧ (0.15346185 : ℝ) < 0.15347 := by
  constructor <;> norm_num

end CollatzConjecture.AlphaPotentialTelescoping
