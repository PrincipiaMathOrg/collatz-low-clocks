import Mathlib

/-!
SplitMu525 abstract-conditional packaging.

Source: Principia findings note `n-ef1417ff39` (mu = 21/40 split
potential, loop24 finite checks).  This file proves only the exact
rational packaging: `rho = (6 - mu) / 25 = 219 / 1000`, the deep-diff
table bound, and that the telescope hypothesis
`Gamma * (1 - rho * L) <= 1` with `L <= 317 / 200` forces
`Gamma <= 200000 / 130577 < 1.53167` and route
`(1/2) / (1 + Gamma) >= 130577 / 661154 > 0.19749`.

The finite-check binding (that the listed/subclass counts and the
deep diffs really come from the loop24 phi/bins), the coverage
bridge, and both open Collatz steps are explicit hypotheses /
unproved here.  Gamma is NOT claimed Lean-established.
-/

namespace CollatzConjecture.SplitMu525Packaging

/-- Split-potential parameter `mu = 0.525`. -/
def mu : ℚ := 21 / 40

/-- Ratio bound `rho = (6 - mu) / 25`. -/
def rho : ℚ := (6 - mu) / 25

/-- Certified Gamma bound from `1 / (1 - rho * 317 / 200)`. -/
def gammaBound : ℚ := 200000 / 130577

/-- Route bound `(1/2) / (1 + gammaBound)`. -/
def routeBound : ℚ := 130577 / 661154

theorem mu_eq : mu = 21 / 40 := rfl

theorem rho_eq : rho = 219 / 1000 := by
  norm_num [rho, mu]

theorem rho_pos : 0 < rho := by
  rw [rho_eq]; norm_num

set_option exponentiation.threshold 512 in
/-- Exact integer inequality behind `log2 3 < 317 / 200`. -/
theorem three_pow_lt : 3 ^ 200 < 2 ^ 317 := by norm_num

theorem gammaBound_eq : gammaBound = 1 / (1 - rho * (317 / 200)) := by
  norm_num [gammaBound, rho, mu]

theorem gammaBound_lt : gammaBound < 153167 / 100000 := by
  norm_num [gammaBound]

theorem routeBound_eq : routeBound = (1 / 2) / (1 + gammaBound) := by
  norm_num [routeBound, gammaBound]

theorem routeBound_gt : 19749 / 100000 < routeBound := by
  norm_num [routeBound]

/-- Loop24 potential range constants (phi scaled by 10000). -/
theorem phi_range :
    (100100 : ℚ) / 10000 = 1001 / 100 ∧
    (-158750 : ℚ) / 10000 = -127 / 8 ∧
    100100 - (-158750) = 258850 := by
  norm_num

/-- Deep analytic diffs on the final loop24 phi, by code. -/
def deepDiffs : List (ℕ × ℚ) :=
  [(0, -13 / 100), (6, -7 / 100), (7, -1 / 100), (8, -1 / 100),
   (9, -85 / 1000), (10, -25 / 1000), (11, -25 / 1000),
   (12, -10 / 100), (46293, -55 / 1000), (46294, -4 / 100)]

/-- Every listed deep diff is at most `-0.01`, with equality only at
codes 7 and 8. -/
theorem deepDiffs_le :
    ∀ p ∈ deepDiffs, p.2 ≤ -1 / 100 := by
  intro p hp
  fin_cases hp <;> norm_num

theorem deepDiffs_max :
    (∀ p ∈ deepDiffs, p.2 ≤ -1 / 100) ∧
    (7, -1 / 100) ∈ deepDiffs ∧ (8, -1 / 100) ∈ deepDiffs :=
  ⟨deepDiffs_le, by norm_num [deepDiffs], by norm_num [deepDiffs]⟩

/-- Ratio form of `A / S <= rho`. -/
theorem ratio_le_of_div_le {A S : ℚ} (hS : 0 < S)
    (h : A / S ≤ rho) : A ≤ rho * S := by
  rw [div_le_iff₀ hS] at h
  exact h

/-- Gamma bound from the telescope hypothesis.  `L` is the
logarithmic factor (paper: `log2 3`), bounded by `317 / 200` via
`three_pow_lt`; the identification of `L` is a caller hypothesis. -/
theorem gamma_le {Gamma L : ℚ} (hGamma : 0 ≤ Gamma)
    (hL : L ≤ 317 / 200)
    (htele : Gamma * (1 - rho * L) ≤ 1) :
    Gamma ≤ gammaBound := by
  have h1 : Gamma * (130577 / 200000) ≤ Gamma * (1 - rho * L) := by
    apply mul_le_mul_of_nonneg_left _ hGamma
    rw [rho_eq]
    linarith
  have h2 : Gamma * (130577 / 200000) ≤ 1 := le_trans h1 htele
  norm_num [gammaBound]
  linarith

/-- Route lower bound from the Gamma bound. -/
theorem route_ge {Gamma route : ℚ} (hGamma : 0 ≤ Gamma)
    (hbound : Gamma ≤ gammaBound)
    (hroute : route = (1 / 2) / (1 + Gamma)) :
    routeBound ≤ route := by
  have hpos : (0 : ℚ) < 1 + Gamma := by linarith
  have hmul : route * (1 + Gamma) = 1 / 2 := by
    rw [hroute]
    field_simp
  have hle : routeBound * (1 + Gamma) ≤ 1 / 2 := by
    rw [routeBound_eq, gammaBound] at *
    have h3 : (1 : ℚ) + Gamma ≤ 1 + 200000 / 130577 := by linarith
    have h4 : (0 : ℚ) < 1 + (200000 : ℚ) / 130577 := by norm_num
    calc ((1 / 2) / (1 + 200000 / 130577)) * (1 + Gamma)
        ≤ ((1 / 2) / (1 + 200000 / 130577)) *
            (1 + 200000 / 130577) := by
          apply mul_le_mul_of_nonneg_left h3
          positivity
      _ = 1 / 2 := by field_simp
  have h5 : routeBound * (1 + Gamma) ≤ route * (1 + Gamma) := by
    rw [hmul]; exact hle
  exact le_of_mul_le_mul_right h5 hpos

/-- Abstract-conditional packaging.  The finite-check counts
(listed 45940 starts / 1679810340 candidates, subclass 396619 /
16230418078, both 0 blockers, NB = 94174 codes) and their binding
to the loop24 phi/bins enter only as hypotheses `hListed` /
`hSubclass` / `hDeep`; this theorem does not establish them. -/
theorem packaging {Gamma route L : ℚ}
    {listedBlockers subclassBlockers : ℕ}
    (hListed : listedBlockers = 0)
    (hSubclass : subclassBlockers = 0)
    (hDeep : ∀ p ∈ deepDiffs, p.2 ≤ -1 / 100)
    (hGamma : 0 ≤ Gamma) (hL : L ≤ 317 / 200)
    (htele : Gamma * (1 - rho * L) ≤ 1)
    (hroute : route = (1 / 2) / (1 + Gamma)) :
    listedBlockers = 0 ∧ subclassBlockers = 0 ∧
    (∀ p ∈ deepDiffs, p.2 ≤ -1 / 100) ∧
    Gamma ≤ 200000 / 130577 ∧ Gamma < 153167 / 100000 ∧
    130577 / 661154 ≤ route ∧ 19749 / 100000 < route := by
  have hg : Gamma ≤ gammaBound := gamma_le hGamma hL htele
  have hr : routeBound ≤ route := route_ge hGamma hg hroute
  refine ⟨hListed, hSubclass, hDeep, hg, ?_, hr, ?_⟩
  · exact lt_of_le_of_lt hg gammaBound_lt
  · exact lt_of_lt_of_le routeBound_gt hr

end CollatzConjecture.SplitMu525Packaging
