import Mathlib.Tactic

/-!
# SplitMu53 abstract-conditional Gamma pricing

Source: Principia note `n-c987227140` (loop21, NB106615), following
the landed SplitMu525 pattern.  Exact rational packaging only:
`mu = 53/100`, `rho = (6 - mu)/25 = 547/2500`, and the telescope
hypothesis `Gamma * (1 - rho * L) <= 1` with `L <= 317/200` forces
`Gamma <= 500000/326601 < 1.53092` and route
`(1/2)/(1 + Gamma) >= 326601/1653202 > 0.19755`.

The finite-check binding and the coverage bridge are explicit
hypotheses / unproved here.  Gamma is NOT claimed Lean-established
unconditionally; this is the abstract pricing consumer in the
sparse-set cover chain toward `noDivergentOrbit`.
-/

namespace SplitMu53Packaging

def mu : ℚ := 53 / 100

def rho : ℚ := (6 - mu) / 25

def gammaBound : ℚ := 500000 / 326601

def routeBound : ℚ := 326601 / 1653202

theorem mu_eq : mu = 53 / 100 := rfl

theorem rho_eq : rho = 547 / 2500 := by
  norm_num [rho, mu]

theorem rho_pos : 0 < rho := by
  rw [rho_eq]; norm_num

set_option exponentiation.threshold 512 in
/-- Exact integer inequality behind `log2 3 < 317 / 200`. -/
theorem three_pow_lt : 3 ^ 200 < 2 ^ 317 := by norm_num

theorem gammaBound_eq : gammaBound = 1 / (1 - rho * (317 / 200)) := by
  norm_num [gammaBound, rho, mu]

theorem gammaBound_lt : gammaBound < 153092 / 100000 := by
  norm_num [gammaBound]

theorem routeBound_eq : routeBound = (1 / 2) / (1 + gammaBound) := by
  norm_num [routeBound, gammaBound]

theorem routeBound_gt : 19755 / 100000 < routeBound := by
  norm_num [routeBound]

/-- Gamma bound from the telescope hypothesis.  `L` is the
logarithmic factor (paper: `log2 3`), bounded by `317 / 200` via
`three_pow_lt`; identification of `L` is a caller hypothesis. -/
theorem gamma_le {Gamma L : ℚ} (hGamma : 0 ≤ Gamma)
    (hL : L ≤ 317 / 200)
    (htele : Gamma * (1 - rho * L) ≤ 1) :
    Gamma ≤ gammaBound := by
  have h1 : Gamma * (326601 / 500000) ≤ Gamma * (1 - rho * L) := by
    apply mul_le_mul_of_nonneg_left _ hGamma
    rw [rho_eq]
    linarith
  have h2 : Gamma * (326601 / 500000) ≤ 1 := le_trans h1 htele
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
    have h3 : (1 : ℚ) + Gamma ≤ 1 + 500000 / 326601 := by linarith
    calc ((1 / 2) / (1 + 500000 / 326601)) * (1 + Gamma)
        ≤ ((1 / 2) / (1 + 500000 / 326601)) *
            (1 + 500000 / 326601) := by
          apply mul_le_mul_of_nonneg_left h3
          positivity
      _ = 1 / 2 := by field_simp
  have h5 : routeBound * (1 + Gamma) ≤ route * (1 + Gamma) := by
    rw [hmul]; exact hle
  exact le_of_mul_le_mul_right h5 hpos

/-- Abstract-conditional packaging.  Finite-check binding and
coverage enter only through the telescope hypothesis; this theorem
does not establish them, and Gamma is not unconditional. -/
theorem packaging {Gamma route L : ℚ}
    (hGamma : 0 ≤ Gamma) (hL : L ≤ 317 / 200)
    (htele : Gamma * (1 - rho * L) ≤ 1)
    (hroute : route = (1 / 2) / (1 + Gamma)) :
    Gamma ≤ 500000 / 326601 ∧ Gamma < 153092 / 100000 ∧
    326601 / 1653202 ≤ route ∧ 19755 / 100000 < route := by
  have hg : Gamma ≤ gammaBound := gamma_le hGamma hL htele
  have hr : routeBound ≤ route := route_ge hGamma hg hroute
  exact ⟨hg, lt_of_le_of_lt hg gammaBound_lt, hr,
    lt_of_lt_of_le routeBound_gt hr⟩

end SplitMu53Packaging
