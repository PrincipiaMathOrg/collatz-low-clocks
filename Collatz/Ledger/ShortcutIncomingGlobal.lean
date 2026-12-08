import Collatz.Ledger.ShortcutIncomingTransport

/-! # The global stationary contrast grouped by actual odd arrivals -/

namespace CollatzConjecture

/-- All dyadic lifts and all odd incoming branches recover the original
stationary contrast with exact normalization. -/
theorem stationaryDirichletContrast_eq_incomingTotal {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (hs : 1 < s) :
    3 * (1 - ((2 : ℝ)^(-s))^2) * stationaryDirichletContrast p s =
      (3 : ℝ)^s * ∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
        stationaryDirichletTerm p s y.val * shortcutIncomingTotal s y.val := by
  have hq : (1 : ℝ)/(2 : ℝ)^s = (2 : ℝ)^(-s) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hd := stationaryDirichletContrast_mul_eq_odd_weighted hbound hp hs
    (shortcutIncomingCoefficient ((2 : ℝ)^(-s)))
    (by simp [shortcutIncomingCoefficient, hq])
    (by simp [shortcutIncomingCoefficient, hq])
    (by simp [shortcutIncomingCoefficient, hq])
  rw [hq, tsum_odd_incomingCoefficient_stationaryDirichletTerm_eq hp hbound hs] at hd
  exact hd

/-- The exact incoming comparison at exponent three halves is equivalent
to the absence of divergent positive Collatz orbits. -/
theorem noDivergentOrbit_iff_incomingTotal_nonpos :
    NoDivergentOrbit ↔ ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      (∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
        stationaryDirichletTerm p (3/2) y.val * shortcutIncomingTotal (3/2) y.val) ≤ 0 := by
  rw [noDivergentOrbit_iff_stationaryDirichletContrast_threeHalves_nonpos]
  have h₃ : 0 < (3 : ℝ)^(3/2 : ℝ) := by positivity
  have h₂ : 0 < (3 : ℝ) * (1 - ((2 : ℝ)^(-(3/2 : ℝ)))^2) := by
    have hq : (2 : ℝ)^(-(3/2 : ℝ)) ≤ 9/25 := shortcutIncomingDyadicBase_le le_rfl
    have hsq := pow_le_pow_left₀ (by positivity) hq 2
    linarith only [hsq]
  constructor
  · intro h p hbound hp
    have heq := stationaryDirichletContrast_eq_incomingTotal hbound hp (by norm_num : (1 : ℝ) < 3/2)
    have hh := mul_nonpos_of_nonneg_of_nonpos h₂.le (h p hbound hp)
    rw [heq] at hh
    exact le_of_not_gt (fun hsign => (not_lt_of_ge hh) (mul_pos h₃ hsign))
  · intro h p hbound hp
    have heq := stationaryDirichletContrast_eq_incomingTotal hbound hp (by norm_num : (1 : ℝ) < 3/2)
    have hh := mul_nonpos_of_nonneg_of_nonpos h₃.le (h p hbound hp)
    rw [← heq] at hh
    exact le_of_not_gt (fun hsign => (not_lt_of_ge hh) (mul_pos h₂ hsign))

#print axioms stationaryDirichletContrast_eq_incomingTotal
#print axioms noDivergentOrbit_iff_incomingTotal_nonpos

end CollatzConjecture
