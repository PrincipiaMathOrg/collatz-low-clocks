import Collatz.Community.Ledger.R2OrdinaryLastDepartures

namespace CollatzConjecture.LeastShifted.R2

noncomputable section

def clockAlpha : ℝ := Real.log (3 / 2) / Real.log 3

theorem clockAlpha_pos : 0 < clockAlpha := by
  unfold clockAlpha
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem clockTheta_eq_three_sub_inv_alpha : clockTheta = 3 - 1 / clockAlpha := by
  have hL : Real.log (3 / 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne'
  have hK : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hJ : Real.log (9 / 8 : ℝ) = 3 * Real.log (3 / 2) - Real.log 3 := by
    calc
      Real.log (9 / 8 : ℝ) = Real.log ((3 / 2 : ℝ) ^ (3 : ℕ) / 3) := by norm_num
      _ = Real.log ((3 / 2 : ℝ) ^ (3 : ℕ)) - Real.log 3 :=
        Real.log_div (by positivity) (by norm_num)
      _ = _ := by rw [Real.log_pow]; norm_num
  unfold clockTheta clockAlpha
  rw [hJ]
  field_simp

theorem two_div_clockAlpha : (2 : ℝ) / clockAlpha = 5 + (1 - 2 * clockTheta) := by
  rw [clockTheta_eq_three_sub_inv_alpha]
  ring

def interceptPhase (M : ℕ) (b : ℝ) (m : ℕ) : ℝ :=
  Int.fract (2 * ((M + m : ℕ) : ℝ) / clockAlpha + b)

theorem interceptPhase_next (M : ℕ) (b : ℝ) (m : ℕ) :
    interceptPhase M b (m + 1) =
      Int.fract (interceptPhase M b m + (1 - 2 * clockTheta)) := by
  unfold interceptPhase
  rw [Int.fract_fract_add]
  have hraw : 2 * ((M + (m + 1) : ℕ) : ℝ) / clockAlpha + b =
      (2 * ((M + m : ℕ) : ℝ) / clockAlpha + b + (1 - 2 * clockTheta)) + 5 := by
    calc
      _ = (2 * ((M + m : ℕ) : ℝ) / clockAlpha + b) + 2 / clockAlpha := by
        push_cast
        ring
      _ = _ := by rw [two_div_clockAlpha]; ring
  rw [hraw]
  simpa using Int.fract_add_intCast
    (2 * ((M + m : ℕ) : ℝ) / clockAlpha + b + (1 - 2 * clockTheta)) (5 : ℤ)

theorem dyadicHeight_eq_negative_rpow (M m : ℕ) (u : ℝ) :
    dyadicHeight M m u = (2 : ℝ) ^ (M + m) * (3 / 2 : ℝ) ^ (-u) := by
  rw [dyadicHeight, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2), div_eq_mul_inv]

/-- The original intercept formulation: passing every test reconstructs actual
ordinary last departures, from rank six onward. No passing intercept is produced. -/
theorem intercept_tests_ordinary_last_departures
    (M : ℕ) (b : ℝ) (d p : ℕ → ℕ) (hM : 6 ≤ M)
    (ha : ∀ m, Allowed clockTheta (interceptPhase M b m) (d m) (p m))
    (ht : ∀ m, ModularTest (d m) (p m)
      ⌊dyadicHeight M m (interceptPhase M b m)⌋₊) :
    ∀ m, ⌊dyadicHeight M m (interceptPhase M b m)⌋₊ - 1 ≤ 2 ^ (M + m) ∧
      ∀ k, 0 < k → 2 ^ (M + m) <
        collatzStep^[k] (⌊dyadicHeight M m (interceptPhase M b m)⌋₊ - 1) :=
  canonical_tests_ordinary_last_departures M (interceptPhase M b) d p hM ha
    (interceptPhase_next M b) ht

theorem intercept_tests_unbounded_ordinary_orbit
    (M : ℕ) (b : ℝ) (d p : ℕ → ℕ)
    (ha : ∀ m, Allowed clockTheta (interceptPhase M b m) (d m) (p m))
    (ht : ∀ m, ModularTest (d m) (p m)
      ⌊dyadicHeight M m (interceptPhase M b m)⌋₊) :
    0 < ⌊dyadicHeight M 0 (interceptPhase M b 0)⌋₊ - 1 ∧
      ∀ B, ∃ k, B < collatzStep^[k]
        (⌊dyadicHeight M 0 (interceptPhase M b 0)⌋₊ - 1) :=
  canonical_tests_unbounded_ordinary_orbit M (interceptPhase M b) d p ha
    (interceptPhase_next M b) ht

#print axioms clockTheta_eq_three_sub_inv_alpha
#print axioms interceptPhase_next
#print axioms intercept_tests_ordinary_last_departures
#print axioms intercept_tests_unbounded_ordinary_orbit

end

end CollatzConjecture.LeastShifted.R2
