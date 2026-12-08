import Collatz.Ledger.ShortcutPoweredSurvival
import Collatz.Ledger.SyracuseSiblingRepair

/-! # Stationary weights on odd sibling chains -/

namespace CollatzConjecture

open Function Erdos1135.Tao

/-- The next sibling in the family with the same accelerated odd image. -/
def shortcutOddSibling (n : ℕ) : ℕ := 4 * n + 1

theorem shortcutOddSibling_odd (n : ℕ) : Odd (shortcutOddSibling n) :=
  Nat.odd_iff.mpr (by unfold shortcutOddSibling; omega)

theorem odd_shortcutOddSibling_iterate {n : ℕ} (hn : Odd n) (k : ℕ) :
    Odd (shortcutOddSibling^[k] n) := by
  induction k generalizing n with
  | zero => simpa using hn
  | succ k ih =>
      rw [iterate_succ_apply]
      exact ih (shortcutOddSibling_odd n)

theorem three_mul_shortcutOddSibling_iterate (n k : ℕ) :
    3 * shortcutOddSibling^[k] n + 1 = 4 ^ k * (3 * n + 1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ_apply, ih, pow_succ]
      unfold shortcutOddSibling
      ring

theorem shortcutOddSibling_iterate_mod_three (n k : ℕ) :
    shortcutOddSibling^[k] n % 3 = (n + k) % 3 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ_apply, ih]
      unfold shortcutOddSibling
      omega

theorem exists_odd_shortcutOddSibling_iff {v : ℕ} :
    (∃ u, Odd u ∧ shortcutOddSibling u = v) ↔ v % 8 = 5 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h := Nat.odd_iff.mp hu
    unfold shortcutOddSibling
    omega
  · intro hv
    refine ⟨(v - 1) / 4, Nat.odd_iff.mpr (by omega), ?_⟩
    unfold shortcutOddSibling
    omega

theorem syracuse_shortcutOddSibling_iterate (n k : ℕ) :
    syracuse (shortcutOddSibling^[k] n) = syracuse n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      rw [iterate_succ_apply, ih]
      exact (syracuse_four_mul_add_one_eq n).1

theorem syracuseExponent_shortcutOddSibling_iterate (n k : ℕ) :
    syracuseExponent (shortcutOddSibling^[k] n) = syracuseExponent n + 2 * k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ_apply, ih]
      have h : syracuseExponent (shortcutOddSibling n) = syracuseExponent n + 2 :=
        (syracuse_four_mul_add_one_eq n).2
      omega

private theorem stationary_profile_double {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (n : ℕ) :
    p (2 * n) = p n := by
  have he : Even (2 * n) := Nat.even_iff.mpr (by omega)
  have hstep : shortcutStep (2 * n) = n := by rw [shortcutStep, ite_eq_left he]; omega
  have hsurv : shortcutSurvival 1 (2 * n) = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
  rw [hp (2 * n), hstep, hsurv, one_mul]

private theorem stationary_odd_harmonicWeight {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) {n : ℕ} (hn : Odd n) :
    p n / (n : ℝ) = (3 / 2 : ℝ) * (p (shortcutStep n) / (shortcutStep n : ℝ)) := by
  have hJ : shortcutSurvival 1 n / (n : ℝ) = (3 / 2 : ℝ) / (shortcutStep n : ℝ) := by
    simpa [shortcutOddCount, Nat.not_even_iff_odd.mpr hn] using
      shortcutSurvival_div_eq_endpoint 1 hn.pos
  calc
    _ = (shortcutSurvival 1 n / (n : ℝ)) * p (shortcutStep n) := by rw [hp n]; ring
    _ = _ := by rw [hJ]; ring

/-- The sibling with two additional halving steps carries exactly one fourth
of the stationary reciprocal weight. -/
theorem stationary_harmonicWeight_four_mul_add_one {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) {n : ℕ} (hn : Odd n) :
    p (4 * n + 1) / ((4 * n + 1 : ℕ) : ℝ) = (1 / 4 : ℝ) * (p n / (n : ℝ)) := by
  have hv : Odd (4 * n + 1) := shortcutOddSibling_odd n
  have hstep : shortcutStep (4 * n + 1) = 4 * shortcutStep n := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv),
      shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
    have h := Nat.odd_iff.mp hn
    omega
  have hfour : p (4 * shortcutStep n) = p (shortcutStep n) := by
    rw [show 4 * shortcutStep n = 2 * (2 * shortcutStep n) by omega,
      stationary_profile_double hp, stationary_profile_double hp]
  rw [stationary_odd_harmonicWeight hp hv, hstep, hfour, stationary_odd_harmonicWeight hp hn,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem stationary_harmonicWeight_oddSibling_iterate {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) {n : ℕ} (hn : Odd n) (k : ℕ) :
    p (shortcutOddSibling^[k] n) / (shortcutOddSibling^[k] n : ℝ) =
      (1 / 4 : ℝ) ^ k * (p n / (n : ℝ)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ_apply, ih (shortcutOddSibling_odd n)]
      change (1 / 4 : ℝ) ^ k * (p (4 * n + 1) / ((4 * n + 1 : ℕ) : ℝ)) = _
      rw [stationary_harmonicWeight_four_mul_add_one hp hn, pow_succ, mul_assoc]

/-- The exact Dirichlet weight of any sibling, with the reciprocal factor
separated from the effect of the larger height. -/
theorem stationary_dirichletWeight_oddSibling_iterate {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) {n : ℕ} (hn : Odd n)
    (s : ℝ) (k : ℕ) :
    p (shortcutOddSibling^[k] n) / (shortcutOddSibling^[k] n : ℝ) ^ s =
      (1 / 4 : ℝ) ^ k * ((n : ℝ) / (shortcutOddSibling^[k] n : ℝ)) ^ (s - 1) *
        (p n / (n : ℝ) ^ s) := by
  let z := shortcutOddSibling^[k] n
  change p z / (z : ℝ) ^ s =
    (1 / 4 : ℝ) ^ k * ((n : ℝ) / (z : ℝ)) ^ (s - 1) * (p n / (n : ℝ) ^ s)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn.pos
  have hzR : (0 : ℝ) < z := by exact_mod_cast (odd_shortcutOddSibling_iterate hn k).pos
  have hw : p z / (z : ℝ) = (1 / 4 : ℝ) ^ k * (p n / (n : ℝ)) :=
    stationary_harmonicWeight_oddSibling_iterate hp hn k
  rw [Real.div_rpow hnR.le hzR.le, Real.rpow_sub hnR, Real.rpow_sub hzR]
  simp only [Real.rpow_one]
  calc
    _ = (p z / (z : ℝ)) * ((z : ℝ) / (z : ℝ) ^ s) := by
      field_simp [hzR.ne', (Real.rpow_pos_of_pos hzR s).ne']
    _ = _ := by
      rw [hw]
      field_simp [hnR.ne', hzR.ne', (Real.rpow_pos_of_pos hnR s).ne',
        (Real.rpow_pos_of_pos hzR s).ne']

#print axioms odd_shortcutOddSibling_iterate
#print axioms three_mul_shortcutOddSibling_iterate
#print axioms shortcutOddSibling_iterate_mod_three
#print axioms exists_odd_shortcutOddSibling_iff
#print axioms syracuse_shortcutOddSibling_iterate
#print axioms syracuseExponent_shortcutOddSibling_iterate
#print axioms stationary_harmonicWeight_four_mul_add_one
#print axioms stationary_harmonicWeight_oddSibling_iterate
#print axioms stationary_dirichletWeight_oddSibling_iterate

end CollatzConjecture
