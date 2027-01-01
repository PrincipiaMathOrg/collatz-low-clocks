import Collatz.Community.Ledger.BohmSontacchiMod5

/-!
# Two-sided bounds for the mod-5 Böhm–Sontacchi polynomials `Htilde q`

`BohmSontacchiMod5` defines `Htilde 0 = 4 + 3X + 4X^2`,
`Htilde 1 = 4 + 7X + 15X^2 + 10X^3 + 4X^4` and
`Htilde (q+2) = (1 + X + 2X^2) Htilde (q+1) - X^4 Htilde q`, and shows that
`|T_5(0)|` is a coefficient of `Htilde q`. This file bounds those coefficients from both
sides with no complex analysis.

* `Htilde_coeff_nonneg`: every coefficient of `Htilde q` is nonnegative.
* `Htilde_eval_le`: `Htilde q (5/2) ≤ (73/2) · 13^q`. At `z = 5/2`,
  `1 + z + 2z^2 = 16` and `z^4 = 625/16`, and `16 - 625/(16·13) = 2703/208 < 13`, so
  `Htilde (q+1) (5/2) ≤ 13 · Htilde q (5/2)` propagates (`Htilde_eval_ratio`).
* `Htilde_coeff_upper`: `coeff K (Htilde q) ≤ (73/2) · 13^q · (2/5)^K`.
* `Htilde_step_dom`: `h_{q+1,m} ≥ h_{q,m} + h_{q,m-1} + h_{q,m-2}`, i.e. coefficientwise
  `(1 + X + X^2) · Htilde q ≤ Htilde (q+1)`.
* `Htilde_coeff_lower`: `4 · coeff m ((1 + X + X^2)^q) ≤ coeff m (Htilde q)`.
* `Htilde_coeff_vanish`, `Htilde_boundary`: `Htilde q` has degree `2q + 2`, with
  `coeff (2q+1) = (q+1)(2q+3)` and `coeff (2q+2) = 4`.
-/

namespace CollatzConjecture.BohmSontacchiMod5Bounds

open Polynomial CollatzConjecture.BohmSontacchiMod5

theorem Htilde_rec (q : ℕ) :
    Htilde (q + 2) = (1 + X + 2 * X ^ 2) * Htilde (q + 1) - X ^ 4 * Htilde q := by
  rw [Htilde]

theorem Htilde_coeff_rec (q m : ℕ) :
    (Htilde (q + 2)).coeff m =
      (Htilde (q + 1)).coeff m +
      (if 1 ≤ m then (Htilde (q + 1)).coeff (m - 1) else 0) +
      2 * (if 2 ≤ m then (Htilde (q + 1)).coeff (m - 2) else 0) -
      (if 4 ≤ m then (Htilde q).coeff (m - 4) else 0) := by
  have e : (1 + X + 2 * X ^ 2) * Htilde (q + 1) =
      Htilde (q + 1) + X ^ 1 * Htilde (q + 1) + C 2 * (X ^ 2 * Htilde (q + 1)) := by
    rw [show (C (2 : ℤ)) = (2 : Polynomial ℤ) by simp]; ring
  rw [Htilde_rec q, coeff_sub, e, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_pow_mul', coeff_X_pow_mul']

theorem Htilde_zero_coeff (k : ℕ) :
    (Htilde 0).coeff k = if k = 0 then 4 else if k = 1 then 3 else if k = 2 then 4 else 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [Htilde, coeff_X, coeff_X_pow]

theorem Htilde_one_coeff (k : ℕ) :
    (Htilde 1).coeff k =
      if k = 0 then 4 else if k = 1 then 7 else if k = 2 then 15 else
      if k = 3 then 10 else if k = 4 then 4 else 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [Htilde, coeff_X, coeff_X_pow]

theorem Htilde_nonneg_dom (q : ℕ) :
    (∀ m, 0 ≤ (Htilde q).coeff m) ∧ (∀ m, (Htilde q).coeff m ≤ (Htilde (q + 1)).coeff (m + 2)) :=
  rec_coeff_nonneg_and_dom Htilde Htilde_rec
    (fun m => by rw [Htilde_zero_coeff]; split_ifs <;> norm_num)
    (fun m => by rw [Htilde_one_coeff]; split_ifs <;> norm_num)
    (fun m => by
      rw [Htilde_zero_coeff, Htilde_one_coeff]
      rcases m with _ | _ | _ | m <;> simp) q

/-- Every coefficient of `Htilde q` is nonnegative. -/
theorem Htilde_coeff_nonneg (q m : ℕ) : 0 ≤ (Htilde q).coeff m := (Htilde_nonneg_dom q).1 m

/-- The value of `Htilde q` at `5/2`. -/
noncomputable def E (q : ℕ) : ℚ := aeval (5 / 2 : ℚ) (Htilde q)

theorem E_zero : E 0 = 73 / 2 := by
  simp [E, Htilde, map_ofNat]; norm_num

theorem E_one : E 1 = 1711 / 4 := by
  simp [E, Htilde, map_ofNat]; norm_num

theorem E_rec (q : ℕ) : E (q + 2) = 16 * E (q + 1) - 625 / 16 * E q := by
  simp only [E, Htilde_rec q, map_sub, map_mul, map_add, map_one, map_pow, aeval_X,
    map_ofNat]
  norm_num

theorem coeff_mul_le_E (q K : ℕ) : ((Htilde q).coeff K : ℚ) * (5 / 2) ^ K ≤ E q := by
  rw [E, aeval_eq_sum_range]
  by_cases hK : K ≤ (Htilde q).natDegree
  · have := Finset.single_le_sum (f := fun i => (Htilde q).coeff i • (5 / 2 : ℚ) ^ i)
      (fun i _ => by
        simp only [zsmul_eq_mul]
        exact mul_nonneg (by exact_mod_cast Htilde_coeff_nonneg q i) (by positivity))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))
    simpa [zsmul_eq_mul] using this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [Int.cast_zero, zero_mul]
    exact Finset.sum_nonneg (fun i _ => by
      simp only [zsmul_eq_mul]
      exact mul_nonneg (by exact_mod_cast Htilde_coeff_nonneg q i) (by positivity))

theorem E_nonneg (q : ℕ) : 0 ≤ E q := by
  have := coeff_mul_le_E q 0
  have h0 : (0 : ℚ) ≤ (Htilde q).coeff 0 := by exact_mod_cast Htilde_coeff_nonneg q 0
  simp at this; linarith

/-- **Ratio bound:** `Htilde (q+1) (5/2) ≤ 13 · Htilde q (5/2)`. -/
theorem Htilde_eval_ratio : ∀ q, E (q + 1) ≤ 13 * E q
  | 0 => by rw [E_zero, E_one]; norm_num
  | q + 1 => by
    have ih := Htilde_eval_ratio q
    have h0 := E_nonneg (q + 1)
    rw [E_rec]
    nlinarith

/-- **Upper bound at `5/2`:** `Htilde q (5/2) ≤ (73/2) · 13^q`. -/
theorem Htilde_eval_le : ∀ q, E q ≤ 73 / 2 * 13 ^ q
  | 0 => by rw [E_zero]; norm_num
  | q + 1 => by
    have := Htilde_eval_ratio q
    have := Htilde_eval_le q
    rw [pow_succ]; nlinarith

/-- **Coefficient upper bound:** `coeff K (Htilde q) ≤ (73/2) · 13^q · (2/5)^K`. -/
theorem Htilde_coeff_upper (q K : ℕ) :
    ((Htilde q).coeff K : ℚ) ≤ 73 / 2 * 13 ^ q * (2 / 5) ^ K := by
  have h1 := coeff_mul_le_E q K
  have h2 := Htilde_eval_le q
  have hp : (0 : ℚ) < (5 / 2) ^ K := by positivity
  have e : ((2 : ℚ) / 5) ^ K * (5 / 2) ^ K = 1 := by
    rw [← mul_pow]; norm_num
  calc ((Htilde q).coeff K : ℚ) = (Htilde q).coeff K * (5 / 2) ^ K * (2 / 5) ^ K := by
        rw [mul_assoc, mul_comm ((5 / 2 : ℚ) ^ K), e, mul_one]
    _ ≤ 73 / 2 * 13 ^ q * (2 / 5) ^ K :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)

theorem coeff_tri (F : Polynomial ℤ) (m : ℕ) :
    ((1 + X + X ^ 2) * F).coeff m =
      F.coeff m + (if 1 ≤ m then F.coeff (m - 1) else 0) +
        (if 2 ≤ m then F.coeff (m - 2) else 0) := by
  rw [show (1 + X + X ^ 2) * F = F + X ^ 1 * F + X ^ 2 * F by ring, coeff_add, coeff_add,
    coeff_X_pow_mul', coeff_X_pow_mul']

/-- **One-step domination:** `(1 + X + X^2) · Htilde q ≤ Htilde (q+1)` coefficientwise,
i.e. `h_{q+1,m} ≥ h_{q,m} + h_{q,m-1} + h_{q,m-2}`. -/
theorem Htilde_step_dom : ∀ q m, ((1 + X + X ^ 2) * Htilde q).coeff m ≤ (Htilde (q + 1)).coeff m
  | 0, m => by
    have e : Htilde 1 = (1 + X + X ^ 2) * Htilde 0 + X ^ 2 * (4 + 3 * X) := by
      simp only [Htilde]; ring
    rw [e, coeff_add, coeff_X_pow_mul']
    have : ∀ k, 0 ≤ ((4 : Polynomial ℤ) + 3 * X).coeff k := by
      intro k; rcases k with _ | _ | k <;> simp [coeff_X]
    split_ifs
    · linarith [this (m - 2)]
    · simp
  | q + 1, m => by
    have e : Htilde (q + 2) = (1 + X + X ^ 2) * Htilde (q + 1) +
        (X ^ 2 * Htilde (q + 1) - X ^ 4 * Htilde q) := by
      rw [Htilde_rec]; ring
    rw [e, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
    have hnn := Htilde_coeff_nonneg (q + 1) (m - 2)
    have hd := (Htilde_nonneg_dom q).2 (m - 4)
    split_ifs with h2 h4 h4
    · rw [show m - 4 + 2 = m - 2 by omega] at hd; linarith
    · linarith
    · omega
    · simp

/-- **Trinomial lower bound:** `4 · coeff m ((1 + X + X^2)^q) ≤ coeff m (Htilde q)`. -/
theorem Htilde_coeff_lower : ∀ q m, 4 * ((1 + X + X ^ 2 : Polynomial ℤ) ^ q).coeff m ≤
    (Htilde q).coeff m
  | 0, m => by
    rw [pow_zero, coeff_one]
    split_ifs with h
    · subst h; rw [Htilde_zero_coeff]; simp
    · simpa using Htilde_coeff_nonneg 0 m
  | q + 1, m => by
    have ih := Htilde_coeff_lower q
    rw [pow_succ', coeff_tri]
    have hs := Htilde_step_dom q m
    rw [coeff_tri] at hs
    have := ih m; have := ih (m - 1); have := ih (m - 2)
    split_ifs at hs ⊢ <;> linarith

/-- `Htilde q` vanishes above degree `2q + 2`. -/
theorem Htilde_coeff_vanish : ∀ q m, 2 * q + 2 < m → (Htilde q).coeff m = 0
  | 0, m, h => by rw [Htilde_zero_coeff]; split_ifs <;> omega
  | 1, m, h => by rw [Htilde_one_coeff]; split_ifs <;> omega
  | q + 2, m, h => by
    rw [Htilde_coeff_rec, Htilde_coeff_vanish (q + 1) m (by omega),
      Htilde_coeff_vanish (q + 1) (m - 1) (by omega), Htilde_coeff_vanish (q + 1) (m - 2) (by omega),
      Htilde_coeff_vanish q (m - 4) (by omega)]
    simp

/-- **Boundary formula:** `coeff (2q+1) (Htilde q) = (q+1)(2q+3)` and
`coeff (2q+2) (Htilde q) = 4`. -/
theorem Htilde_boundary : ∀ q : ℕ,
    (Htilde q).coeff (2 * q + 1) = ((q : ℤ) + 1) * (2 * q + 3) ∧ (Htilde q).coeff (2 * q + 2) = 4
  | 0 => by simp [Htilde_zero_coeff]
  | 1 => by norm_num [Htilde_one_coeff]
  | q + 2 => by
    obtain ⟨h1, h2⟩ := Htilde_boundary (q + 1)
    obtain ⟨h3, h4⟩ := Htilde_boundary q
    have v1 := Htilde_coeff_vanish (q + 1) (2 * (q + 2) + 1) (by omega)
    have v2 := Htilde_coeff_vanish (q + 1) (2 * (q + 2) + 2) (by omega)
    have v3 := Htilde_coeff_vanish (q + 1) (2 * (q + 2) + 2 - 1) (by omega)
    constructor
    · rw [Htilde_coeff_rec, v1, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        show 2 * (q + 2) + 1 - 1 = 2 * (q + 1) + 2 by omega,
        show 2 * (q + 2) + 1 - 2 = 2 * (q + 1) + 1 by omega,
        show 2 * (q + 2) + 1 - 4 = 2 * q + 1 by omega, h1, h2, h3]
      push_cast; ring
    · rw [Htilde_coeff_rec, v2, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), v3,
        show 2 * (q + 2) + 2 - 2 = 2 * (q + 1) + 2 by omega,
        show 2 * (q + 2) + 2 - 4 = 2 * q + 2 by omega, h2, h4]
      norm_num

end CollatzConjecture.BohmSontacchiMod5Bounds
