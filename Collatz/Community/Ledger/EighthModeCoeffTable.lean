import Mathlib
import Collatz.Community.Ledger.ModeHierarchyDependence

/-!
# Eighth-mode coefficient table and uniform-cell cancellation

Source: thinking-c think-54387f645670 slice 1, note n-a3dd709bdc §1, §3; part lean-9a28751c29fb.

The e2 step (as in `ModeHierarchyDependence`, with `g = 3 + kp - k`): for `e` even the outcomes are
`e/2` (weight `Q`) and `(3e+1-3^g)/2` (weight `P`); for `e` odd they are `(3e+1)/2` (weight `P`) and
`(e-3^(g-1))/2` (weight `Q`). The quarter-mode coefficient `∑ pr · i^{e2}` is
`ModeHierarchyDependence.coeff P Q 2 e g` (there `mode 2 y = exp(2πi y/4) = i^y`).

With `ω = exp(iπ/4)` we write `ωⁿ = mode 3 n` (`mode3_eq_omega_zpow`), and `d = (g - 3) % 2`
(`= (kp - k) % 2`).

* **(i)** `coeff_two_eq` (any `g ≥ 1`, any complex weights): `coeff P Q 2 e g = tab P Q d e`, where
  `tab P Q d e = Q ωᵉ + P ω^{3e} f(d)` for `e` even and `Q ωᵉ h(d) + P ω^{3e+1}` for `e` odd, with
  `f(0) = -i`, `f(1) = 1`, `h(0) = ω⁻¹`, `h(1) = ω⁻³`. `C_two_eq` is the `(k, kp)` form.
* **(ii)** for real `P, Q`, `‖tab‖` depends only on `e mod 4` and `d`:
  `norm_tab_persist`: `|P + Q|` on `(e%4, d) ∈ {(0,1), (3,0)}`;
  `norm_tab_contract`: `|P - Q|` on `{(2,1), (1,0)}` (`= P - Q` when `Q ≤ P`);
  `norm_tab_middle`: `√(P² + Q²)` on the other four cells (`e` even with `d = 0`, `e` odd with `d = 1`).
  Each comes from `tab_factor`: `tab = ωᵃ (Q + P ωᵇ)` with `b` even, `b mod 8 ∈ {0,4,2/6}`.
* **(iii)** `tab_add_four`: `tab (e+4) = - tab e`, hence `sum_tab_eight`: the sum over any eight
  consecutive `e` is `0` for every `d`. `norm_sum_cells_le`: for **any** real cell shares `s d r`
  (`d < 2`, `r < 8`; the condition `∑ s = 1` is not needed),
  `‖∑ s · tab‖ ≤ ∑ |s - 1/16| · ‖tab‖`; `norm_sum_cells_le_tv`: `≤ ∑ |s - 1/16|` when
  `P, Q ≥ 0`, `P + Q = 1`.
-/

namespace EighthModeCoeffTable

open Complex Finset ModeHierarchyDependence

theorem mode_add (m : ℕ) (a b : ℤ) : mode m (a + b) = mode m a * mode m b := by
  unfold mode
  rw [← exp_add]
  congr 1
  push_cast
  ring

theorem mode_two (y : ℤ) : mode 2 y = mode 3 (2 * y) := by
  unfold mode
  congr 1
  push_cast
  ring

theorem mode_two_half {y : ℤ} (hy : 2 ∣ y) : mode 2 (y / 2) = mode 3 y := by
  rw [mode_two]
  congr 1
  omega

theorem mode3_congr {y y' : ℤ} (h : y % 8 = y' % 8) : mode 3 y = mode 3 y' := by
  apply mode_congr
  have h8 : (2 : ℤ) ^ 3 = 8 := by norm_num
  unfold Int.ModEq
  rw [h8]
  exact h

/-- `ω = exp(iπ/4)`: `ωⁿ = mode 3 n`. -/
theorem mode3_eq_omega_zpow (n : ℤ) : mode 3 n = exp (Real.pi / 4 * I) ^ n := by
  rw [← exp_int_mul]
  unfold mode
  congr 1
  ring

theorem norm_mode (m : ℕ) (y : ℤ) : ‖mode m y‖ = 1 := by
  calc ‖mode m y‖ = ‖exp (((2 * Real.pi * y / 2 ^ m : ℝ) : ℂ) * I)‖ := by
        unfold mode
        congr 2
        push_cast
        ring
    _ = 1 := norm_exp_ofReal_mul_I _

theorem mode3_zero : mode 3 0 = 1 := by
  unfold mode
  simp

theorem mode3_two : mode 3 2 = I := by
  calc mode 3 2 = exp ((Real.pi / 2 : ℂ) * I) := by
        unfold mode
        congr 1
        push_cast
        ring
    _ = I := by
        rw [exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        ring

theorem mode3_four : mode 3 4 = -1 := by
  calc mode 3 4 = exp ((Real.pi : ℂ) * I) := by
        unfold mode
        congr 1
        push_cast
        ring
    _ = -1 := exp_pi_mul_I

theorem mode3_add_four (y : ℤ) : mode 3 (y + 4) = - mode 3 y := by
  rw [mode_add, mode3_four]
  ring

theorem mode3_six : mode 3 6 = -I := by
  rw [show (6 : ℤ) = 2 + 4 by norm_num, mode3_add_four, mode3_two]

theorem mode3_neg_two : mode 3 (-2) = -I := by
  rw [mode3_congr (show (-2 : ℤ) % 8 = 6 % 8 by norm_num), mode3_six]

/-- `3^g mod 8` is `1` for `g` even and `3` for `g` odd. -/
theorem three_pow_mod_eight (g : ℕ) :
    ((3 : ℤ) ^ g % 8 = 1 ∧ g % 2 = 0) ∨ ((3 : ℤ) ^ g % 8 = 3 ∧ g % 2 = 1) := by
  have h := three_pow_mod (m := 2) le_rfl g
  have h8 : (2 : ℤ) ^ (2 + 1) = 8 := by norm_num
  have h2 : (2 : ℕ) ^ (2 - 1) = 2 := by norm_num
  unfold Int.ModEq at h
  rw [h8, h2] at h
  rcases Nat.mod_two_eq_zero_or_one g with hg | hg
  · left
    rw [hg] at h
    exact ⟨by simpa using h, hg⟩
  · right
    rw [hg] at h
    exact ⟨by simpa using h, hg⟩

/-- `f(d)`: `-i` for `d = 0`, `1` otherwise. -/
noncomputable def fd (d : ℤ) : ℂ := if d = 0 then -I else 1

/-- `h(d)`: `ω⁻¹ = mode 3 (-1)` for `d = 0`, `ω⁻³ = mode 3 (-3)` otherwise. -/
noncomputable def hd (d : ℤ) : ℂ := if d = 0 then mode 3 (-1) else mode 3 (-3)

/-- The closed-form table. -/
noncomputable def tab (P Q : ℂ) (d e : ℤ) : ℂ :=
  if Even e then Q * mode 3 e + P * mode 3 (3 * e) * fd d
  else Q * mode 3 e * hd d + P * mode 3 (3 * e + 1)

/-- **(i)** The quarter-mode coefficient equals the closed-form table, `d = (g - 3) % 2`. -/
theorem coeff_two_eq (P Q : ℂ) (e : ℤ) {g : ℕ} (hg : 1 ≤ g) :
    coeff P Q 2 e g = tab P Q (((g : ℤ) - 3) % 2) e := by
  unfold coeff tab
  by_cases he : Even e
  · have he2 : e % 2 = 0 := Int.even_iff.mp he
    simp only [he, ↓reduceIte]
    have h3 := three_pow_mod_eight g
    have hd1 : (2 : ℤ) ∣ e := by omega
    have hd2 : (2 : ℤ) ∣ 3 * e + 1 - 3 ^ g := by
      rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rw [mode_two_half hd1, mode_two_half hd2,
      show 3 * e + 1 - (3 : ℤ) ^ g = 3 * e + (1 - 3 ^ g) by ring, mode_add]
    have hf : mode 3 (1 - 3 ^ g) = fd (((g : ℤ) - 3) % 2) := by
      unfold fd
      rcases h3 with ⟨h, hg2⟩ | ⟨h, hg2⟩
      · rw [show ((g : ℤ) - 3) % 2 = 1 by omega, mode3_congr (show (1 - (3 : ℤ) ^ g) % 8 = 0 % 8
          by omega), mode3_zero]
        simp only [one_ne_zero, ↓reduceIte]
      · rw [show ((g : ℤ) - 3) % 2 = 0 by omega, mode3_congr (show (1 - (3 : ℤ) ^ g) % 8 = (-2) % 8
          by omega), mode3_neg_two]
        simp only [↓reduceIte]
    rw [hf]
    ring
  · have he2 : e % 2 = 1 := Int.odd_iff.mp (Int.not_even_iff_odd.mp he)
    simp only [he, ↓reduceIte]
    have h3 := three_pow_mod_eight (g - 1)
    have hd1 : (2 : ℤ) ∣ 3 * e + 1 := by omega
    have hd2 : (2 : ℤ) ∣ e - 3 ^ (g - 1) := by
      rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rw [mode_two_half hd1, mode_two_half hd2,
      show e - (3 : ℤ) ^ (g - 1) = e + (-3 ^ (g - 1)) by ring, mode_add 3 e (-3 ^ (g - 1))]
    have hh : mode 3 (-3 ^ (g - 1)) = hd (((g : ℤ) - 3) % 2) := by
      unfold hd
      rcases h3 with ⟨h, hg2⟩ | ⟨h, hg2⟩
      · rw [show ((g : ℤ) - 3) % 2 = 0 by omega]
        simp only [↓reduceIte]
        exact mode3_congr (by omega)
      · rw [show ((g : ℤ) - 3) % 2 = 1 by omega]
        simp only [one_ne_zero, ↓reduceIte]
        exact mode3_congr (by omega)
    rw [hh]
    ring

/-- **(i)**, `(k, kp)` form with `Pw = log 2 / log 3`: `C 2 e k kp = tab Pw (1 - Pw) ((kp - k) % 2) e`. -/
theorem C_two_eq (e k kp : ℤ) (hg : 1 ≤ 3 + kp - k) :
    C 2 e k kp = tab Pw (1 - Pw) ((kp - k) % 2) e := by
  unfold C
  have hn : ((3 + kp - k).toNat : ℤ) = 3 + kp - k := Int.toNat_of_nonneg (by omega)
  rw [coeff_two_eq _ _ _ (by omega)]
  congr 2
  omega

/-- Exponent `b` of the factorisation `tab = ωᵃ (Q + P ωᵇ)`. -/
def bIdx (d e : ℤ) : ℤ :=
  if Even e then (if d = 0 then 2 * e - 2 else 2 * e) else (if d = 0 then 2 * e + 2 else 2 * e + 4)

theorem tab_factor (P Q : ℂ) (d e : ℤ) :
    ∃ a : ℤ, tab P Q d e = mode 3 a * (Q + P * mode 3 (bIdx d e)) := by
  unfold tab bIdx fd hd
  by_cases he : Even e
  · simp only [he, ↓reduceIte]
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte]
      refine ⟨e, ?_⟩
      rw [show 3 * e = e + (2 * e - 2) + 2 by ring, mode_add 3 (e + (2 * e - 2)) 2,
        mode_add 3 e (2 * e - 2), mode3_two]
      linear_combination (-(P * mode 3 e * mode 3 (2 * e - 2))) * I_sq
    · simp only [hd0, ↓reduceIte]
      refine ⟨e, ?_⟩
      rw [show 3 * e = e + 2 * e by ring, mode_add 3 e (2 * e)]
      ring
  · simp only [he, ↓reduceIte]
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte]
      refine ⟨e + (-1), ?_⟩
      rw [show 3 * e + 1 = e + (-1) + (2 * e + 2) by ring, mode_add 3 (e + (-1)) (2 * e + 2),
        mode_add 3 e (-1)]
      ring
    · simp only [hd0, ↓reduceIte]
      refine ⟨e + (-3), ?_⟩
      rw [show 3 * e + 1 = e + (-3) + (2 * e + 4) by ring, mode_add 3 (e + (-3)) (2 * e + 4),
        mode_add 3 e (-3)]
      ring

theorem norm_tab (P Q : ℂ) (d e : ℤ) : ‖tab P Q d e‖ = ‖Q + P * mode 3 (bIdx d e)‖ := by
  obtain ⟨a, ha⟩ := tab_factor P Q d e
  rw [ha, norm_mul, norm_mode, one_mul]

/-- **(ii)** Persistence cells `(e%4, d) ∈ {(0,1), (3,0)}`: `‖tab‖ = |P + Q|`. -/
theorem norm_tab_persist (P Q : ℝ) {d e : ℤ}
    (h : (e % 4 = 0 ∧ d = 1) ∨ (e % 4 = 3 ∧ d = 0)) : ‖tab P Q d e‖ = |P + Q| := by
  rw [norm_tab]
  have hb : bIdx d e % 8 = 0 := by
    unfold bIdx
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · have he : Even e := Int.even_iff.mpr (by omega)
      simp only [he, one_ne_zero, ↓reduceIte]
      omega
    · have he : ¬ Even e := by rw [Int.even_iff]; omega
      simp only [he, ↓reduceIte]
      omega
  rw [mode3_congr (show bIdx d e % 8 = 0 % 8 by omega), mode3_zero, mul_one, add_comm,
    ← ofReal_add, norm_real, Real.norm_eq_abs]

/-- **(ii)** Contraction cells `(e%4, d) ∈ {(2,1), (1,0)}`: `‖tab‖ = |P - Q|`. -/
theorem norm_tab_contract (P Q : ℝ) {d e : ℤ}
    (h : (e % 4 = 2 ∧ d = 1) ∨ (e % 4 = 1 ∧ d = 0)) : ‖tab P Q d e‖ = |P - Q| := by
  rw [norm_tab]
  have hb : bIdx d e % 8 = 4 := by
    unfold bIdx
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · have he : Even e := Int.even_iff.mpr (by omega)
      simp only [he, one_ne_zero, ↓reduceIte]
      omega
    · have he : ¬ Even e := by rw [Int.even_iff]; omega
      simp only [he, ↓reduceIte]
      omega
  rw [mode3_congr (show bIdx d e % 8 = 4 % 8 by omega), mode3_four,
    show (Q : ℂ) + P * -1 = ((Q - P : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs,
    abs_sub_comm]

theorem norm_tab_contract_of_le (P Q : ℝ) (hQP : Q ≤ P) {d e : ℤ}
    (h : (e % 4 = 2 ∧ d = 1) ∨ (e % 4 = 1 ∧ d = 0)) : ‖tab P Q d e‖ = P - Q := by
  rw [norm_tab_contract P Q h, abs_of_nonneg (by linarith)]

/-- **(ii)** The other four cells (`d ∈ {0,1}`): `‖tab‖ = √(P² + Q²)`. -/
theorem norm_tab_middle (P Q : ℝ) {d e : ℤ}
    (h : (e % 2 = 0 ∧ d = 0) ∨ (e % 2 = 1 ∧ d = 1)) : ‖tab P Q d e‖ = √(P ^ 2 + Q ^ 2) := by
  rw [norm_tab]
  have hb : bIdx d e % 8 = 2 ∨ bIdx d e % 8 = 6 := by
    unfold bIdx
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · have he : Even e := Int.even_iff.mpr h1
      simp only [he, ↓reduceIte]
      omega
    · have he : ¬ Even e := by rw [Int.even_iff]; omega
      simp only [he, one_ne_zero, ↓reduceIte]
      omega
  rcases hb with hb | hb
  · rw [mode3_congr (show bIdx d e % 8 = 2 % 8 by omega), mode3_two, norm_add_mul_I]
    ring_nf
  · rw [mode3_congr (show bIdx d e % 8 = 6 % 8 by omega), mode3_six,
      show (Q : ℂ) + P * -I = (Q : ℂ) + ((-P : ℝ) : ℂ) * I by push_cast; ring, norm_add_mul_I]
    ring_nf

/-- `‖tab‖ ≤ 1` for weights `P, Q ≥ 0`, `P + Q = 1`. -/
theorem norm_tab_le_one {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q = 1) (d e : ℤ) :
    ‖tab P Q d e‖ ≤ 1 := by
  rw [norm_tab]
  calc ‖(Q : ℂ) + P * mode 3 (bIdx d e)‖ ≤ ‖(Q : ℂ)‖ + ‖(P : ℂ) * mode 3 (bIdx d e)‖ :=
        norm_add_le _ _
    _ = Q + P := by
        rw [norm_mul, norm_mode, mul_one, norm_real, norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hQ, abs_of_nonneg hP]
    _ = 1 := by linarith

/-- **(iii)** `tab (e + 4) = - tab e`. -/
theorem tab_add_four (P Q : ℂ) (d e : ℤ) : tab P Q d (e + 4) = - tab P Q d e := by
  have hpar : Even (e + 4) ↔ Even e := by simp only [Int.even_iff]; omega
  unfold tab
  rw [mode3_add_four, mode3_congr (show (3 * (e + 4)) % 8 = (3 * e + 4) % 8 by omega),
    mode3_add_four, mode3_congr (show (3 * (e + 4) + 1) % 8 = ((3 * e + 1) + 4) % 8 by omega),
    mode3_add_four]
  by_cases he : Even e
  · simp only [hpar, he, ↓reduceIte]
    ring
  · simp only [hpar, he, ↓reduceIte]
    ring

/-- **(iii)** The sum over any eight consecutive `e` vanishes, for every `d`. -/
theorem sum_tab_eight (P Q : ℂ) (d e₀ : ℤ) : ∑ r ∈ range 8, tab P Q d (e₀ + r) = 0 := by
  rw [show (8 : ℕ) = 4 + 4 from rfl, sum_range_add, ← sum_add_distrib]
  apply sum_eq_zero
  intro r _
  rw [show e₀ + ((4 + r : ℕ) : ℤ) = (e₀ + r) + 4 by push_cast; ring, tab_add_four]
  ring

/-- **(iii)** Uniform-cell cancellation: for any real cell shares `s d r` (`d < 2`, `r < 8`),
`‖∑ s · tab‖ ≤ ∑ |s - 1/16| · ‖tab‖`. -/
theorem norm_sum_cells_le (P Q : ℂ) (s : ℕ → ℕ → ℝ) :
    ‖∑ d ∈ range 2, ∑ r ∈ range 8, (s d r : ℂ) * tab P Q d r‖ ≤
      ∑ d ∈ range 2, ∑ r ∈ range 8, |s d r - 1 / 16| * ‖tab P Q d r‖ := by
  have hzero : ∀ d : ℕ, ∑ r ∈ range 8, tab P Q d (r : ℤ) = 0 := by
    intro d
    have := sum_tab_eight P Q d 0
    simpa using this
  have hsplit : ∑ d ∈ range 2, ∑ r ∈ range 8, (s d r : ℂ) * tab P Q d r =
      ∑ d ∈ range 2, ∑ r ∈ range 8, ((s d r - 1 / 16 : ℝ) : ℂ) * tab P Q d r := by
    apply sum_congr rfl
    intro d _
    have h1 : ∑ r ∈ range 8, ((s d r - 1 / 16 : ℝ) : ℂ) * tab P Q d r =
        ∑ r ∈ range 8, (s d r : ℂ) * tab P Q d r - (1 / 16) * ∑ r ∈ range 8, tab P Q d r := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl (fun r _ => by push_cast; ring)
    rw [h1, hzero d, mul_zero, sub_zero]
  rw [hsplit]
  calc ‖∑ d ∈ range 2, ∑ r ∈ range 8, ((s d r - 1 / 16 : ℝ) : ℂ) * tab P Q d r‖
      ≤ ∑ d ∈ range 2, ‖∑ r ∈ range 8, ((s d r - 1 / 16 : ℝ) : ℂ) * tab P Q d r‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ range 2, ∑ r ∈ range 8, ‖((s d r - 1 / 16 : ℝ) : ℂ) * tab P Q d r‖ :=
        sum_le_sum (fun d _ => norm_sum_le _ _)
    _ = ∑ d ∈ range 2, ∑ r ∈ range 8, |s d r - 1 / 16| * ‖tab P Q d r‖ := by
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro r _
        rw [norm_mul, norm_real, Real.norm_eq_abs]

/-- **(iii)** With `P, Q ≥ 0`, `P + Q = 1`: `‖∑ s · tab‖ ≤ ∑ |s - 1/16|` (`= 2 TV` to uniform). -/
theorem norm_sum_cells_le_tv {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q = 1)
    (s : ℕ → ℕ → ℝ) :
    ‖∑ d ∈ range 2, ∑ r ∈ range 8, (s d r : ℂ) * tab P Q d r‖ ≤
      ∑ d ∈ range 2, ∑ r ∈ range 8, |s d r - 1 / 16| := by
  refine (norm_sum_cells_le P Q s).trans (sum_le_sum (fun d _ => sum_le_sum (fun r _ => ?_)))
  calc |s d r - 1 / 16| * ‖tab P Q d r‖ ≤ |s d r - 1 / 16| * 1 :=
        mul_le_mul_of_nonneg_left (norm_tab_le_one hP hQ hPQ d r) (abs_nonneg _)
    _ = |s d r - 1 / 16| := mul_one _

#print axioms coeff_two_eq
#print axioms C_two_eq
#print axioms mode3_eq_omega_zpow
#print axioms norm_tab_persist
#print axioms norm_tab_contract
#print axioms norm_tab_contract_of_le
#print axioms norm_tab_middle
#print axioms norm_tab_le_one
#print axioms tab_add_four
#print axioms sum_tab_eight
#print axioms norm_sum_cells_le
#print axioms norm_sum_cells_le_tv

end EighthModeCoeffTable
