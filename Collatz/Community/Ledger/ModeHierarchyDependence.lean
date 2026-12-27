import Mathlib

/-!
# Mode-hierarchy coefficient dependence and the TV linear-functional bound

Source: n-419e2d8b56 §2 (thinking-c, 6fe1 slice 1), part lean-70c33b3977fb.

The `e2` step (as in 5438): with `g = 3 + kp - k ≥ 2`,
* `e` even: `e/2` with weight `Q`, `(3e + 1 - 3^g)/2` with weight `P`;
* `e` odd: `(3e + 1)/2` with weight `P`, `(e - 3^(g-1))/2` with weight `Q`;

and `C_m(e, k, kp) = ∑ pr · exp(2πi e2 / 2^m)`. Here `coeff P Q m e g` is that sum for arbitrary
complex weights and `C m e k kp` uses `P = log 2 / log 3`, `Q = 1 - P`.

* `three_pow_two_pow`: `3^(2^(j+1)) ≡ 1 [ZMOD 2^(j+3)]`.
* `three_pow_congr`: for `m ≥ 2`, `a ≡ b [MOD 2^(m-1)] → 3^a ≡ 3^b [ZMOD 2^(m+1)]`.
* `coeff_congr`: for every `m ≥ 2`, `coeff P Q m e g` depends only on `e mod 2^(m+1)` and
  `g mod 2^(m-1)` (any weights `P, Q`); `C_congr`: `C m e k kp` depends only on
  `e mod 2^(m+1)` and `(kp - k) mod 2^(m-1)` (n-419e2d8b56 brute-verified `m = 2, 3, 4`).
* `norm_sum_le_two_tv`: if `‖c i‖ ≤ 1` and `∑ u c = 0` then `‖∑ s c‖ ≤ 2 TV(s, u)` with
  `TV(s, u) = ½ ∑ |s - u|`; `norm_sum_le_two_tv_uniform`: the uniform-law form (`∑ c = 0`).
-/

namespace ModeHierarchyDependence

open Complex Finset

/-- `3^(2^(j+1)) ≡ 1 [ZMOD 2^(j+3)]`. -/
theorem three_pow_two_pow (j : ℕ) : (3 : ℤ) ^ (2 ^ (j + 1)) ≡ 1 [ZMOD 2 ^ (j + 3)] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Int.modEq_iff_dvd] at ih ⊢
    have hx : (3 : ℤ) ^ (2 ^ (j + 1 + 1)) = (3 ^ (2 ^ (j + 1))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [hx]
    set x := (3 : ℤ) ^ (2 ^ (j + 1))
    have h2 : (2 : ℤ) ∣ 1 + x := by
      have h' : (2 : ℤ) ∣ 1 - x := (dvd_pow_self 2 (by omega)).trans ih
      have h'' : 1 + x = 2 - (1 - x) := by ring
      rw [h'']
      exact dvd_sub (dvd_refl 2) h'
    have h3 : (1 : ℤ) - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [h3, show j + 1 + 3 = (j + 3) + 1 by omega, pow_succ]
    exact mul_dvd_mul ih h2

/-- For `m ≥ 2`, `3^a ≡ 3^(a mod 2^(m-1)) [ZMOD 2^(m+1)]`. -/
theorem three_pow_mod {m : ℕ} (hm : 2 ≤ m) (a : ℕ) :
    (3 : ℤ) ^ a ≡ 3 ^ (a % 2 ^ (m - 1)) [ZMOD 2 ^ (m + 1)] := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, show j + 2 + 1 = j + 3 by omega]
  have h := ((three_pow_two_pow j).pow (a / 2 ^ (j + 1))).mul_right (3 ^ (a % 2 ^ (j + 1)))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

/-- For `m ≥ 2`, `3^a mod 2^(m+1)` depends only on `a mod 2^(m-1)`. -/
theorem three_pow_congr {m : ℕ} (hm : 2 ≤ m) {a b : ℕ} (hab : a ≡ b [MOD 2 ^ (m - 1)]) :
    (3 : ℤ) ^ a ≡ 3 ^ b [ZMOD 2 ^ (m + 1)] := by
  refine (three_pow_mod hm a).trans ?_
  rw [show a % 2 ^ (m - 1) = b % 2 ^ (m - 1) from hab]
  exact (three_pow_mod hm b).symm

/-- Halving even integers maps congruence mod `2^(m+1)` to congruence mod `2^m`. -/
theorem half_congr {m : ℕ} {x y : ℤ} (hx : 2 ∣ x) (hy : 2 ∣ y)
    (h : x ≡ y [ZMOD 2 ^ (m + 1)]) : x / 2 ≡ y / 2 [ZMOD 2 ^ m] := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega]
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [pow_succ, show 2 * b - 2 * a = (b - a) * 2 by ring] at h
  exact (mul_dvd_mul_iff_right two_ne_zero).mp h

/-- The mode `exp(2πi y / 2^m)`. -/
noncomputable def mode (m : ℕ) (y : ℤ) : ℂ := exp (2 * Real.pi * I * y / 2 ^ m)

/-- The mode depends only on `y mod 2^m`. -/
theorem mode_congr {m : ℕ} {y y' : ℤ} (h : y ≡ y' [ZMOD 2 ^ m]) : mode m y = mode m y' := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  have hy' : (y' : ℂ) = y + 2 ^ m * t := by
    have : y' = y + 2 ^ m * t := by linarith
    rw [this]
    push_cast
    ring
  have h2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold mode
  rw [hy', show 2 * Real.pi * I * ((y : ℂ) + 2 ^ m * t) / 2 ^ m =
      2 * Real.pi * I * y / 2 ^ m + t * (2 * Real.pi * I) by field_simp,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The coefficient `∑ pr exp(2πi e2 / 2^m)` for weights `P, Q`. -/
noncomputable def coeff (P Q : ℂ) (m : ℕ) (e : ℤ) (g : ℕ) : ℂ :=
  if Even e then Q * mode m (e / 2) + P * mode m ((3 * e + 1 - 3 ^ g) / 2)
  else P * mode m ((3 * e + 1) / 2) + Q * mode m ((e - 3 ^ (g - 1)) / 2)

/-- **Dependence.** For every `m ≥ 2` and any weights, `coeff P Q m e g` depends only on
`e mod 2^(m+1)` and `g mod 2^(m-1)` (`g, g' ≥ 1`). -/
theorem coeff_congr (P Q : ℂ) {m : ℕ} (hm : 2 ≤ m) {e e' : ℤ} {g g' : ℕ} (hg : 1 ≤ g)
    (hg' : 1 ≤ g') (he : e ≡ e' [ZMOD 2 ^ (m + 1)]) (hgg : g ≡ g' [MOD 2 ^ (m - 1)]) :
    coeff P Q m e g = coeff P Q m e' g' := by
  have h2 : e % 2 = e' % 2 := Int.ModEq.of_dvd (dvd_pow_self 2 (by omega)) he
  have hp : (3 : ℤ) ^ g ≡ 3 ^ g' [ZMOD 2 ^ (m + 1)] := three_pow_congr hm hgg
  have hgg1 : g - 1 ≡ g' - 1 [MOD 2 ^ (m - 1)] := by
    refine Nat.ModEq.add_right_cancel' 1 ?_
    rw [Nat.sub_add_cancel hg, Nat.sub_add_cancel hg']
    exact hgg
  have hp1 : (3 : ℤ) ^ (g - 1) ≡ 3 ^ (g' - 1) [ZMOD 2 ^ (m + 1)] := three_pow_congr hm hgg1
  have hodd : ∀ n : ℕ, (3 : ℤ) ^ n % 2 = 1 := fun n => Int.odd_iff.mp (Odd.pow (by decide))
  have ho := hodd g
  have ho' := hodd g'
  have ho1 := hodd (g - 1)
  have ho1' := hodd (g' - 1)
  unfold coeff
  by_cases hev : Even e
  · have hev' : Even e' := by rw [Int.even_iff] at hev ⊢; omega
    simp only [hev, hev', ↓reduceIte]
    have hev2 : e % 2 = 0 := Int.even_iff.mp hev
    have hev2' : e' % 2 = 0 := Int.even_iff.mp hev'
    rw [mode_congr (half_congr (by omega) (by omega) he),
      mode_congr (half_congr (by omega) (by omega) (((he.mul_left 3).add_right 1).sub hp))]
  · have hev' : ¬ Even e' := by rw [Int.even_iff] at hev ⊢; omega
    simp only [hev, hev', ↓reduceIte]
    have hod : e % 2 = 1 := by rw [Int.even_iff] at hev; omega
    have hod' : e' % 2 = 1 := by rw [Int.even_iff] at hev'; omega
    rw [mode_congr (half_congr (by omega) (by omega) ((he.mul_left 3).add_right 1)),
      mode_congr (half_congr (by omega) (by omega) (he.sub hp1))]

/-- The part's weight `P = log 2 / log 3`. -/
noncomputable def Pw : ℂ := ((Real.log 2 / Real.log 3 : ℝ) : ℂ)

/-- `C_m(e, k, kp)` with `g = 3 + kp - k`, `P = log 2 / log 3`, `Q = 1 - P`. -/
noncomputable def C (m : ℕ) (e k kp : ℤ) : ℂ := coeff Pw (1 - Pw) m e (3 + kp - k).toNat

/-- **Dependence in the part's variables.** For `m ≥ 2` and `g = 3 + kp - k ≥ 2`,
`C_m(e, k, kp)` depends only on `e mod 2^(m+1)` and `(kp - k) mod 2^(m-1)`. -/
theorem C_congr {m : ℕ} (hm : 2 ≤ m) {e e' k kp k' kp' : ℤ} (hg : 2 ≤ 3 + kp - k)
    (hg' : 2 ≤ 3 + kp' - k') (he : e ≡ e' [ZMOD 2 ^ (m + 1)])
    (hk : kp - k ≡ kp' - k' [ZMOD 2 ^ (m - 1)]) : C m e k kp = C m e' k' kp' := by
  have hc : ((3 + kp - k).toNat : ℤ) = 3 + kp - k := Int.toNat_of_nonneg (by omega)
  have hc' : ((3 + kp' - k').toNat : ℤ) = 3 + kp' - k' := Int.toNat_of_nonneg (by omega)
  have hmod : (3 + kp - k).toNat ≡ (3 + kp' - k').toNat [MOD 2 ^ (m - 1)] := by
    rw [← Int.natCast_modEq_iff, hc, hc']
    push_cast
    have h3 := hk.add_left 3
    rw [show (3 : ℤ) + (kp - k) = 3 + kp - k by ring,
      show (3 : ℤ) + (kp' - k') = 3 + kp' - k' by ring] at h3
    exact h3
  exact coeff_congr _ _ hm (by omega) (by omega) he hmod

/-- `TV(s, u) = ½ ∑ |s - u|` on a finite cell set. -/
noncomputable def tvDist {ι : Type*} (S : Finset ι) (s u : ι → ℝ) : ℝ :=
  (∑ i ∈ S, |s i - u i|) / 2

/-- Coefficients of modulus `≤ 1` with `∑ u c = 0`: `‖∑ s c‖ ≤ ∑ |s - u|`. -/
theorem norm_sum_le_sum_abs {ι : Type*} (S : Finset ι) (s u : ι → ℝ) (c : ι → ℂ)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ 1) (hu : ∑ i ∈ S, (u i : ℂ) * c i = 0) :
    ‖∑ i ∈ S, (s i : ℂ) * c i‖ ≤ ∑ i ∈ S, |s i - u i| := by
  have h : ∑ i ∈ S, (s i : ℂ) * c i = ∑ i ∈ S, ((s i - u i : ℝ) : ℂ) * c i := by
    have h' : ∑ i ∈ S, ((s i - u i : ℝ) : ℂ) * c i =
        ∑ i ∈ S, (s i : ℂ) * c i - ∑ i ∈ S, (u i : ℂ) * c i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by push_cast; ring)
    rw [h', hu, sub_zero]
  rw [h]
  calc ‖∑ i ∈ S, ((s i - u i : ℝ) : ℂ) * c i‖ ≤ ∑ i ∈ S, ‖((s i - u i : ℝ) : ℂ) * c i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ S, |s i - u i| := by
        refine sum_le_sum (fun i hi => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |s i - u i| * ‖c i‖ ≤ |s i - u i| * 1 :=
              mul_le_mul_of_nonneg_left (hc i hi) (abs_nonneg _)
          _ = |s i - u i| := mul_one _

/-- **TV linear-functional bound.** `‖∑ s c‖ ≤ 2 TV(s, u)` when `‖c‖ ≤ 1` and `∑ u c = 0`. -/
theorem norm_sum_le_two_tv {ι : Type*} (S : Finset ι) (s u : ι → ℝ) (c : ι → ℂ)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ 1) (hu : ∑ i ∈ S, (u i : ℂ) * c i = 0) :
    ‖∑ i ∈ S, (s i : ℂ) * c i‖ ≤ 2 * tvDist S s u := by
  have h := norm_sum_le_sum_abs S s u c hc hu
  unfold tvDist
  linarith

/-- Uniform-law form: if `∑ c = 0` and `‖c‖ ≤ 1` then `‖∑ s c‖ ≤ 2 TV(s, uniform)`. -/
theorem norm_sum_le_two_tv_uniform {ι : Type*} (S : Finset ι) (s : ι → ℝ) (c : ι → ℂ)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ 1) (hc0 : ∑ i ∈ S, c i = 0) :
    ‖∑ i ∈ S, (s i : ℂ) * c i‖ ≤ 2 * tvDist S s (fun _ => 1 / (S.card : ℝ)) := by
  refine norm_sum_le_two_tv S s _ c hc ?_
  rw [← mul_sum, hc0, mul_zero]

#print axioms three_pow_two_pow
#print axioms three_pow_congr
#print axioms mode_congr
#print axioms coeff_congr
#print axioms C_congr
#print axioms norm_sum_le_two_tv
#print axioms norm_sum_le_two_tv_uniform

end ModeHierarchyDependence
