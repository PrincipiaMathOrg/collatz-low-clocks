import Mathlib

set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option exponentiation.threshold 1000

/-!
# Tilted restricted Cassia ratios: the variational formula, the optimal tilt and the gap asymptotic

Parity words avoiding `0^{Z+1}` (resp. `1^{L+1}`), weighted by `q = 3^s` per odd step, have
dominant pole `x_*(s)` and harmonic decay ratio `ρ(s) = 2^{-(s+1)}/x_*(s)`.  With `n = Z + 1`
(resp. `L + 1`) allowed run lengths and `S_n(x) = 1 + x + ⋯ + x^{n-1}`, both families are one
function of the pole,

  `F a n x = S_n(x)^a / (2 x^{1-a})`,

with `a = α = 1/log₂ 3` for no-`0^{Z+1}` (`rho0_eq_F`) and `a = β = 1 - α` for no-`1^{L+1}`
(`rho1_eq_F`, in the variable `y = q x_*`); every `x > 0` is the pole of exactly one tilt.

* `S_tangent`, `F_tangent` (weighted AM-GM): `F(x) ≥ F(x₀) (x/x₀)^{a m(x₀) - (1-a)}` where
  `m = Σ i x^i / Σ x^i` is the mean run length; strict for `x ≠ x₀`, `n ≥ 2`.
* `F_min_of_stationary`, `F_strict_min_of_stationary`: a point with `a m(x₀) = 1 - a` (the
  typical odd density equals `α`) is the unique strict global minimum: this is the optimal tilt.
* `F_phase_left`, `F_phase_right`: one-sided optimality (the `α` phase transition).
* `exists_stationary` (when `a (n-1) > 1 - a`) and `F_tendsto_zero_of_lt`
  (when `a (n-1) < 1 - a`, the ratio decays to `0`): the exact dichotomy.
  For `a = α` every `Z ≥ 1` has an optimum; for `a = β` exactly `L ≥ 2` do (`L = 1` decays).
* `Finf_ge` (`ρ_∞ = 1/(2 a^a (1-a)^{1-a})`, symmetric in `a ↔ 1 - a`), `F_eq_Finf`,
  `F_at_beta_le` (`min F ≤ ρ_∞ (1 - a (1-a)^n)`), and the **gap asymptotic**
  `gap_asymptotic`: along the optimal tilts,
  `(ρ_∞ - min F_n) / (ρ_∞ a (1-a)^n) → 1`, i.e.
  `ρ_∞ - ρ_Z(s_opt) ~ ρ_∞ α β^{Z+1}` and `ρ_∞ - ρ_L^{odd}(s_opt) ~ ρ_∞ β α^{L+1}`.
* Numerics (`α ∈ (306/485, 53/84)`): `no000_opt` (optimum `x ∈ [0.51276, 0.51282]`,
  `ρ_2(s_opt) ∈ (0.91910, 0.91911)`), `no000_tilt_helps` (`x_opt < x₂`, `s_opt > 0`, and
  `ρ_2(s_opt) < ρ_2(0) = 1/(2x₂) ∈ (0.9196, 0.9198)`); `no111_opt` (`y ∈ [3.937, 3.94]`,
  `ρ ∈ (0.6412, 0.6414)`); `no1111_opt` (`y ∈ [1.184, 1.1843]`, `ρ ∈ (0.8285, 0.8287)`).
* `no0Z_has_opt`, `no1L_has_opt`, `no11_decays`, `no0Z_gap_asymptotic`, `no1L_gap_asymptotic`.

Connection to Collatz: `F` is the exact decay ratio of the tilted, parity-restricted harmonic
(Cassia-type) sums over backward Collatz trees; these results identify the best tilt for each
restriction and show that the restricted ratios approach the unrestricted optimum
`ρ_∞ ≈ 0.96591` from below at the exact geometric rate `α β^{Z+1}` (resp. `β α^{L+1}`).
-/

namespace CollatzConjecture.TiltedCassiaOptimum

open Finset Filter Topology

/-! ### Definitions -/

/-- `S n x = 1 + x + ⋯ + x^{n-1}`. -/
noncomputable def S (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range n, x ^ i

/-- `T n x = Σ_{i<n} i x^i`. -/
noncomputable def T (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range n, (i : ℝ) * x ^ i

/-- Mean run length at the pole `x`: `m = T/S`. -/
noncomputable def m (n : ℕ) (x : ℝ) : ℝ := T n x / S n x

/-- The tilted ratio as a function of the pole: `F a n x = S_n(x)^a / (2 x^{1-a})`. -/
noncomputable def F (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := S n x ^ a / (2 * x ^ (1 - a))

/-- The unrestricted ratio (`n = ∞`, `S = 1/(1-x)`), for `0 < x < 1`. -/
noncomputable def Finf (a x : ℝ) : ℝ := 1 / (2 * x ^ (1 - a) * (1 - x) ^ a)

/-- `ρ_∞ = 1/(2 a^a (1-a)^{1-a})`. -/
noncomputable def rhoInf (a : ℝ) : ℝ := 1 / (2 * a ^ a * (1 - a) ^ (1 - a))

/-! ### Basic facts -/

theorem S_succ (n : ℕ) (x : ℝ) : S (n + 1) x = S n x + x ^ n := by
  simp [S, sum_range_succ]

theorem T_succ (n : ℕ) (x : ℝ) : T (n + 1) x = T n x + n * x ^ n := by
  simp [T, sum_range_succ]

theorem S_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 0 < S n x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold S
  rw [sum_range_succ']
  have : 0 ≤ ∑ i ∈ range k, x ^ (i + 1) := sum_nonneg fun i _ => by positivity
  simp only [pow_zero]
  linarith

theorem T_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T n x :=
  sum_nonneg fun i _ => by positivity

theorem m_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ m n x :=
  div_nonneg (T_nonneg n hx) (sum_nonneg fun i _ => by positivity)

theorem S_mul_one_sub (n : ℕ) (x : ℝ) : S n x * (1 - x) = 1 - x ^ n := by
  have := geom_sum_mul x n
  unfold S
  linear_combination -this

theorem T_mul_sq (n : ℕ) (x : ℝ) :
    T n x * (1 - x) ^ 2 = x * (1 - x ^ n) - n * x ^ n * (1 - x) := by
  induction n with
  | zero => simp [T]
  | succ k ih =>
    rw [T_succ]; push_cast
    linear_combination ih

/-- Closed form of the mean run length (truncated geometric law). -/
theorem m_formula {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    m n x = x / (1 - x) - n * x ^ n / (1 - x ^ n) := by
  have h1 : 0 < 1 - x := by linarith
  have hxn : x ^ n < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have h2 : 0 < 1 - x ^ n := by linarith
  have hS := S_mul_one_sub n x
  have hT := T_mul_sq n x
  have hSpos := S_pos hn hx0.le
  unfold m
  rw [div_eq_iff hSpos.ne']
  have hSe : S n x = (1 - x ^ n) / (1 - x) := by rw [eq_div_iff h1.ne']; exact hS
  have hTe : T n x = (x * (1 - x ^ n) - n * x ^ n * (1 - x)) / (1 - x) ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact hT
  rw [hSe, hTe]
  field_simp

/-! ### The tangent inequality (weighted AM-GM) -/

/-- `S n x ≥ S n x₀ (x/x₀)^{m(x₀)}`. -/
theorem S_tangent {n : ℕ} (hn : 1 ≤ n) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    S n x₀ * (x / x₀) ^ m n x₀ ≤ S n x := by
  have hS0 := S_pos hn hx₀.le
  set r := x / x₀ with hr
  have hrpos : 0 < r := div_pos hx hx₀
  set w : ℕ → ℝ := fun i => x₀ ^ i / S n x₀ with hw
  have hw1 : ∑ i ∈ range n, w i = 1 := by
    simp only [hw, ← sum_div]; exact div_self hS0.ne'
  have hgm := Real.geom_mean_le_arith_mean_weighted (range n) w (fun i => r ^ i)
    (fun i _ => by positivity) hw1 (fun i _ => by positivity)
  have hprod : ∏ i ∈ range n, (r ^ i) ^ w i = r ^ m n x₀ := by
    have : ∀ i ∈ range n, (r ^ i) ^ w i = r ^ ((i : ℝ) * w i) := fun i _ =>
      (Real.rpow_natCast_mul hrpos.le i (w i)).symm
    rw [prod_congr rfl this, ← Real.rpow_sum_of_pos hrpos]
    congr 1
    simp only [hw, m, T, sum_div, mul_div_assoc]
  have hsum : ∑ i ∈ range n, w i * r ^ i = S n x / S n x₀ := by
    simp only [hw, S, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [hr, div_pow]
    field_simp
  rw [hprod, hsum, le_div_iff₀ hS0] at hgm
  linarith

/-- Strict tangent inequality for `n ≥ 2`, `x ≠ x₀`. -/
theorem S_tangent_strict {n : ℕ} (hn : 2 ≤ n) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (hne : x ≠ x₀) : S n x₀ * (x / x₀) ^ m n x₀ < S n x := by
  have hS0 := S_pos (by omega : 1 ≤ n) hx₀.le
  set r := x / x₀ with hr
  have hrpos : 0 < r := div_pos hx hx₀
  have hr1 : r ≠ 1 := by
    rw [hr, Ne, div_eq_one_iff_eq hx₀.ne']; exact hne
  set w : ℕ → ℝ := fun i => x₀ ^ i / S n x₀ with hw
  have hw1 : ∑ i ∈ range n, w i = 1 := by
    simp only [hw, ← sum_div]; exact div_self hS0.ne'
  have hgm := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos (range n) w (fun i => r ^ i)
    (fun i _ => by positivity) hw1 (fun i _ => by positivity)).2
    ⟨0, by simp; omega, 1, by simp; omega, by simpa using hr1.symm⟩
  have hprod : ∏ i ∈ range n, (r ^ i) ^ w i = r ^ m n x₀ := by
    have : ∀ i ∈ range n, (r ^ i) ^ w i = r ^ ((i : ℝ) * w i) := fun i _ =>
      (Real.rpow_natCast_mul hrpos.le i (w i)).symm
    rw [prod_congr rfl this, ← Real.rpow_sum_of_pos hrpos]
    congr 1
    simp only [hw, m, T, sum_div, mul_div_assoc]
  have hsum : ∑ i ∈ range n, w i * r ^ i = S n x / S n x₀ := by
    simp only [hw, S, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [hr, div_pow]
    field_simp
  rw [hprod, hsum, lt_div_iff₀ hS0] at hgm
  linarith

/-- Rewriting `F(x₀) r^{a m - (1-a)}` as `(S(x₀) r^m)^a / (2 x^{1-a})` with `x = x₀ r`. -/
theorem F_mul_rpow {a : ℝ} {n : ℕ} (hn : 1 ≤ n) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    F a n x₀ * (x / x₀) ^ (a * m n x₀ - (1 - a)) =
      (S n x₀ * (x / x₀) ^ m n x₀) ^ a / (2 * x ^ (1 - a)) := by
  have hS0 := S_pos hn hx₀.le
  have hr : 0 < x / x₀ := div_pos hx hx₀
  have hx' : x = x₀ * (x / x₀) := by field_simp
  unfold F
  rw [Real.rpow_sub hr, Real.mul_rpow hS0.le (by positivity), ← Real.rpow_mul hr.le,
    mul_comm (m n x₀) a]
  conv_rhs => rw [hx', Real.mul_rpow hx₀.le hr.le]
  have h1 : 0 < x₀ ^ (1 - a) := by positivity
  have h2 : 0 < (x / x₀) ^ (1 - a) := by positivity
  field_simp

/-- **Tangent inequality for `F`**: `F(x) ≥ F(x₀) (x/x₀)^{a m(x₀) - (1-a)}`. -/
theorem F_tangent {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) {x₀ x : ℝ} (hx₀ : 0 < x₀)
    (hx : 0 < x) : F a n x₀ * (x / x₀) ^ (a * m n x₀ - (1 - a)) ≤ F a n x := by
  rw [F_mul_rpow hn hx₀ hx]
  unfold F
  have := S_tangent hn hx₀ hx
  gcongr
  exact mul_nonneg (S_pos hn hx₀.le).le (by positivity)

theorem F_tangent_strict {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {x₀ x : ℝ} (hx₀ : 0 < x₀)
    (hx : 0 < x) (hne : x ≠ x₀) :
    F a n x₀ * (x / x₀) ^ (a * m n x₀ - (1 - a)) < F a n x := by
  rw [F_mul_rpow (by omega) hx₀ hx]
  unfold F
  have := S_tangent_strict hn hx₀ hx hne
  have h0 : 0 ≤ S n x₀ * (x / x₀) ^ m n x₀ :=
    mul_nonneg (S_pos (by omega) hx₀.le).le (by positivity)
  have : (S n x₀ * (x / x₀) ^ m n x₀) ^ a < S n x ^ a := Real.rpow_lt_rpow h0 this ha
  exact div_lt_div_of_pos_right this (by positivity)

theorem F_pos (a : ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) : 0 < F a n x := by
  unfold F; have := S_pos hn hx.le; positivity

/-! ### The optimal tilt -/

/-- **A stationary point is the global minimum**: if `a m(x₀) = 1 - a` (typical odd density
`= α`) then `F(x₀) ≤ F(x)` for every `x > 0`. -/
theorem F_min_of_stationary {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hst : a * m n x₀ = 1 - a) {x : ℝ} (hx : 0 < x) : F a n x₀ ≤ F a n x := by
  have := F_tangent ha hn hx₀ hx
  rwa [hst, sub_self, Real.rpow_zero, mul_one] at this

/-- ... and it is the unique strict minimum (`n ≥ 2`). -/
theorem F_strict_min_of_stationary {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hst : a * m n x₀ = 1 - a) {x : ℝ} (hx : 0 < x) (hne : x ≠ x₀) :
    F a n x₀ < F a n x := by
  have := F_tangent_strict ha hn hx₀ hx hne
  rwa [hst, sub_self, Real.rpow_zero, mul_one] at this

/-- Phase transition, left side: if `a m(x₀) ≤ 1 - a` then `x₀` beats every smaller pole
(larger tilt). -/
theorem F_phase_left {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (h : a * m n x₀ ≤ 1 - a) {x : ℝ} (hx : 0 < x) (hxx : x ≤ x₀) : F a n x₀ ≤ F a n x := by
  have ht := F_tangent ha hn hx₀ hx
  have h1 : 1 ≤ (x / x₀) ^ (a * m n x₀ - (1 - a)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hx hx₀)
      ((div_le_one hx₀).2 hxx) (by linarith)
  have := F_pos a hn hx₀
  nlinarith

/-- Phase transition, right side: if `a m(x₀) ≥ 1 - a` then `x₀` beats every larger pole. -/
theorem F_phase_right {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (h : 1 - a ≤ a * m n x₀) {x : ℝ} (hxx : x₀ ≤ x) : F a n x₀ ≤ F a n x := by
  have hx : 0 < x := hx₀.trans_le hxx
  have ht := F_tangent ha hn hx₀ hx
  have h1 : 1 ≤ (x / x₀) ^ (a * m n x₀ - (1 - a)) :=
    Real.one_le_rpow ((one_le_div hx₀).2 hxx) (by linarith)
  have := F_pos a hn hx₀
  nlinarith

/-- If `x₀` has odd density above `α` (`a m(x₀) > 1 - a`) and `x*` is stationary, then
`x* < x₀` and the optimum strictly beats `x₀`. -/
theorem stationary_lt_of_gt {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {x₀ xs : ℝ}
    (hx₀ : 0 < x₀) (hxs : 0 < xs) (hst : a * m n xs = 1 - a) (h : 1 - a < a * m n x₀) :
    xs < x₀ ∧ F a n xs < F a n x₀ := by
  have hne : x₀ ≠ xs := by rintro rfl; linarith
  have hlt := F_strict_min_of_stationary ha hn hxs hst hx₀ hne
  refine ⟨?_, hlt⟩
  by_contra hle
  push Not at hle
  have := F_phase_right ha.le (by omega) hx₀ h.le hle
  linarith

/-! ### Existence of the optimum: the dichotomy `a (n-1) ≷ 1 - a` -/

theorem m_continuousOn {n : ℕ} (hn : 1 ≤ n) : ContinuousOn (m n) (Set.Ici 0) := by
  have hT : Continuous (T n) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_pow i)
  have hS : Continuous (S n) := continuous_finsetSum _ fun i _ => continuous_pow i
  exact (hT.continuousOn).div hS.continuousOn fun x hx => (S_pos hn hx).ne'

theorem m_zero {n : ℕ} : m n 0 = 0 := by
  unfold m T
  rw [sum_eq_zero fun i _ => ?_, zero_div]
  rcases Nat.eq_zero_or_pos i with h | h
  · simp [h]
  · simp [zero_pow h.ne']

/-- Lower bound `m_{k+1}(X) ≥ k X/(k + X)` for `X ≥ 1`. -/
theorem m_ge {k : ℕ} {X : ℝ} (hX : 1 ≤ X) : (k : ℝ) * X / (k + X) ≤ m (k + 1) X := by
  have hX0 : 0 < X := by linarith
  have hS := S_pos (by omega : 1 ≤ k + 1) hX0.le
  have hSk : S k X ≤ k * X ^ k / X := by
    rw [le_div_iff₀ hX0]
    have : S k X ≤ k * X ^ (k - 1) := by
      unfold S
      have := Finset.sum_le_card_nsmul (range k) (fun i => X ^ i) (X ^ (k - 1))
        (fun i hi => pow_le_pow_right₀ hX (by simp at hi; omega))
      simpa using this
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [S]
    · calc S k X * X ≤ k * X ^ (k - 1) * X := by gcongr
        _ = k * X ^ k := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h]
  have hT : (k : ℝ) * X ^ k ≤ T (k + 1) X := by
    rw [T_succ]; linarith [T_nonneg k hX0.le]
  unfold m
  rw [S_succ, div_le_div_iff₀ (by positivity) (by rw [← S_succ]; exact hS)]
  have hXk : 0 < X ^ k := by positivity
  have hSk' : S k X * X ≤ k * X ^ k := by rwa [le_div_iff₀ hX0] at hSk
  nlinarith [T_nonneg k hX0.le]

/-- **Existence of the optimal tilt** when `a (n - 1) > 1 - a`. -/
theorem exists_stationary {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n)
    (h : 1 - a < a * ((n : ℝ) - 1)) : ∃ x, 0 < x ∧ a * m n x = 1 - a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  push_cast at h
  set r := (1 - a) / a with hr
  have hk : r < k := by rw [hr, div_lt_iff₀ ha]; linarith
  have hr0 : 0 < r := div_pos (by linarith) ha
  set X := r * k / (k - r) + 1 with hX
  have hkr : 0 < (k : ℝ) - r := by linarith
  have hX1 : 1 ≤ X := by
    have : 0 ≤ r * k / (k - r) := by positivity
    rw [hX]; linarith
  have hmX : r ≤ m (k + 1) X := by
    refine le_trans ?_ (m_ge hX1)
    rw [le_div_iff₀ (by positivity), hX]
    field_simp
    nlinarith
  obtain ⟨x, hx, hmx⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ X)
    ((m_continuousOn (by omega : 1 ≤ k + 1)).mono Set.Icc_subset_Ici_self)
    (show r ∈ Set.Icc (m (k + 1) 0) (m (k + 1) X) from ⟨by rw [m_zero]; exact hr0.le, hmX⟩)
  have hx0 : 0 < x := by
    rcases hx.1.lt_or_eq with h' | h'
    · exact h'
    · subst h'; rw [m_zero] at hmx; linarith
  refine ⟨x, hx0, ?_⟩
  rw [hmx, hr]; field_simp

/-- **Decay when no optimum exists**: if `a (n - 1) < 1 - a` the ratio tends to `0` as the
pole goes to `∞` (e.g. `a = β`, `L = 1`: the no-`11` ratio decays). -/
theorem F_tendsto_zero_of_lt {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    (h : a * ((n : ℝ) - 1) < 1 - a) : Tendsto (F a n) atTop (𝓝 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  push_cast at h
  have hy : 0 < (1 - a) - k * a := by nlinarith
  have hup : Tendsto (fun x : ℝ => ((k : ℝ) + 1) ^ a / 2 * x ^ (-((1 - a) - k * a))) atTop
      (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hy).const_mul (((k : ℝ) + 1) ^ a / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (F_pos a (by omega) hx).le
  · filter_upwards [eventually_ge_atTop 1] with x hX
    have hX0 : 0 < x := by linarith
    have hS : S (k + 1) x ≤ ((k : ℝ) + 1) * x ^ k := by
      unfold S
      have := Finset.sum_le_card_nsmul (range (k + 1)) (fun i => x ^ i) (x ^ k)
        (fun i hi => pow_le_pow_right₀ hX (by simp at hi; omega))
      simpa using this
    have hSpos := S_pos (by omega : 1 ≤ k + 1) hX0.le
    unfold F
    have h1 : S (k + 1) x ^ a ≤ (((k : ℝ) + 1) * x ^ k) ^ a :=
      Real.rpow_le_rpow hSpos.le hS ha.le
    have h2 : (((k : ℝ) + 1) * x ^ k) ^ a = ((k : ℝ) + 1) ^ a * x ^ ((k : ℝ) * a) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast_mul hX0.le]
    have h3 : x ^ (-((1 - a) - k * a)) = x ^ ((k : ℝ) * a) / x ^ (1 - a) := by
      rw [← Real.rpow_sub hX0]; ring_nf
    rw [h3]
    calc S (k + 1) x ^ a / (2 * x ^ (1 - a))
        ≤ ((k : ℝ) + 1) ^ a * x ^ ((k : ℝ) * a) / (2 * x ^ (1 - a)) := by
          rw [← h2]; gcongr
      _ = ((k : ℝ) + 1) ^ a / 2 * (x ^ ((k : ℝ) * a) / x ^ (1 - a)) := by ring

/-! ### The unrestricted optimum and the gap -/

theorem rhoInf_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : 0 < rhoInf a := by
  unfold rhoInf
  have : 0 < 1 - a := by linarith
  positivity

/-- `ρ_∞` is symmetric under `a ↔ 1 - a`: both families share it. -/
theorem rhoInf_symm (a : ℝ) : rhoInf (1 - a) = rhoInf a := by
  unfold rhoInf; rw [sub_sub_cancel]; ring

theorem Finf_beta (a : ℝ) : Finf a (1 - a) = rhoInf a := by
  unfold Finf rhoInf; rw [sub_sub_cancel]; ring

/-- `F = F_∞ · (1 - x^n)^a` on `(0, 1)`. -/
theorem F_eq_Finf (a : ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    F a n x = Finf a x * (1 - x ^ n) ^ a := by
  have h1 : 0 < 1 - x := by linarith
  have hxn : x ^ n < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hSe : S n x = (1 - x ^ n) / (1 - x) := by
    rw [eq_div_iff h1.ne']; exact S_mul_one_sub n x
  unfold F Finf
  rw [hSe, Real.div_rpow (by linarith) h1.le]
  have : 0 < (1 - x) ^ a := by positivity
  have : 0 < x ^ (1 - a) := by positivity
  field_simp

/-- **Unrestricted optimum** (weighted AM-GM): `F_∞(x) ≥ ρ_∞`, with equality at `x = 1 - a`. -/
theorem Finf_ge {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    rhoInf a ≤ Finf a x := by
  have hb : 0 < 1 - a := by linarith
  have h1 : 0 < 1 - x := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hb.le ha.le (div_pos hx0 hb).le
    (div_pos h1 ha).le (by ring : (1 - a) + a = 1)
  rw [Real.div_rpow hx0.le hb.le, Real.div_rpow h1.le ha.le] at hgm
  have e : (1 - a) * (x / (1 - a)) + a * ((1 - x) / a) = 1 := by field_simp; ring
  rw [e] at hgm
  have p1 : 0 < (1 - a) ^ (1 - a) := by positivity
  have p2 : 0 < a ^ a := by positivity
  have p3 : 0 < x ^ (1 - a) := by positivity
  have p4 : 0 < (1 - x) ^ a := by positivity
  have key : x ^ (1 - a) * (1 - x) ^ a ≤ (1 - a) ^ (1 - a) * a ^ a := by
    rw [div_mul_div_comm, div_le_one (by positivity)] at hgm; exact hgm
  unfold rhoInf Finf
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- Strict version: `F_∞(x) > ρ_∞` for `x ≠ 1 - a`. -/
theorem Finf_gt {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hne : x ≠ 1 - a) : rhoInf a < Finf a x := by
  have hb : 0 < 1 - a := by linarith
  have h1 : 0 < 1 - x := by linarith
  set w : ℕ → ℝ := fun i => if i = 0 then 1 - a else a with hw
  set z : ℕ → ℝ := fun i => if i = 0 then x / (1 - a) else (1 - x) / a with hz
  have hz01 : z 0 ≠ z 1 := by
    show x / (1 - a) ≠ (1 - x) / a
    rw [Ne, div_eq_div_iff hb.ne' ha.ne']
    intro h; apply hne; nlinarith
  have hgm := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos (range 2) w z
    (fun i _ => by simp only [hw]; split_ifs <;> linarith)
    (by simp [hw, sum_range_succ])
    (fun i _ => by simp only [hz]; split_ifs <;> positivity)).2
    ⟨0, by simp, 1, by simp, hz01⟩
  have ep : ∏ i ∈ range 2, z i ^ w i = (x / (1 - a)) ^ (1 - a) * ((1 - x) / a) ^ a := by
    simp [prod_range_succ, hw, hz]
  have es : ∑ i ∈ range 2, w i * z i = (1 - a) * (x / (1 - a)) + a * ((1 - x) / a) := by
    simp [sum_range_succ, hw, hz]
  rw [ep, es] at hgm
  rw [Real.div_rpow hx0.le hb.le, Real.div_rpow h1.le ha.le] at hgm
  have e : (1 - a) * (x / (1 - a)) + a * ((1 - x) / a) = 1 := by field_simp; ring
  rw [e] at hgm
  have p1 : 0 < (1 - a) ^ (1 - a) := by positivity
  have p2 : 0 < a ^ a := by positivity
  have p3 : 0 < x ^ (1 - a) := by positivity
  have p4 : 0 < (1 - x) ^ a := by positivity
  have key : x ^ (1 - a) * (1 - x) ^ a < (1 - a) ^ (1 - a) * a ^ a := by
    rw [div_mul_div_comm, div_lt_one (by positivity)] at hgm; exact hgm
  unfold rhoInf Finf
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

/-- **Gap, lower bound** (valid for every `n`): at the unrestricted optimum `x = 1 - a`,
`F ≤ ρ_∞ (1 - a (1-a)^n)`; hence `min F ≤ ρ_∞ - ρ_∞ a (1-a)^n`. -/
theorem F_at_beta_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n) :
    F a n (1 - a) ≤ rhoInf a * (1 - a * (1 - a) ^ n) := by
  rw [F_eq_Finf a hn (by linarith) (by linarith), Finf_beta]
  have hbn : (1 - a) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have := rpow_one_add_le_one_add_mul_self (s := -(1 - a) ^ n) (p := a)
    (by linarith) ha.le ha1.le
  rw [← sub_eq_add_neg] at this
  have hr := rhoInf_pos ha ha1
  nlinarith

/-- Every restricted optimum is strictly below `ρ_∞`. -/
theorem stationary_value_lt {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) (hst : a * m n x = 1 - a) :
    F a n x ≤ rhoInf a - rhoInf a * a * (1 - a) ^ n ∧ F a n x < rhoInf a := by
  have h1 := F_min_of_stationary ha.le hn hx hst (by linarith : (0 : ℝ) < 1 - a)
  have h2 := F_at_beta_le ha ha1 hn
  have : 0 < rhoInf a * a * (1 - a) ^ n := by
    have := rhoInf_pos ha ha1; have : 0 < 1 - a := by linarith
    positivity
  constructor <;> nlinarith

/-- `(1 - t)^a ≥ 1 - a t/(1 - t)` for `0 ≤ t < 1`, `a ≥ 0`. -/
theorem one_sub_rpow_ge {a t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 - a * t / (1 - t) ≤ (1 - t) ^ a := by
  have h1 : 0 < 1 - t := by linarith
  rw [Real.rpow_def_of_pos h1]
  have hl := Real.one_sub_inv_le_log_of_pos h1
  have he := Real.add_one_le_exp (Real.log (1 - t) * a)
  have : 1 - (1 - t)⁻¹ = -(t / (1 - t)) := by field_simp; ring
  rw [this] at hl
  have : -(t / (1 - t)) * a ≤ Real.log (1 - t) * a := mul_le_mul_of_nonneg_right hl ha
  have : a * t / (1 - t) = t / (1 - t) * a := by ring
  linarith

/-- **Gap asymptotic.**  Along any sequence of optimal tilts (stationary poles),
`(ρ_∞ - min F_n) / (ρ_∞ a (1-a)^n) → 1`.  For `a = α`, `n = Z + 1`:
`ρ_∞ - ρ_Z(s_opt) ~ ρ_∞ α β^{Z+1}`; for `a = β`, `n = L + 1`:
`ρ_∞ - ρ_L^{odd}(s_opt) ~ ρ_∞ β α^{L+1}`. -/
theorem gap_asymptotic {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (xs : ℕ → ℝ)
    (hxs : ∀ᶠ n in atTop, 0 < xs n ∧ a * m n (xs n) = 1 - a) :
    Tendsto (fun n => (rhoInf a - F a n (xs n)) / (rhoInf a * a * (1 - a) ^ n)) atTop (𝓝 1) := by
  set b := 1 - a with hbdef
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  set c := 1 - a / 2 with hcdef
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hbc : b < c := by linarith
  set ρ := rhoInf a with hρ
  have hρ0 : 0 < ρ := rhoInf_pos ha ha1
  have hcn : Tendsto (fun n : ℕ => c ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1
  have h1c : Tendsto (fun n : ℕ => 1 - c ^ n) atTop (𝓝 1) := by
    simpa using hcn.const_sub 1
  -- `ε_n = n c^n/(1 - c^n) → 0` and `n ε_n → 0`
  have hk1 : Tendsto (fun n : ℕ => (n : ℝ) * c ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rw [abs_lt]; constructor <;> linarith)
  have hk2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * c ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rw [abs_lt]; constructor <;> linarith)
  have hε : Tendsto (fun n : ℕ => (n : ℝ) * c ^ n / (1 - c ^ n)) atTop (𝓝 0) := by
    have h := hk1.div h1c one_ne_zero; rw [zero_div] at h; exact h
  have hnε : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * c ^ n / (1 - c ^ n) / b) atTop (𝓝 0) := by
    have h := (hk2.div h1c one_ne_zero).div_const b; rw [zero_div, zero_div] at h; exact h
  have hU : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) ^ 2 * c ^ n / (1 - c ^ n) / b) / (1 - c ^ n))
      atTop (𝓝 1) := by
    have he : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) ^ 2 * c ^ n / (1 - c ^ n) / b)) atTop
        (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).comp hnε
      rw [Real.exp_zero] at this; exact this
    have h := he.div h1c one_ne_zero; rw [div_one] at h; exact h
  -- eventually `a m_n(c) > 1 - a`
  have hmc : ∀ᶠ n : ℕ in atTop, 1 - a < a * m n c := by
    have hg : Tendsto (fun n : ℕ => c / (1 - c) - (n : ℝ) * c ^ n / (1 - c ^ n)) atTop
        (𝓝 (c / (1 - c))) := by simpa using hε.const_sub (c / (1 - c))
    have hlim : (1 - a) / a < c / (1 - c) := by
      rw [div_lt_div_iff₀ ha (by linarith)]; rw [hcdef]; nlinarith
    filter_upwards [hg.eventually (lt_mem_nhds hlim), eventually_ge_atTop 1] with n hn hn1
    rw [m_formula hn1 hc0 hc1]
    rwa [div_lt_iff₀ ha, mul_comm] at hn
  -- eventually `F_n(c) > ρ_∞`
  have hFc : ∀ᶠ n : ℕ in atTop, ρ < F a n c := by
    have hpow : Tendsto (fun n : ℕ => (1 - c ^ n) ^ a) atTop (𝓝 1) := by
      simpa using h1c.rpow_const (Or.inl one_ne_zero)
    have hlim : Tendsto (fun n : ℕ => Finf a c * (1 - c ^ n) ^ a) atTop (𝓝 (Finf a c)) := by
      simpa using hpow.const_mul (Finf a c)
    have hgt : ρ < Finf a c := Finf_gt ha ha1 hc0 hc1 (by linarith)
    filter_upwards [hlim.eventually (lt_mem_nhds hgt), eventually_ge_atTop 1] with n hn hn1
    rwa [F_eq_Finf a hn1 hc0 hc1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [hxs, eventually_ge_atTop 1] with n ⟨hx0, hst⟩ hn1
    have := (stationary_value_lt ha ha1 hn1 hx0 hst).1
    have hD : 0 < ρ * a * b ^ n := by positivity
    rw [le_div_iff₀ hD]; linarith
  · filter_upwards [hxs, eventually_ge_atTop 1, hmc, hFc] with n ⟨hx0, hst⟩ hn1 hmcn hFcn
    set x := xs n with hxdef
    -- `x < c`
    have hxc : x < c := by
      by_contra hle
      push Not at hle
      have h1 := F_phase_right ha.le hn1 hc0 hmcn.le hle
      have h2 := (stationary_value_lt ha ha1 hn1 hx0 hst).2
      linarith
    have hx1 : x < 1 := hxc.trans hc1
    set t := x ^ n with htdef
    have ht0 : 0 ≤ t := by positivity
    have htc : t ≤ c ^ n := pow_le_pow_left₀ hx0.le hxc.le n
    have hcn1 : c ^ n < 1 := pow_lt_one₀ hc0.le hc1 (by omega)
    have ht1 : t < 1 := htc.trans_lt hcn1
    have h1t : 0 < 1 - t := by linarith
    have h1cn : 0 < 1 - c ^ n := by linarith
    -- the gap is at most `ρ a t/(1 - t)`
    have hgap : ρ - F a n x ≤ ρ * a * (t / (1 - t)) := by
      rw [F_eq_Finf a hn1 hx0 hx1]
      have hF := Finf_ge ha ha1 hx0 hx1
      have hr := one_sub_rpow_ge ha.le ht0 ht1
      have hp : 0 ≤ (1 - t) ^ a := by positivity
      have : ρ * (1 - t) ^ a ≤ Finf a x * (1 - t) ^ a := mul_le_mul_of_nonneg_right hF hp
      have : ρ * (1 - a * t / (1 - t)) ≤ ρ * (1 - t) ^ a := mul_le_mul_of_nonneg_left hr hρ0.le
      have e : ρ * (1 - a * t / (1 - t)) = ρ - ρ * a * (t / (1 - t)) := by ring
      linarith
    -- stationarity pins `x` near `b`
    have hm := m_formula hn1 hx0 hx1
    rw [hm] at hst
    have h1x : 0 < 1 - x := by linarith
    have hst' : a * (x / (1 - x) - n * t / (1 - t)) = 1 - a := by rw [htdef]; exact hst
    have hx' : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ _ h1x.ne'
    have hxb : x - b = a * (1 - x) * (n * t / (1 - t)) := by
      rw [hbdef]; linear_combination (1 - x) * hst' - a * hx'
    set ε := (n : ℝ) * c ^ n / (1 - c ^ n) with hεdef
    have hq : (n : ℝ) * t / (1 - t) ≤ ε := by
      rw [hεdef]
      have : (0 : ℝ) ≤ n := by positivity
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left htc this) h1cn (by linarith)
    have hq0 : 0 ≤ (n : ℝ) * t / (1 - t) := by positivity
    have hxε : x ≤ b + ε := by
      have : a * (1 - x) ≤ 1 := by nlinarith
      have : a * (1 - x) * (n * t / (1 - t)) ≤ n * t / (1 - t) := by
        have h0 : 0 ≤ a * (1 - x) := by positivity
        nlinarith
      linarith
    have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
    have htb : t ≤ b ^ n * Real.exp (n ^ 2 * c ^ n / (1 - c ^ n) / b) := by
      have e1 : t ≤ (b + ε) ^ n := pow_le_pow_left₀ hx0.le hxε n
      have e2 : b + ε = b * (ε / b + 1) := by field_simp; ring
      have e3 : (ε / b + 1) ^ n ≤ Real.exp (ε / b) ^ n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
      have e4 : Real.exp (ε / b) ^ n = Real.exp (n ^ 2 * c ^ n / (1 - c ^ n) / b) := by
        rw [← Real.exp_nat_mul, hεdef]; congr 1; ring
      calc t ≤ (b + ε) ^ n := e1
        _ = b ^ n * (ε / b + 1) ^ n := by rw [e2, mul_pow]
        _ ≤ b ^ n * Real.exp (ε / b) ^ n := by gcongr
        _ = _ := by rw [e4]
    have hD : 0 < ρ * a * b ^ n := by positivity
    rw [div_le_iff₀ hD]
    have hbn : 0 < b ^ n := by positivity
    calc ρ - F a n x ≤ ρ * a * (t / (1 - t)) := hgap
      _ ≤ ρ * a * (b ^ n * Real.exp (n ^ 2 * c ^ n / (1 - c ^ n) / b) / (1 - c ^ n)) := by
          gcongr
      _ = _ := by ring

/-! ### The two Collatz families as `F` -/

/-- `α = log 2 / log 3 = 1/log₂ 3`. -/
noncomputable def alpha : ℝ := Real.log 2 / Real.log 3

theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem three_rpow_alpha : (3 : ℝ) ^ alpha = 2 := by
  rw [Real.rpow_def_of_pos (by norm_num), alpha, mul_div_cancel₀ _ log3_pos.ne',
    Real.exp_log (by norm_num)]

theorem two_rpow_eq (s : ℝ) : (2 : ℝ) ^ s = ((3 : ℝ) ^ s) ^ alpha := by
  rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), three_rpow_alpha]

/-- `α ∈ (306/485, 53/84)` (`3^306 < 2^485`, `2^84 < 3^53`). -/
theorem alpha_gt : (306 : ℝ) / 485 < alpha := by
  unfold alpha
  rw [lt_div_iff₀ log3_pos]
  have h : Real.log ((3 : ℝ) ^ 306) < Real.log ((2 : ℝ) ^ 485) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem alpha_lt : alpha < (53 : ℝ) / 84 := by
  unfold alpha
  rw [div_lt_iff₀ log3_pos]
  have h : Real.log ((2 : ℝ) ^ 84) < Real.log ((3 : ℝ) ^ 53) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- **no-`0^{Z+1}` family**: if `x` is the pole at tilt `s` (`3^s x S_{Z+1}(x) = 1`) then the
harmonic ratio `2^{-(s+1)}/x` equals `F α (Z+1) x`. -/
theorem rho0_eq_F {n : ℕ} (hn : 1 ≤ n) {s x : ℝ} (hx : 0 < x)
    (hpole : (3 : ℝ) ^ s * x * S n x = 1) : (2 : ℝ) ^ (-(s + 1)) / x = F alpha n x := by
  have hS := S_pos hn hx.le
  have h3 : (3 : ℝ) ^ s = (x * S n x)⁻¹ := by
    have : x * S n x ≠ 0 := by positivity
    field_simp; linear_combination hpole
  have h2 : (2 : ℝ) ^ (-(s + 1)) = (x * S n x) ^ alpha / 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_add_one (by norm_num), two_rpow_eq, h3,
      Real.inv_rpow (by positivity)]
    have : 0 < (x * S n x) ^ alpha := by positivity
    field_simp
  rw [h2]
  unfold F
  rw [Real.mul_rpow hx.le hS.le, Real.rpow_sub hx, Real.rpow_one]
  have : 0 < x ^ alpha := by positivity
  field_simp

/-- Every `x > 0` is the pole of exactly one tilt. -/
theorem exists_tilt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    ∃ s : ℝ, (3 : ℝ) ^ s * x * S n x = 1 := by
  have hS := S_pos hn hx.le
  refine ⟨Real.logb 3 (x * S n x)⁻¹, ?_⟩
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), mul_assoc,
    inv_mul_cancel₀ (by positivity)]

/-- **no-`1^{L+1}` family**: if `x` is the pole at tilt `s` (`x S_{L+1}(3^s x) = 1`), then with
`y = 3^s x` the ratio `2^{-(s+1)}/x` equals `F β (L+1) y = S(y)/(2 (y S(y))^α)`. -/
theorem rho1_eq_F {n : ℕ} (hn : 1 ≤ n) {s x : ℝ} (hx : 0 < x)
    (hpole : x * S n ((3 : ℝ) ^ s * x) = 1) :
    (2 : ℝ) ^ (-(s + 1)) / x = F (1 - alpha) n ((3 : ℝ) ^ s * x) := by
  set y := (3 : ℝ) ^ s * x with hy
  have hq : 0 < (3 : ℝ) ^ s := by positivity
  have hy0 : 0 < y := by positivity
  have hS := S_pos hn hy0.le
  have hx' : x = (S n y)⁻¹ := by field_simp; linear_combination hpole
  have hq' : (3 : ℝ) ^ s = y * S n y :=
    calc (3 : ℝ) ^ s = 3 ^ s * (x * S n y) := by rw [hpole, mul_one]
      _ = y * S n y := by rw [hy]; ring
  rw [Real.rpow_neg (by norm_num), Real.rpow_add_one (by norm_num), two_rpow_eq, hq', hx']
  unfold F
  rw [sub_sub_cancel, Real.mul_rpow hy0.le hS.le]
  have e : S n y ^ (1 - alpha) = S n y / S n y ^ alpha := by
    rw [Real.rpow_sub hS, Real.rpow_one]
  rw [e]
  have : 0 < S n y ^ alpha := by positivity
  have : 0 < y ^ alpha := by positivity
  field_simp

/-! ### Numerical brackets for the optimal tilts -/

theorem rpow_div_le {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) {p q : ℕ} (hq : q ≠ 0)
    (h : t ^ p ≤ c ^ q) : t ^ ((p : ℝ) / q) ≤ c := by
  have e : (t ^ ((p : ℝ) / q)) ^ q = t ^ p := by
    rw [← Real.rpow_mul_natCast ht, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hq), Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ (by positivity) hc hq, e]; exact h

theorem le_rpow_div {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) {p q : ℕ} (hq : q ≠ 0)
    (h : c ^ q ≤ t ^ p) : c ≤ t ^ ((p : ℝ) / q) := by
  have e : (t ^ ((p : ℝ) / q)) ^ q = t ^ p := by
    rw [← Real.rpow_mul_natCast ht, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hq), Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ hc (by positivity) hq, e]; exact h

/-- `F a n x = (x S(x))^a / (2x)`. -/
theorem F_formA (a : ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    F a n x = (x * S n x) ^ a / (2 * x) := by
  have hS := S_pos hn hx.le
  unfold F
  rw [Real.mul_rpow hx.le hS.le, Real.rpow_sub hx, Real.rpow_one]
  have : 0 < x ^ a := by positivity
  field_simp

/-- `F (1-α) n y = S(y)/(2 (y S(y))^α)`. -/
theorem F_formB {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    F (1 - alpha) n y = S n y / (2 * (y * S n y) ^ alpha) := by
  have hS := S_pos hn hy.le
  unfold F
  rw [sub_sub_cancel, Real.mul_rpow hy.le hS.le, Real.rpow_sub hS, Real.rpow_one]
  have : 0 < S n y ^ alpha := by positivity
  have : 0 < y ^ alpha := by positivity
  field_simp

theorem boundA_up {n : ℕ} (hn : 1 ≤ n) {x c : ℝ} (hx : 0 < x) (h1 : x * S n x ≤ 1)
    (hc : 0 ≤ c) (h : (x * S n x) ^ 306 ≤ c ^ 485) : F alpha n x ≤ c / (2 * x) := by
  have hS := S_pos hn hx.le
  rw [F_formA alpha hn hx]
  gcongr
  calc (x * S n x) ^ alpha ≤ (x * S n x) ^ ((306 : ℝ) / 485) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 alpha_gt.le
    _ ≤ c := by
        have := rpow_div_le (p := 306) (q := 485) (by positivity) hc (by norm_num) h
        simpa using this

theorem boundA_lo {n : ℕ} (hn : 1 ≤ n) {x d : ℝ} (hx : 0 < x) (h1 : x * S n x ≤ 1)
    (hd : 0 ≤ d) (h : d ^ 84 ≤ (x * S n x) ^ 53) : d / (2 * x) ≤ F alpha n x := by
  have hS := S_pos hn hx.le
  rw [F_formA alpha hn hx]
  gcongr
  calc d ≤ (x * S n x) ^ ((53 : ℝ) / 84) := by
        have := le_rpow_div (p := 53) (q := 84) (by positivity) hd (by norm_num) h
        simpa using this
    _ ≤ (x * S n x) ^ alpha :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 alpha_lt.le

theorem boundB_up {n : ℕ} (hn : 1 ≤ n) {y d : ℝ} (hy : 0 < y) (h1 : 1 ≤ y * S n y)
    (hd : 0 < d) (h : d ^ 485 ≤ (y * S n y) ^ 306) : F (1 - alpha) n y ≤ S n y / (2 * d) := by
  have hS := S_pos hn hy.le
  rw [F_formB hn hy]
  gcongr
  calc d ≤ (y * S n y) ^ ((306 : ℝ) / 485) := by
        have := le_rpow_div (p := 306) (q := 485) (by positivity) hd.le (by norm_num) h
        simpa using this
    _ ≤ (y * S n y) ^ alpha := Real.rpow_le_rpow_of_exponent_le h1 alpha_gt.le

theorem boundB_lo {n : ℕ} (hn : 1 ≤ n) {y c : ℝ} (hy : 0 < y) (h1 : 1 ≤ y * S n y)
    (hc : 0 ≤ c) (h : (y * S n y) ^ 53 ≤ c ^ 84) : S n y / (2 * c) ≤ F (1 - alpha) n y := by
  have hS := S_pos hn hy.le
  rw [F_formB hn hy]
  have hp : 0 < (y * S n y) ^ alpha := by positivity
  gcongr
  calc (y * S n y) ^ alpha ≤ (y * S n y) ^ ((53 : ℝ) / 84) :=
        Real.rpow_le_rpow_of_exponent_le h1 alpha_lt.le
    _ ≤ c := by
        have := rpow_div_le (p := 53) (q := 84) (by positivity) hc (by norm_num) h
        simpa using this

/-- Two-sided bracket of the optimal value from a bracket `[x₁, x₂]` of the optimal pole. -/
theorem opt_bracket {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) {x₁ x₂ xs E : ℝ} (hx₁ : 0 < x₁)
    (h1 : x₁ ≤ xs) (h2 : xs ≤ x₂) (hst : a * m n xs = 1 - a)
    (he0 : 0 ≤ a * m n x₂ - (1 - a)) (heE : a * m n x₂ - (1 - a) ≤ E) (hE1 : E ≤ 1) :
    F a n xs ≤ F a n x₁ ∧ F a n x₂ / (1 + E * (x₂ / x₁ - 1)) ≤ F a n xs := by
  have hxs : 0 < xs := hx₁.trans_le h1
  have hx₂ : 0 < x₂ := hxs.trans_le h2
  refine ⟨F_min_of_stationary ha.le hn hxs hst hx₁, ?_⟩
  set e := a * m n x₂ - (1 - a)
  have ht := F_tangent ha.le hn hx₂ hxs
  have hr1 : (x₁ / x₂) ^ e ≤ (xs / x₂) ^ e :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h1 hx₂.le) he0
  have hq : 1 ≤ x₂ / x₁ := (one_le_div hx₁).2 (h1.trans h2)
  have hb := rpow_one_add_le_one_add_mul_self (s := x₂ / x₁ - 1) (p := e) (by linarith) he0
    (heE.trans hE1)
  rw [add_sub_cancel] at hb
  have hinv : (x₁ / x₂) ^ e = ((x₂ / x₁) ^ e)⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hpos : 0 < (x₂ / x₁) ^ e := by positivity
  have hb' : (x₂ / x₁) ^ e ≤ 1 + E * (x₂ / x₁ - 1) := by nlinarith
  have hF2 := F_pos a hn hx₂
  calc F a n x₂ / (1 + E * (x₂ / x₁ - 1)) ≤ F a n x₂ / (x₂ / x₁) ^ e := by gcongr
    _ = F a n x₂ * (x₁ / x₂) ^ e := by rw [hinv, div_eq_mul_inv]
    _ ≤ F a n x₂ * (xs / x₂) ^ e := by gcongr
    _ ≤ F a n xs := ht

theorem m_three (x : ℝ) : m 3 x = (x + 2 * x ^ 2) / (1 + x + x ^ 2) := by
  simp [m, T, S, sum_range_succ]

theorem m_four (x : ℝ) : m 4 x = (x + 2 * x ^ 2 + 3 * x ^ 3) / (1 + x + x ^ 2 + x ^ 3) := by
  simp [m, T, S, sum_range_succ]

theorem S_three (x : ℝ) : S 3 x = 1 + x + x ^ 2 := by simp [S, sum_range_succ]
theorem S_four (x : ℝ) : S 4 x = 1 + x + x ^ 2 + x ^ 3 := by simp [S, sum_range_succ]

/-- IVT on a bracket: if `m(x₁) ≤ r ≤ m(x₂)` there is a pole in `[x₁, x₂]` with mean `r`. -/
theorem exists_m_eq {n : ℕ} (hn : 1 ≤ n) {x₁ x₂ r : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ ≤ x₂)
    (h1 : m n x₁ ≤ r) (h2 : r ≤ m n x₂) : ∃ x ∈ Set.Icc x₁ x₂, m n x = r :=
  intermediate_value_Icc h12 ((m_continuousOn hn).mono fun y hy => le_trans hx₁.le hy.1)
    ⟨h1, h2⟩

theorem stat_iff_alpha {n : ℕ} {x : ℝ} : alpha * m n x = 1 - alpha ↔ m n x = (1 - alpha) / alpha := by
  have := (lt_trans (by norm_num) alpha_gt : (0 : ℝ) < alpha)
  rw [eq_div_iff this.ne', mul_comm]

theorem stat_iff_beta {n : ℕ} {x : ℝ} :
    (1 - alpha) * m n x = 1 - (1 - alpha) ↔ m n x = alpha / (1 - alpha) := by
  have : 0 < 1 - alpha := by linarith [alpha_lt]
  rw [sub_sub_cancel, eq_div_iff this.ne', mul_comm]

theorem r0_bounds : (31 : ℝ) / 53 < (1 - alpha) / alpha ∧ (1 - alpha) / alpha < 179 / 306 := by
  have h1 := alpha_gt; have h2 := alpha_lt
  have hp : 0 < alpha := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem r1_bounds : (306 : ℝ) / 179 < alpha / (1 - alpha) ∧ alpha / (1 - alpha) < 53 / 31 := by
  have h1 := alpha_gt; have h2 := alpha_lt
  have hp : 0 < 1 - alpha := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- **no-`000` (`Z = 2`), optimal tilt**: the optimum pole `x_opt` (root of
`1 + 2x + 3x² = log₂3 (1 + x + x²)`) lies in `[0.51276, 0.51282]` and the optimal ratio
`ρ_2(s_opt) = min F` lies in `(0.91910, 0.91911)`. -/
theorem no000_opt : ∃ x, 0.51276 ≤ x ∧ x ≤ 0.51282 ∧ alpha * m 3 x = 1 - alpha ∧
    (∀ y, 0 < y → F alpha 3 x ≤ F alpha 3 y) ∧
    0.91910 < F alpha 3 x ∧ F alpha 3 x < 0.91911 := by
  have hr := r0_bounds
  obtain ⟨x, hx, hmx⟩ := exists_m_eq (n := 3) (by norm_num) (x₁ := 12819 / 25000)
    (x₂ := 25641 / 50000) (r := (1 - alpha) / alpha) (by norm_num) (by norm_num)
    (by rw [m_three]; norm_num; linarith [hr.1]) (by rw [m_three]; norm_num; linarith [hr.2])
  have hst : alpha * m 3 x = 1 - alpha := stat_iff_alpha.2 hmx
  have ha0 : 0 < alpha := lt_trans (by norm_num) alpha_gt
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hm2 : m 3 (25641 / 50000) = (25641 / 50000 + 2 * (25641 / 50000) ^ 2) /
      (1 + 25641 / 50000 + (25641 / 50000) ^ 2) := m_three _
  have hE := opt_bracket ha0 (by norm_num) (by norm_num) hx.1 hx.2 hst
    (E := 53 / 84 * (m 3 (25641 / 50000) + 1) - 1)
    (by rw [hm2]; nlinarith [alpha_gt])
    (by rw [hm2]; nlinarith [alpha_lt])
    (by rw [hm2]; norm_num)
  have hup := boundA_up (n := 3) (by norm_num) (x := 12819 / 25000) (c := 942558519 / 1000000000)
    (by norm_num) (by rw [S_three]; norm_num) (by norm_num) (by rw [S_three]; norm_num)
  have hlo := boundA_lo (n := 3) (by norm_num) (x := 25641 / 50000) (d := 942666643 / 1000000000)
    (by norm_num) (by rw [S_three]; norm_num) (by norm_num) (by rw [S_three]; norm_num)
  refine ⟨x, le_trans (by norm_num) hx.1, le_trans hx.2 (by norm_num), hst, fun y hy => F_min_of_stationary ha0.le (by norm_num) hx0 hst hy,
    ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hE.2
    have hpos : 0 < 1 + (53 / 84 * (m 3 (25641 / 50000) + 1) - 1) *
        ((25641 / 50000) / (12819 / 25000) - 1) := by rw [hm2]; norm_num
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hlo hpos.le)
    rw [hm2]; norm_num
  · exact lt_of_le_of_lt hE.1 (lt_of_le_of_lt hup (by norm_num))

/-- **no-`111` (`L = 2`, never `7 mod 8`), optimal tilt**: the optimal `y = q x_*` (root of `E_2(y) = α/β`) lies in `[3.937, 3.94]` and `ρ_2^{odd}(s_opt) ∈ (0.6412, 0.6414)`. -/
theorem no111_opt : ∃ y, 3.937 ≤ y ∧ y ≤ 3.94 ∧ (1 - alpha) * m 3 y = 1 - (1 - alpha) ∧
    (∀ z, 0 < z → F (1 - alpha) 3 y ≤ F (1 - alpha) 3 z) ∧
    0.6412 < F (1 - alpha) 3 y ∧ F (1 - alpha) 3 y < 0.6414 := by
  have hr := r1_bounds
  obtain ⟨y, hy, hmy⟩ := exists_m_eq (n := 3) (by norm_num) (x₁ := 3937 / 1000)
    (x₂ := 197 / 50) (r := alpha / (1 - alpha)) (by norm_num) (by norm_num)
    (by rw [m_three]; norm_num; linarith [hr.1]) (by rw [m_three]; norm_num; linarith [hr.2])
  have hst : (1 - alpha) * m 3 y = 1 - (1 - alpha) := stat_iff_beta.2 hmy
  have ha0 : 0 < 1 - alpha := by linarith [alpha_lt]
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have hm2 := m_three (197 / 50)
  have hE := opt_bracket ha0 (by norm_num) (by norm_num) hy.1 hy.2 hst
    (E := m 3 (197 / 50) - 306 / 485 * (m 3 (197 / 50) + 1))
    (by rw [hm2]; nlinarith [alpha_lt])
    (by rw [hm2]; nlinarith [alpha_gt])
    (by rw [hm2]; norm_num)
  have hup := boundB_up (n := 3) (by norm_num) (y := 3937 / 1000) (d := 3186505401 / 200000000)
    (by norm_num) (by rw [S_three]; norm_num) (by norm_num) (by rw [S_three]; norm_num)
  have hlo := boundB_lo (n := 3) (by norm_num) (y := 197 / 50) (c := 15955006937 / 1000000000)
    (by norm_num) (by rw [S_three]; norm_num) (by norm_num) (by rw [S_three]; norm_num)
  refine ⟨y, le_trans (by norm_num) hy.1, le_trans hy.2 (by norm_num), hst,
    fun z hz => F_min_of_stationary ha0.le (by norm_num) hy0 hst hz, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hE.2
    have hpos : 0 < 1 + (m 3 (197 / 50) - 306 / 485 * (m 3 (197 / 50) + 1)) *
        ((197 / 50) / (3937 / 1000) - 1) := by rw [hm2]; norm_num
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hlo hpos.le)
    rw [hm2, S_three]; norm_num
  · refine lt_of_le_of_lt hE.1 (lt_of_le_of_lt hup ?_)
    rw [S_three]; norm_num

/-- **no-`1111` (`L = 3`, never `15 mod 16`), optimal tilt**: the optimal `y` lies in `[1.184, 1.1843]` and `ρ_3^{odd}(s_opt) ∈ (0.8285, 0.8287)`. -/
theorem no1111_opt : ∃ y, 1.184 ≤ y ∧ y ≤ 1.1843 ∧ (1 - alpha) * m 4 y = 1 - (1 - alpha) ∧
    (∀ z, 0 < z → F (1 - alpha) 4 y ≤ F (1 - alpha) 4 z) ∧
    0.8285 < F (1 - alpha) 4 y ∧ F (1 - alpha) 4 y < 0.8287 := by
  have hr := r1_bounds
  obtain ⟨y, hy, hmy⟩ := exists_m_eq (n := 4) (by norm_num) (x₁ := 148 / 125)
    (x₂ := 11843 / 10000) (r := alpha / (1 - alpha)) (by norm_num) (by norm_num)
    (by rw [m_four]; norm_num; linarith [hr.1]) (by rw [m_four]; norm_num; linarith [hr.2])
  have hst : (1 - alpha) * m 4 y = 1 - (1 - alpha) := stat_iff_beta.2 hmy
  have ha0 : 0 < 1 - alpha := by linarith [alpha_lt]
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have hm2 := m_four (11843 / 10000)
  have hE := opt_bracket ha0 (by norm_num) (by norm_num) hy.1 hy.2 hst
    (E := m 4 (11843 / 10000) - 306 / 485 * (m 4 (11843 / 10000) + 1))
    (by rw [hm2]; nlinarith [alpha_lt])
    (by rw [hm2]; nlinarith [alpha_gt])
    (by rw [hm2]; norm_num)
  have hup := boundB_up (n := 4) (by norm_num) (y := 148 / 125) (d := 3165346329 / 1000000000)
    (by norm_num) (by rw [S_four]; norm_num) (by norm_num) (by rw [S_four]; norm_num)
  have hlo := boundB_lo (n := 4) (by norm_num) (y := 11843 / 10000) (c := 3166859583 / 1000000000)
    (by norm_num) (by rw [S_four]; norm_num) (by norm_num) (by rw [S_four]; norm_num)
  refine ⟨y, le_trans (by norm_num) hy.1, le_trans hy.2 (by norm_num), hst,
    fun z hz => F_min_of_stationary ha0.le (by norm_num) hy0 hst hz, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hE.2
    have hpos : 0 < 1 + (m 4 (11843 / 10000) - 306 / 485 * (m 4 (11843 / 10000) + 1)) *
        ((11843 / 10000) / (148 / 125) - 1) := by rw [hm2]; norm_num
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hlo hpos.le)
    rw [hm2, S_four]; norm_num
  · refine lt_of_le_of_lt hE.1 (lt_of_le_of_lt hup ?_)
    rw [S_four]; norm_num

/-- **Tilting strictly helps for no-`000`**: the optimal pole lies strictly left of the
untilted pole `x₂` (`x₂ + x₂² + x₂³ = 1`, i.e. `s_opt > 0`) and `ρ_2(s_opt) < ρ_2(0) = 1/(2x₂)`. -/
theorem no000_tilt_helps {x₂ xs : ℝ} (hx₂ : 0 < x₂) (hpole : x₂ * S 3 x₂ = 1) (hxs : 0 < xs)
    (hst : alpha * m 3 xs = 1 - alpha) :
    xs < x₂ ∧ F alpha 3 xs < F alpha 3 x₂ ∧ F alpha 3 x₂ = 1 / (2 * x₂) ∧
      0.9196 < F alpha 3 x₂ ∧ F alpha 3 x₂ < 0.9198 := by
  have ha0 : 0 < alpha := lt_trans (by norm_num) alpha_gt
  rw [S_three] at hpole
  have hlo : 0.5436 < x₂ := by
    by_contra h; push Not at h; nlinarith
  have hhi : x₂ < 0.5437 := by
    by_contra h; push Not at h; nlinarith
  have hm : 1 - alpha < alpha * m 3 x₂ := by
    rw [m_three]
    have hr := r0_bounds
    have : (179 : ℝ) / 306 < (x₂ + 2 * x₂ ^ 2) / (1 + x₂ + x₂ ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have := (div_lt_iff₀ ha0).1 (hr.2.trans this)
    linarith
  have hF : F alpha 3 x₂ = 1 / (2 * x₂) := by
    rw [F_formA alpha (by norm_num) hx₂, S_three, hpole, Real.one_rpow]
  obtain ⟨h1, h2⟩ := stationary_lt_of_gt ha0 (by norm_num) hx₂ hxs hst hm
  refine ⟨h1, h2, hF, ?_, ?_⟩ <;> rw [hF]
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- For `a = α` every `Z ≥ 1` (`n ≥ 2`) has an optimal tilt. -/
theorem no0Z_has_opt {n : ℕ} (hn : 2 ≤ n) : ∃ x, 0 < x ∧ alpha * m n x = 1 - alpha := by
  have := alpha_gt; have := alpha_lt
  refine exists_stationary (by linarith) (by linarith) (by omega) ?_
  have : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  nlinarith

/-- For `a = β` exactly the `L ≥ 2` (`n ≥ 3`) restrictions have an optimal tilt ... -/
theorem no1L_has_opt {n : ℕ} (hn : 3 ≤ n) :
    ∃ y, 0 < y ∧ (1 - alpha) * m n y = 1 - (1 - alpha) := by
  have := alpha_gt; have := alpha_lt
  refine exists_stationary (by linarith) (by linarith) (by omega) ?_
  have : (2 : ℝ) ≤ n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  nlinarith

/-- ... while `L = 1` (no `11`) has none: its ratio decays to `0` along the tilts. -/
theorem no11_decays : Tendsto (F (1 - alpha) 2) atTop (𝓝 0) := by
  have := alpha_gt; have := alpha_lt
  refine F_tendsto_zero_of_lt (by linarith) (by norm_num) ?_
  norm_num; linarith

/-- Both families share `ρ_∞ = 1/(2 α^α β^β)`. -/
theorem rhoInf_alpha_beta : rhoInf (1 - alpha) = rhoInf alpha := rhoInf_symm alpha

/-- **`no0Z_gap_asymptotic`**: `ρ_∞ - ρ_Z(s_opt) ~ ρ_∞ α β^{Z+1}` (here `n = Z + 1`). -/
theorem no0Z_gap_asymptotic (xs : ℕ → ℝ)
    (hxs : ∀ᶠ n in atTop, 0 < xs n ∧ alpha * m n (xs n) = 1 - alpha) :
    Tendsto (fun n => (rhoInf alpha - F alpha n (xs n)) /
      (rhoInf alpha * alpha * (1 - alpha) ^ n)) atTop (𝓝 1) :=
  gap_asymptotic (lt_trans (by norm_num) alpha_gt) (by linarith [alpha_lt]) xs hxs

/-- **`no1L_gap_asymptotic`**: `ρ_∞ - ρ_L^{odd}(s_opt) ~ ρ_∞ β α^{L+1}` (`n = L + 1`). -/
theorem no1L_gap_asymptotic (ys : ℕ → ℝ)
    (hys : ∀ᶠ n in atTop, 0 < ys n ∧ (1 - alpha) * m n (ys n) = 1 - (1 - alpha)) :
    Tendsto (fun n => (rhoInf alpha - F (1 - alpha) n (ys n)) /
      (rhoInf alpha * (1 - alpha) * alpha ^ n)) atTop (𝓝 1) := by
  have h := gap_asymptotic (a := 1 - alpha) (by linarith [alpha_lt]) (by linarith [alpha_gt]) ys hys
  rw [rhoInf_alpha_beta, sub_sub_cancel] at h
  exact h

end CollatzConjecture.TiltedCassiaOptimum
