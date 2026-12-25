import Mathlib

/- Eps-weighted two-theta factor arithmetic, eps = 1/2000
(delegate lean-e4e3bab9656a, thinking-k 164a). Arithmetic
only: F_A, F_D < 1 at (theta,rho) = (4/3,5) and
(11/6,35/4) for x_eps = 3^(-(1-eps)) (3/2)^theta, via
rational enclosures. Cylinder/delta/Below/cap and the
peak-tail density bound are NOT claimed. Draft lean-e
2026-12-18. -/


noncomputable def xEps (θ : ℝ) : ℝ :=
  (3 : ℝ) ^ (-(1 - 1 / 2000 : ℝ)) * (3 / 2 : ℝ) ^ θ

noncomputable def sEps (θ : ℝ) (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(d : ℝ) * θ) * (xEps θ / (1 - xEps θ))

noncomputable def fAEps (θ ρ : ℝ) : ℝ :=
  (ρ + 1) / ρ * (sEps θ 1 + sEps θ 2 + sEps θ 3)
    + (16 : ℝ) ^ (-θ) / ρ

noncomputable def fDEps (θ ρ : ℝ) : ℝ :=
  (ρ + 1) * sEps θ 4 + ρ * (4 : ℝ) ^ (-θ)

theorem xEps_pos (θ : ℝ) : 0 < xEps θ := by
  unfold xEps
  positivity

/-- Generic factor bound from rational enclosures
`xEps θ ≤ xu < 1` and `2^(-θ) ≤ zu`. -/
theorem factor_lt_one_of_bounds {θ ρ xu zu : ℝ}
    (hρ : 0 < ρ) (hx : xEps θ ≤ xu) (hxu : xu < 1)
    (hz : (2 : ℝ) ^ (-θ) ≤ zu)
    (hFA : (ρ + 1) / ρ * ((zu + zu ^ 2 + zu ^ 3)
        * (xu / (1 - xu))) + zu ^ 4 / ρ < 1)
    (hFD : (ρ + 1) * (zu ^ 4 * (xu / (1 - xu)))
        + ρ * zu ^ 2 < 1) :
    fAEps θ ρ < 1 ∧ fDEps θ ρ < 1 := by
  set X := xEps θ with hXdef
  set Z := (2 : ℝ) ^ (-θ) with hZdef
  have hX : 0 < X := xEps_pos θ
  have hZ : 0 < Z := by
    rw [hZdef]; positivity
  have hzu : 0 ≤ zu := le_trans hZ.le hz
  have h1X : (0 : ℝ) < 1 - X := by linarith
  have h1xu : (0 : ℝ) < 1 - xu := by linarith
  have hdiv : X / (1 - X) ≤ xu / (1 - xu) := by
    rw [div_le_iff₀ h1X, div_mul_eq_mul_div, le_div_iff₀ h1xu]
    nlinarith [hx]
  have hdivnn : 0 ≤ X / (1 - X) :=
    div_nonneg hX.le h1X.le
  have hzpow : ∀ d : ℕ,
      (2 : ℝ) ^ (-(d : ℝ) * θ) = Z ^ d := by
    intro d
    rw [hZdef, ← Real.rpow_natCast, ← Real.rpow_mul
      (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have h16 : (16 : ℝ) ^ (-θ) = Z ^ 4 := by
    have e : (16 : ℝ) = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_num
    rw [e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      hZdef, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have h4 : (4 : ℝ) ^ (-θ) = Z ^ 2 := by
    have e : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_num
    rw [e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      hZdef, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hs : ∀ d : ℕ,
      sEps θ d = Z ^ d * (X / (1 - X)) := by
    intro d
    unfold sEps
    rw [hzpow d]
  have hZ2 : Z ^ 2 ≤ zu ^ 2 :=
    pow_le_pow_left₀ hZ.le hz 2
  have hZ3 : Z ^ 3 ≤ zu ^ 3 :=
    pow_le_pow_left₀ hZ.le hz 3
  have hZ4 : Z ^ 4 ≤ zu ^ 4 :=
    pow_le_pow_left₀ hZ.le hz 4
  constructor
  · have hle : fAEps θ ρ ≤ (ρ + 1) / ρ
        * ((zu + zu ^ 2 + zu ^ 3) * (xu / (1 - xu)))
        + zu ^ 4 / ρ := by
      unfold fAEps
      rw [hs 1, hs 2, hs 3, h16]
      have hsum : Z ^ 1 * (X / (1 - X))
            + Z ^ 2 * (X / (1 - X))
            + Z ^ 3 * (X / (1 - X))
          = (Z + Z ^ 2 + Z ^ 3) * (X / (1 - X)) := by
        ring
      rw [hsum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ _
        · apply mul_le_mul _ hdiv hdivnn _
          · linarith [hz, hZ2, hZ3]
          · positivity
        · exact div_nonneg (by linarith) hρ.le
      · have hmul := mul_le_mul_of_nonneg_right hZ4
          (inv_nonneg.mpr hρ.le)
        simpa [div_eq_mul_inv] using hmul
    exact lt_of_le_of_lt hle hFA
  · have hle : fDEps θ ρ ≤ (ρ + 1)
        * (zu ^ 4 * (xu / (1 - xu))) + ρ * zu ^ 2 := by
      unfold fDEps
      rw [hs 4, h4]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul hZ4 hdiv hdivnn
          (pow_nonneg hzu 4)
      · exact mul_le_mul_of_nonneg_left hZ2 hρ.le
    exact lt_of_le_of_lt hle hFD

theorem lt_of_pow_lt_eps {a b : ℝ} {n : ℕ} (hb : 0 ≤ b)
    (h : a ^ n < b ^ n) : a < b := by
  by_contra hc
  push Not at hc
  exact not_lt.mpr (pow_le_pow_left₀ hb hc n) h

/- `3 ^ (1/2000) ≤ 5003/5000`, via the grouped chain
`(5003/5000)^10 ≥ 503/500`, `(503/500)^10 ≥ 1061/1000`,
`(1061/1000)^10 ≥ 9/5`, `(9/5)^2 > 3`. -/
set_option maxRecDepth 100000 in
theorem three_rpow_eps_le :
    (3 : ℝ) ^ (1 / 2000 : ℝ) ≤ 5003 / 5000 := by
  apply le_of_lt
  apply lt_of_pow_lt_eps (n := 2000) (by norm_num)
  have hpow : ((3 : ℝ) ^ (1 / 2000 : ℝ)) ^ 2000 = 3 := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (1 / 2000 : ℝ) * ((2000 : ℕ) : ℝ)
        = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      pow_one]
  rw [hpow]
  have h1 : (503 / 500 : ℝ) ≤ (5003 / 5000 : ℝ) ^ 10 := by
    norm_num
  have h2 : (1061 / 1000 : ℝ) ≤ (503 / 500 : ℝ) ^ 10 := by
    norm_num
  have h3 : (9 / 5 : ℝ) ≤ (1061 / 1000 : ℝ) ^ 10 := by
    norm_num
  have step1 : (503 / 500 : ℝ) ^ 200
      ≤ ((5003 / 5000 : ℝ) ^ 10) ^ 200 :=
    pow_le_pow_left₀ (by norm_num) h1 200
  have step2 : (1061 / 1000 : ℝ) ^ 20
      ≤ ((503 / 500 : ℝ) ^ 10) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) h2 20
  have step3 : (9 / 5 : ℝ) ^ 2
      ≤ ((1061 / 1000 : ℝ) ^ 10) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h3 2
  have e1 : ((5003 / 5000 : ℝ) ^ 10) ^ 200
      = (5003 / 5000 : ℝ) ^ 2000 := by rw [← pow_mul]
  have e2 : ((503 / 500 : ℝ) ^ 10) ^ 20
      = (503 / 500 : ℝ) ^ 200 := by rw [← pow_mul]
  have e3 : ((1061 / 1000 : ℝ) ^ 10) ^ 2
      = (1061 / 1000 : ℝ) ^ 20 := by rw [← pow_mul]
  have h20 : (1061 / 1000 : ℝ) ^ 20
      ≤ (503 / 500 : ℝ) ^ 200 := by
    have hmono : (1061 / 1000 : ℝ) ^ 20
        ≤ ((503 / 500 : ℝ) ^ 10) ^ 20 := step2
    rw [e2] at hmono
    exact hmono
  have h200 : (9 / 5 : ℝ) ^ 2 ≤ (503 / 500 : ℝ) ^ 200 := by
    have := step3
    rw [e3] at this
    exact le_trans this h20
  rw [e1] at step1
  have h9 : (3 : ℝ) < (9 / 5 : ℝ) ^ 2 := by norm_num
  have hfinal : (3 : ℝ) < (5003 / 5000 : ℝ) ^ 2000 :=
    lt_of_lt_of_le h9 (le_trans h200 step1)
  exact hfinal

/-- `xEps θ = x0 θ * 3^(1/2000)` where
`x0 θ = (1/3) (3/2)^θ` is the eps=0 factor. -/
theorem xEps_eq (θ : ℝ) :
    xEps θ = ((1 / 3) * (3 / 2 : ℝ) ^ θ)
      * (3 : ℝ) ^ (1 / 2000 : ℝ) := by
  unfold xEps
  have hsplit : (-(1 - 1 / 2000 : ℝ))
      = (-1 : ℝ) + 1 / 2000 := by norm_num
  rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  have hneg : (3 : ℝ) ^ (-1 : ℝ) = 1 / 3 := by
    rw [Real.rpow_neg_one]
    norm_num
  rw [hneg]
  ring

theorem x0_pow_three :
    ((1 / 3) * (3 / 2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = 3 / 16 := by
  have h : ((3 / 2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3
      = (3 / 2 : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ)
        by norm_num, Real.rpow_natCast]
  rw [mul_pow, h]
  norm_num

theorem x0_pow_six :
    ((1 / 3) * (3 / 2 : ℝ) ^ (11 / 6 : ℝ)) ^ 6
      = (1 / 729) * (3 / 2 : ℝ) ^ 11 := by
  have h : ((3 / 2 : ℝ) ^ (11 / 6 : ℝ)) ^ 6
      = (3 / 2 : ℝ) ^ 11 := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      show (11 / 6 : ℝ) * ((6 : ℕ) : ℝ) = ((11 : ℕ) : ℝ)
        by norm_num, Real.rpow_natCast]
  rw [mul_pow, h]
  norm_num

theorem z_pow_three_eps :
    ((2 : ℝ) ^ (-(4 / 3 : ℝ))) ^ 3 = 1 / 16 := by
  rw [← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (-(4 / 3 : ℝ)) * ((3 : ℕ) : ℝ)
      = -(((4 : ℕ) : ℝ)) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast]
  norm_num

theorem z_pow_six_eps :
    ((2 : ℝ) ^ (-(11 / 6 : ℝ))) ^ 6 = 1 / 2048 := by
  rw [← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (-(11 / 6 : ℝ)) * ((6 : ℕ) : ℝ)
      = -(((11 : ℕ) : ℝ)) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast]
  norm_num

theorem xEps_le_of_x0_le {θ xu0 : ℝ}
    (hx0 : (1 / 3) * (3 / 2 : ℝ) ^ θ ≤ xu0)
    (hxu0 : 0 ≤ xu0) :
    xEps θ ≤ xu0 * (5003 / 5000) := by
  rw [xEps_eq]
  apply mul_le_mul hx0 three_rpow_eps_le
  · positivity
  · linarith

/-- First theta, eps = 1/2000: `F_A < 1` and `F_D < 1`
at (4/3, 5) (paper values 0.99693, 0.98689). -/
theorem factor_eps_43 :
    fAEps (4 / 3) 5 < 1 ∧ fDEps (4 / 3) 5 < 1 := by
  apply factor_lt_one_of_bounds (by norm_num)
    (xu := 57275 / 100000) (zu := 3969 / 10000)
  · have hx0 : (1 / 3) * (3 / 2 : ℝ) ^ (4 / 3 : ℝ)
        ≤ 5724 / 10000 := by
      apply le_of_lt
      apply lt_of_pow_lt_eps (n := 3) (by norm_num)
      rw [x0_pow_three]
      norm_num
    have h := xEps_le_of_x0_le hx0 (by norm_num)
    have hle : (5724 / 10000 : ℝ) * (5003 / 5000)
        ≤ 57275 / 100000 := by norm_num
    linarith
  · norm_num
  · apply le_of_lt
    apply lt_of_pow_lt_eps (n := 3) (by norm_num)
    rw [z_pow_three_eps]
    norm_num
  · norm_num
  · norm_num

/-- Second theta, eps = 1/2000: `F_A < 1` and `F_D < 1`
at (11/6, 35/4) (paper values 0.99903, 0.83102). -/
theorem factor_eps_116 :
    fAEps (11 / 6) (35 / 4) < 1
      ∧ fDEps (11 / 6) (35 / 4) < 1 := by
  apply factor_lt_one_of_bounds (by norm_num)
    (xu := 70143 / 100000) (zu := 2807 / 10000)
  · have hx0 : (1 / 3) * (3 / 2 : ℝ) ^ (11 / 6 : ℝ)
        ≤ 7010 / 10000 := by
      apply le_of_lt
      apply lt_of_pow_lt_eps (n := 6) (by norm_num)
      rw [x0_pow_six]
      norm_num
    have h := xEps_le_of_x0_le hx0 (by norm_num)
    have hle : (7010 / 10000 : ℝ) * (5003 / 5000)
        ≤ 70143 / 100000 := by norm_num
    linarith
  · norm_num
  · apply le_of_lt
    apply lt_of_pow_lt_eps (n := 6) (by norm_num)
    rw [z_pow_six_eps]
    norm_num
  · norm_num
  · norm_num
