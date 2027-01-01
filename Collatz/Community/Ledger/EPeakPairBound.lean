import Mathlib
import Collatz.Community.Ledger.EPeakMainCoordinate

/-!
# E_peak pair branch: `θ_pair ≤ 3/2 + main`, unconditionally

Setting of `EPeakMainCoordinate`: `s = i + m`, `V = (3/2)^s`, `Uc = (3/2)^(t+2)`,
`K = Uc / 2^(s+δ)`, `q = K V`, `G = K 3^m`, `x = (2/3)^m (1+G)`,
`main = (1+G)/4 · (3/2)^i / Uc`.

The Stage1 gap lines (as in the rational cross-check of note n-0b6fbc4300), for
`n = 0, …, s+2`, with `X_n = 2^n / 2^(s+2)`, `Z_n = 2^-(n+δ)`, `p_n = (3/2)^n / V`,
`W = K/4`:

* `A_n(c) = ((-6Uc-1)/4 - W + Z_n Uc + p_n) c + (2p_n - 1/2 + 2(1-X_n) Z_n Uc - 3/V)`,
* `D_n(c) = ((2Uc-1)/4 - 2W + X_n Z_n p_n + (Z_n-1)/V) c
            + (-1/2 - 1/V + 2X_n Z_n p_n + 2Z_n(1-2X_n)/V)`.

The pair witness against `D_n` is the meeting point `cp_n` of `A_i` and `D_n`, and the
pair peak is `θ_pair(n) = V · (f - A_i(cp_n))` with `f = -1/2 + x/2 - K/8`.

## Results

* `aSlope_i`, `aIcpt_i` : `A_i` has slope `-(3/2)Uc - 1/4 - K/4 + x` and intercept
  `2x - 1/2 - K/2 - 3/V` exactly.
* `theta_line_le` : an abstract bound. For any line `D` of the Stage1 `D` shape with
  `0 ≤ X ≤ 1`, `0 ≤ Z`, `1/V ≤ p`, the peak against `A` is at most `3/2 + xV/(4U)`, given
  `9/4 ≤ U`, `81/16 ≤ V`, `0 < K ≤ x/32`, `x ≤ 32/81`, `16 K V ≤ x V - 1`.
* `thetaPair_le` : **`θ_pair(n) ≤ 3/2 + main` for every `n ≤ s+2`** (so in particular for
  the argmin line `D_*`), whenever `m ≥ 4` and `G ≤ 1`. No other hypothesis.
* `theta_upper` : with `θ = max θ_pair(n) (3 - 3q/8 + rem)`, unconditionally
  `θ ≤ max (3/2 + main) (3 - 3q/8 + main)`. This discharges the hypothesis `hpair` of
  `EPeakMainCoordinate.theta_upper_sharp`.
* `theta_two_sided` : the matching lower bound `3 - 3q/8 + (3087/5184) main ≤ θ` together
  with the upper bound above, both with no hypothesis on `θ_pair`.

## Proof idea

`cp_n = N_n / M_n` with `N_n = b - e_n ≤ N_0 = 2x - K/2 - 2/V` and
`M_n = d_n - a ≥ M_0 = 2U - K/4 - x - 1/V > 0` (the `n`-dependent terms
`X Z p`, `Z/V`, `2Z(Xp + (1-2X)/V)` are all `≥ 0`). The target is then the single
polynomial inequality `UV·(V|a|N_0 - R M_0) = U·B + qy/16 + y²/4 + y/4 ≤ 0` (`y = xV`), where
`B ≤ -(15/32)y² + 2y - V/2 - 3/2 < 0` by `q ≤ y/32`.

Numerically (exact rationals, 1785 Stage1 instances with `s ∈ [16,40]`, `q ≤ 20`) the relative
slack `(3/2 + main - θ_pair)/main` is about `1.4%` at worst, so the constant `1` in front of
`main` is close to sharp.
-/

namespace CollatzConjecture.EPeakPairBound

open CollatzConjecture.EPeakMainCoordinate

/-! ## 1. An abstract line bound -/

/-- The polynomial core in `y = xV`, `q = KV`. -/
theorem core_poly {U V q y : ℝ} (hU : 9/4 ≤ U) (hV : 81/16 ≤ V) (hq0 : 0 ≤ q)
    (hqy : q ≤ y / 32) (hy0 : 0 ≤ y) :
    U * (-7 * q^2/32 + q * y - q * V/8 - 5 * q/4 - y^2/2 + 2 * y - V/2 - 3/2)
      + q * y/16 + y^2/4 + y/4 ≤ 0 := by
  have hqyy : q * y ≤ y / 32 * y := mul_le_mul_of_nonneg_right hqy hy0
  have hqV : 0 ≤ q * V := by positivity
  have hq2 : 0 ≤ q^2 := sq_nonneg q
  have hBB : -7 * q^2/32 + q * y - q * V/8 - 5 * q/4 - y^2/2 + 2 * y - V/2 - 3/2
      ≤ -(15/32) * y^2 + 2 * y - V/2 - 3/2 := by nlinarith
  have hB'neg : -(15/32) * y^2 + 2 * y - V/2 - 3/2 ≤ 0 := by
    nlinarith [sq_nonneg (y - 32/15)]
  have hUB : U * (-7 * q^2/32 + q * y - q * V/8 - 5 * q/4 - y^2/2 + 2 * y - V/2 - 3/2)
      ≤ 9/4 * (-(15/32) * y^2 + 2 * y - V/2 - 3/2) := by
    have h1 := mul_le_mul_of_nonneg_left hBB (by linarith : (0:ℝ) ≤ U)
    have h2 : U * (-(15/32) * y^2 + 2 * y - V/2 - 3/2)
        ≤ 9/4 * (-(15/32) * y^2 + 2 * y - V/2 - 3/2) :=
      mul_le_mul_of_nonpos_right hU hB'neg
    linarith
  have hfin : 9/4 * (-(15/32) * y^2 + 2 * y - V/2 - 3/2) + y^2/512 + y^2/4 + y/4 ≤ 0 := by
    nlinarith [sq_nonneg (y - 3)]
  nlinarith

/-- The core in the original variables. -/
theorem core_ineq {U V K x : ℝ} (hU : 9/4 ≤ U) (hV : 81/16 ≤ V) (hK : 0 < K)
    (hKx : K ≤ x/32) (hy1 : 1 ≤ x * V) :
    V * (3/2 * U + 1/4 + K/4 - x) * (2 * x - K/2 - 2/V)
      ≤ (-3/2 + 3 * (x * V)/2 - 3 * (K * V)/8 + (x * V)/(4 * U))
          * (2 * U - K/4 - x - 1/V) := by
  have hVp : 0 < V := by linarith
  have hUp : 0 < U := by linarith
  have hqy : K * V ≤ x * V / 32 := by
    have := mul_le_mul_of_nonneg_right hKx hVp.le
    linarith
  have hc := core_poly hU hV (by positivity : 0 ≤ K * V) hqy (by linarith)
  have hid : V * (3/2 * U + 1/4 + K/4 - x) * (2 * x - K/2 - 2/V)
      - (-3/2 + 3 * (x * V)/2 - 3 * (K * V)/8 + (x * V)/(4 * U))
          * (2 * U - K/4 - x - 1/V)
      = (U * (-7 * (K*V)^2/32 + (K*V) * (x*V) - (K*V) * V/8 - 5 * (K*V)/4 - (x*V)^2/2
          + 2 * (x*V) - V/2 - 3/2) + (K*V) * (x*V)/16 + (x*V)^2/4 + (x*V)/4) / (U * V) := by
    field_simp
    ring
  have : (U * (-7 * (K*V)^2/32 + (K*V) * (x*V) - (K*V) * V/8 - 5 * (K*V)/4 - (x*V)^2/2
          + 2 * (x*V) - V/2 - 3/2) + (K*V) * (x*V)/16 + (x*V)^2/4 + (x*V)/4) / (U * V) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hc (by positivity)
  linarith

/-- The peak of the meeting point of `A : c ↦ a c + b` with a Stage1 `D`-shaped line. -/
noncomputable def thetaLine (U V K x X Z p : ℝ) : ℝ :=
  V * ((-1/2 + x/2 - K/8)
    - ((-(3/2) * U - 1/4 - K/4 + x)
        * ((-1/2 - 1/V + 2 * X * Z * p + 2 * Z * (1 - 2 * X)/V - (2 * x - 1/2 - K/2 - 3/V))
          / ((-(3/2) * U - 1/4 - K/4 + x)
              - ((2 * U - 1)/4 - 2 * (K/4) + X * Z * p + (Z - 1)/V)))
      + (2 * x - 1/2 - K/2 - 3/V)))

theorem theta_line_le {U V K x X Z p : ℝ} (hU : 9/4 ≤ U) (hV : 81/16 ≤ V) (hK : 0 < K)
    (hKx : K ≤ x/32) (hx1 : x ≤ 32/81) (hq : 16 * K * V ≤ x * V - 1)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hZ : 0 ≤ Z) (hp : 1/V ≤ p) :
    thetaLine U V K x X Z p ≤ 3/2 + x * V / (4 * U) := by
  have hVp : 0 < V := by linarith
  have hUp : 0 < U := by linarith
  have hiV : 0 < 1/V := by positivity
  have hiV' : 1/V ≤ 16/81 := by rw [div_le_iff₀ hVp]; linarith
  have hKV : 0 < K * V := by positivity
  have hy1 : 1 ≤ x * V := by linarith
  have hcore := core_ineq hU hV hK hKx hy1
  -- the moving parts of `D_n`
  have hp0 : 0 ≤ p := le_trans hiV.le hp
  have hXZp : 0 ≤ X * Z * p := by positivity
  have hZV : 0 ≤ Z / V := by positivity
  have hNmove : 0 ≤ 2 * X * Z * p + 2 * Z * (1 - 2 * X)/V := by
    have h1 : X * (1/V) ≤ X * p := mul_le_mul_of_nonneg_left hp hX0
    have h4 : X/V ≤ 1/V := by
      rw [div_le_div_iff_of_pos_right hVp]; exact hX1
    have h2 : 0 ≤ X * p + (1 - 2 * X)/V := by
      have e1 : X * (1/V) = X/V := by ring
      have e2 : (1 - 2 * X)/V = 1/V - 2 * (X/V) := by ring
      rw [e2]; linarith
    have : 2 * X * Z * p + 2 * Z * (1 - 2 * X)/V = 2 * Z * (X * p + (1 - 2 * X)/V) := by ring
    rw [this]; positivity
  unfold thetaLine
  generalize hNn : 2 * X * Z * p + 2 * Z * (1 - 2 * X)/V = Nm at hNmove
  generalize hMn : X * Z * p + Z / V = Mm
  have hMm : 0 ≤ Mm := by rw [← hMn]; linarith
  have hnum : -1/2 - 1/V + 2 * X * Z * p + 2 * Z * (1 - 2 * X)/V - (2 * x - 1/2 - K/2 - 3/V)
      = -((2 * x - K/2 - 2/V) - Nm) := by rw [← hNn]; ring
  have hden : (-(3/2) * U - 1/4 - K/4 + x) - ((2 * U - 1)/4 - 2 * (K/4) + X * Z * p + (Z - 1)/V)
      = -((2 * U - K/4 - x - 1/V) + Mm) := by rw [← hMn]; ring
  rw [hnum, hden, neg_div_neg_eq]
  have hM0pos : 0 < 2 * U - K/4 - x - 1/V := by linarith
  have hMpos : 0 < 2 * U - K/4 - x - 1/V + Mm := by linarith
  have hapos : 0 < 3/2 * U + 1/4 + K/4 - x := by linarith
  set R := -3/2 + 3 * (x * V)/2 - 3 * (K * V)/8 + (x * V)/(4 * U) with hR
  have hRnn : 0 ≤ R := by
    have : 0 ≤ (x * V)/(4 * U) := by positivity
    rw [hR]; linarith
  have hkey : V * (3/2 * U + 1/4 + K/4 - x) * ((2 * x - K/2 - 2/V - Nm)
      / (2 * U - K/4 - x - 1/V + Mm)) ≤ R := by
    rw [mul_div_assoc', div_le_iff₀ hMpos]
    have h1 : V * (3/2 * U + 1/4 + K/4 - x) * (2 * x - K/2 - 2/V - Nm)
        ≤ V * (3/2 * U + 1/4 + K/4 - x) * (2 * x - K/2 - 2/V) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h2 : R * (2 * U - K/4 - x - 1/V) ≤ R * (2 * U - K/4 - x - 1/V + Mm) :=
      mul_le_mul_of_nonneg_left (by linarith) hRnn
    linarith
  have hfb : V * ((-1/2 + x/2 - K/8) - (2 * x - 1/2 - K/2 - 3/V))
      = 3 - 3 * (x * V)/2 + 3 * (K * V)/8 := by
    field_simp; ring
  have : V * ((-1/2 + x/2 - K/8) - ((-(3/2) * U - 1/4 - K/4 + x)
        * ((2 * x - K/2 - 2/V - Nm) / (2 * U - K/4 - x - 1/V + Mm))
        + (2 * x - 1/2 - K/2 - 3/V)))
      = V * ((-1/2 + x/2 - K/8) - (2 * x - 1/2 - K/2 - 3/V))
        + V * (3/2 * U + 1/4 + K/4 - x) * ((2 * x - K/2 - 2/V - Nm)
          / (2 * U - K/4 - x - 1/V + Mm)) := by ring
  rw [this, hfb]
  rw [hR] at hkey
  linarith

/-! ## 2. The concrete Stage1 lines -/

variable (i m t δ : ℕ)

/-- `X_n = 2^n / 2^(s+2)`. -/
noncomputable def Xn (n : ℕ) : ℝ := (2:ℝ)^n / (2:ℝ)^(i+m+2)
/-- `Z_n = 2^-(n+δ)`. -/
noncomputable def Zn (n : ℕ) : ℝ := 1 / (2:ℝ)^(n+δ)
/-- `p_n = (3/2)^n / V`. -/
noncomputable def pn (n : ℕ) : ℝ := (3/2:ℝ)^n / V i m

/-- Slope of the Stage1 line `A_n`. -/
noncomputable def aSlope (n : ℕ) : ℝ :=
  (-6 * Uc t - 1)/4 - K i m t δ/4 + Zn δ n * Uc t + pn i m n
/-- Intercept of the Stage1 line `A_n`. -/
noncomputable def aIcpt (n : ℕ) : ℝ :=
  2 * pn i m n - 1/2 + 2 * (1 - Xn i m n) * Zn δ n * Uc t - 3 / V i m
/-- Slope of the Stage1 line `D_n`. -/
noncomputable def dSlope (n : ℕ) : ℝ :=
  (2 * Uc t - 1)/4 - 2 * (K i m t δ/4) + Xn i m n * Zn δ n * pn i m n + (Zn δ n - 1) / V i m
/-- Intercept of the Stage1 line `D_n`. -/
noncomputable def dIcpt (n : ℕ) : ℝ :=
  -1/2 - 1 / V i m + 2 * Xn i m n * Zn δ n * pn i m n
    + 2 * Zn δ n * (1 - 2 * Xn i m n) / V i m

/-- The level `f = -1/2 + x/2 - K/8`. -/
noncomputable def fLevel : ℝ := -1/2 + x i m t δ/2 - K i m t δ/8

/-- Meeting point of `A_i` and `D_n`. -/
noncomputable def cp (n : ℕ) : ℝ :=
  (dIcpt i m δ n - aIcpt i m t δ i) / (aSlope i m t δ i - dSlope i m t δ n)

/-- The pair peak against `D_n`: `θ_pair(n) = V (f - A_i(cp_n))`. -/
noncomputable def thetaPair (n : ℕ) : ℝ :=
  V i m * (fLevel i m t δ - (aSlope i m t δ i * cp i m t δ n + aIcpt i m t δ i))

theorem Zi_mul_Uc_add_pi : Zn δ i * Uc t + pn i m i = x i m t δ := by
  unfold Zn pn x G K V
  have h2 : (0:ℝ) < 2^i := by positivity
  have h2' : (0:ℝ) < 2^m := by positivity
  have h2'' : (0:ℝ) < 2^δ := by positivity
  have h3 : (0:ℝ) < 3^i := by positivity
  have h3' : (0:ℝ) < 3^m := by positivity
  rw [div_pow, div_pow, div_pow, pow_add, pow_add, pow_add, pow_add]
  field_simp
  ring

theorem aSlope_i :
    aSlope i m t δ i = -(3/2) * Uc t - 1/4 - K i m t δ/4 + x i m t δ := by
  have h := Zi_mul_Uc_add_pi i m t δ
  unfold aSlope
  linarith

theorem Zi_mul_Uc : Zn δ i * Uc t = K i m t δ * (2:ℝ)^m := by
  unfold Zn K
  rw [pow_add, pow_add]
  have : (0:ℝ) < 2^i := by positivity
  have : (0:ℝ) < 2^m := by positivity
  have : (0:ℝ) < 2^δ := by positivity
  field_simp
  ring

theorem Xi_eq : Xn i m i = 1 / ((2:ℝ)^m * 4) := by
  unfold Xn
  rw [pow_add, pow_add]
  have : (0:ℝ) < 2^i := by positivity
  field_simp
  norm_num

theorem aIcpt_i :
    aIcpt i m t δ i = 2 * x i m t δ - 1/2 - K i m t δ/2 - 3 / V i m := by
  have h := Zi_mul_Uc_add_pi i m t δ
  have h2 := Zi_mul_Uc i m t δ
  have hX := Xi_eq i m
  unfold aIcpt
  have : 2 * (1 - Xn i m i) * Zn δ i * Uc t
      = 2 * (Zn δ i * Uc t) - 2 * Xn i m i * (Zn δ i * Uc t) := by ring
  rw [this, hX, h2]
  have : 2 * (1 / ((2:ℝ)^m * 4)) * (K i m t δ * 2^m) = K i m t δ / 2 := by
    have : (0:ℝ) < 2^m := by positivity
    field_simp
    ring
  rw [this]
  have h' : pn i m i = x i m t δ - K i m t δ * 2^m := by rw [← h2]; linarith
  rw [h']
  ring

theorem thetaPair_eq (n : ℕ) :
    thetaPair i m t δ n
      = thetaLine (Uc t) (V i m) (K i m t δ) (x i m t δ) (Xn i m n) (Zn δ n) (pn i m n) := by
  unfold thetaPair cp thetaLine fLevel
  rw [aSlope_i, aIcpt_i]
  unfold dSlope dIcpt
  ring_nf

variable {i m t δ}

theorem V_ge (hm : 4 ≤ m) : (81/16:ℝ) ≤ V i m := by
  unfold V
  calc (81/16:ℝ) = (3/2)^4 := by norm_num
    _ ≤ (3/2)^(i+m) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem q_le_xV (hm : 4 ≤ m) :
    16 * K i m t δ * V i m ≤ x i m t δ * V i m - 1 := by
  have hG := G_pos i m t δ
  have hKV : K i m t δ * V i m = G i m t δ * (3/2:ℝ)^i / (2:ℝ)^m := by
    unfold G V
    rw [div_pow, div_pow, pow_add, pow_add]
    have : (0:ℝ) < 2^i := by positivity
    have : (0:ℝ) < 2^m := by positivity
    have : (0:ℝ) < 3^m := by positivity
    field_simp
  have hxV : x i m t δ * V i m = (1 + G i m t δ) * (3/2:ℝ)^i := by
    unfold x V
    have h : (2/3:ℝ)^m * (3/2)^m = 1 := by rw [← mul_pow]; norm_num
    rw [pow_add]
    linear_combination (1 + G i m t δ) * (3/2:ℝ)^i * h
  rw [mul_assoc, hKV, hxV]
  have h16 := two_pow_ge hm
  have hP : (1:ℝ) ≤ (3/2)^i := one_le_pow₀ (by norm_num)
  have h2m : (0:ℝ) < 2^m := by positivity
  have : 16 * (G i m t δ * (3/2:ℝ)^i / 2^m) ≤ G i m t δ * (3/2:ℝ)^i := by
    rw [mul_div_assoc', div_le_iff₀ h2m]
    have : 0 ≤ G i m t δ * (3/2:ℝ)^i := by positivity
    nlinarith
  nlinarith

/-- **Pair-branch bound.** For every Stage1 `D`-line index `n ≤ s+2`,
`θ_pair(n) ≤ 3/2 + main`, assuming only `m ≥ 4` and `G ≤ 1`. -/
theorem thetaPair_le (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) {n : ℕ} (hn : n ≤ i + m + 2) :
    thetaPair i m t δ n ≤ 3/2 + main i m t δ := by
  rw [thetaPair_eq, main_eq_xV]
  have hu := u_le (t := t) (δ := δ) hm hG1
  have hx := x_pos (i := i) (m := m) (t := t) (δ := δ)
  have hKx : K i m t δ ≤ x i m t δ / 32 := by
    rw [div_le_iff₀ (by positivity)] at hu
    linarith
  apply theta_line_le (Uc_ge t) (V_ge hm) (K_pos i m t δ) hKx (x_le hm hG1) (q_le_xV hm)
  · unfold Xn; positivity
  · unfold Xn
    rw [div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hn
  · unfold Zn; positivity
  · unfold pn
    have hV : 0 < V i m := by unfold V; positivity
    apply div_le_div_of_nonneg_right _ hV.le
    exact one_le_pow₀ (by norm_num)

/-- **Unconditional sharp θ upper bound.** -/
theorem theta_upper (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) {n : ℕ} (hn : n ≤ i + m + 2)
    {θ : ℝ} (hθ : θ = max (thetaPair i m t δ n) (3 - 3 * q i m t δ / 8 + rem i m t δ)) :
    θ ≤ max (3/2 + main i m t δ) (3 - 3 * q i m t δ / 8 + main i m t δ) :=
  theta_upper_sharp hm hG1 hθ (thetaPair_le hm hG1 hn)

/-- **Two-sided θ bounds, unconditional.** -/
theorem theta_two_sided (hm : 4 ≤ m) (hG1 : G i m t δ ≤ 1) {n : ℕ} (hn : n ≤ i + m + 2)
    {θ : ℝ} (hθ : θ = max (thetaPair i m t δ n) (3 - 3 * q i m t δ / 8 + rem i m t δ)) :
    3 - 3 * q i m t δ / 8 + 3087/5184 * main i m t δ ≤ θ ∧
      θ ≤ max (3/2 + main i m t δ) (3 - 3 * q i m t δ / 8 + main i m t δ) :=
  ⟨(theta_bounds hm hG1 hθ (thetaPair_le hm hG1 hn)).1, theta_upper hm hG1 hn hθ⟩

end CollatzConjecture.EPeakPairBound
