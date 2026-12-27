import Mathlib

open scoped Topology

namespace CollatzConjecture.CubicLegendreCapLaw

/-- Closed-form middle piece `P(t)`, so the cap law is `R(x) = s * P(t)`
for `t = (x - mu) / s`.  Identification with any census/pricing data is a
caller hypothesis and is not asserted here. -/
noncomputable def P (k q r t : ℝ) : ℝ :=
  (t + 1) ^ 2 / 4 + k * (t + 1) ^ 2 * (t - 2) / 12
    + q * (t ^ 2 - 1) ^ 2 / 24 + r * t * (t ^ 2 - 1) ^ 2 / 40

/-- `F(t) = P'(t)`, with `r`-coefficient `t^4/8 - 3t^2/20 + 1/40`. -/
noncomputable def F (k q r t : ℝ) : ℝ :=
  1 / 2 + t / 2 + k * (t ^ 2 - 1) / 4 + q * t * (t ^ 2 - 1) / 6
    + r * (t ^ 4 / 8 - 3 * t ^ 2 / 20 + 1 / 40)

/-- Density `g(t) = F'(t)` on `t ∈ [-1, 1]`, used for the moment
definitions below. -/
noncomputable def density (k q r t : ℝ) : ℝ :=
  1 / 2 + k * t / 2 + q * (t ^ 2 / 2 - 1 / 6)
    + r * (t ^ 3 / 2 - 3 * t / 10)

noncomputable def Rmid (s mu k q r x : ℝ) : ℝ :=
  s * P k q r ((x - mu) / s)

noncomputable def Fmid (s mu k q r x : ℝ) : ℝ :=
  F k q r ((x - mu) / s)

/-- Piecewise cap law: `0` below `a = mu - s`, middle piece on
`[a, b]`, `x - m` above `b = mu + s`. -/
noncomputable def Rcap (m s mu k q r x : ℝ) : ℝ :=
  if x ≤ mu - s then 0
  else if x ≤ mu + s then Rmid s mu k q r x
  else x - m

noncomputable def Fcap (s mu k q r x : ℝ) : ℝ :=
  if x ≤ mu - s then 0
  else if x ≤ mu + s then Fmid s mu k q r x
  else 1

/-- Central moments about `m`, in the `t` variable:
`moment n = ∫_{-1}^1 (t - k/3)^n g(t) dt`, so the `n`-th moment about
`m` is `s^n * moment n` (since `x - m = s * (t - k/3)`). -/
noncomputable def moment (k q r : ℝ) (n : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (t - k / 3) ^ n * density k q r t

theorem hasDerivAt_P (k q r t : ℝ) :
    HasDerivAt (P k q r) (F k q r t) t := by
  have hA : HasDerivAt (fun t : ℝ => (t + 1) ^ 2 / 4) ((t + 1) / 2) t := by
    convert (((hasDerivAt_id t).add_const 1).pow 2).div_const 4 using 1 <;> first | (funext t; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]) | (simp; ring)
  have hB : HasDerivAt (fun t : ℝ => k * (t + 1) ^ 2 * (t - 2) / 12)
      (k * (t ^ 2 - 1) / 4) t := by
    convert ((((hasDerivAt_id t).add_const 1).pow 2).const_mul k |>.mul
      ((hasDerivAt_id t).sub_const 2)).div_const 12 using 1 <;> first | (funext t; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]) | (simp; ring)
  have hC : HasDerivAt (fun t : ℝ => q * (t ^ 2 - 1) ^ 2 / 24)
      (q * t * (t ^ 2 - 1) / 6) t := by
    convert (((((hasDerivAt_id t).pow 2).sub_const 1).pow 2).const_mul q).div_const
      24 using 1 <;> first | (funext t; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]) | (simp; ring)
  have hD : HasDerivAt (fun t : ℝ => r * t * (t ^ 2 - 1) ^ 2 / 40)
      (r * (t ^ 4 / 8 - 3 * t ^ 2 / 20 + 1 / 40)) t := by
    convert ((((hasDerivAt_id t).const_mul r).mul
      ((((hasDerivAt_id t).pow 2).sub_const 1).pow 2)).div_const 40) using 1 <;> first | (funext t; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]) | (simp; ring)
  have hsum := ((hA.add hB).add hC).add hD
  have hderiv : F k q r t = (t + 1) / 2 + k * (t ^ 2 - 1) / 4
      + q * t * (t ^ 2 - 1) / 6 + r * (t ^ 4 / 8 - 3 * t ^ 2 / 20 + 1 / 40) := by
    unfold F; ring
  rw [hderiv]
  have hfun : P k q r = ((fun t : ℝ => (t + 1) ^ 2 / 4)
      + (fun t : ℝ => k * (t + 1) ^ 2 * (t - 2) / 12)
      + (fun t : ℝ => q * (t ^ 2 - 1) ^ 2 / 24)
      + (fun t : ℝ => r * t * (t ^ 2 - 1) ^ 2 / 40)) := by
    funext t; simp only [Pi.add_apply]; unfold P; ring
  rw [hfun]; exact hsum

theorem F_neg_one (k q r : ℝ) : F k q r (-1) = 0 := by
  simp [F]
  ring

theorem F_one (k q r : ℝ) : F k q r 1 = 1 := by
  simp [F]
  ring

theorem P_one (k q r : ℝ) : P k q r 1 = 1 - k / 3 := by
  simp [P]
  ring

theorem hasDerivAt_Rmid {s mu k q r x : ℝ} (hs : s ≠ 0) :
    HasDerivAt (Rmid s mu k q r) (Fmid s mu k q r x) x := by
  have hinner : HasDerivAt (fun x : ℝ => (x - mu) / s) (1 / s) x := by
    convert ((hasDerivAt_id x).sub_const mu).div_const s using 1 <;> first | (funext t; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]) | (simp; ring)
  have hcomp := (hasDerivAt_P k q r ((x - mu) / s)).comp x hinner
  have hmul := hcomp.const_mul s
  have hderiv : Fmid s mu k q r x
      = s * (F k q r ((x - mu) / s) * (1 / s)) := by
    unfold Fmid; field_simp
  rw [hderiv]
  have hfun : Rmid s mu k q r
      = fun y => s * (P k q r ∘ fun x => (x - mu) / s) y := by
    funext y; unfold Rmid; simp only [Function.comp_apply]
  rw [hfun]; exact hmul

theorem Fmid_at_a {s mu k q r : ℝ} (hs : s ≠ 0) :
    Fmid s mu k q r (mu - s) = 0 := by
  have h : (mu - s - mu) / s = -1 := by field_simp; ring
  unfold Fmid
  rw [h]
  exact F_neg_one k q r

theorem Fmid_at_b {s mu k q r : ℝ} (hs : s ≠ 0) :
    Fmid s mu k q r (mu + s) = 1 := by
  have h : (mu + s - mu) / s = 1 := by field_simp; ring
  unfold Fmid
  rw [h]
  exact F_one k q r

theorem Rmid_at_b {m s mu k q r : ℝ} (hs : s ≠ 0)
    (hmu : mu = m - k * s / 3) :
    Rmid s mu k q r (mu + s) = (mu + s) - m := by
  have h : (mu + s - mu) / s = 1 := by field_simp; ring
  unfold Rmid
  rw [h, P_one, hmu]
  ring

theorem hasDerivAt_Rcap_interior {m s mu k q r x : ℝ} (hs : s ≠ 0)
    (ha : mu - s < x) (hb : x < mu + s) :
    HasDerivAt (Rcap m s mu k q r) (Fcap s mu k q r x) x := by
  have hev : Rcap m s mu k q r =ᶠ[𝓝 x] Rmid s mu k q r := by
    filter_upwards [Ioo_mem_nhds ha hb] with y hy
    simp [Rcap, not_le.mpr hy.1, hy.2.le]
  have hFx : Fcap s mu k q r x = Fmid s mu k q r x := by
    simp [Fcap, not_le.mpr ha, hb.le]
  rw [hFx]
  exact (hasDerivAt_Rmid hs).congr_of_eventuallyEq hev

/-- `r`-crossing: increasing `r` raises `R` above `mu` and lowers it
below `mu`, since `dR/dr = s * t * (t^2 - 1)^2 / 40` has the sign of
`t`. -/
theorem Rmid_crossing_left {s mu k q r1 r2 x : ℝ} (hs : 0 < s)
    (hr : r1 < r2) (ha : mu - s ≤ x) (hx : x ≤ mu) :
    Rmid s mu k q r2 x ≤ Rmid s mu k q r1 x := by
  set t := (x - mu) / s with ht_def
  have ht_le : t ≤ 0 := by
    rw [ht_def]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  have hdiff : Rmid s mu k q r1 x - Rmid s mu k q r2 x
      = s * ((r1 - r2) * t * (t ^ 2 - 1) ^ 2 / 40) := by
    simp [Rmid, P, ht_def]
    ring
  have hnonneg : 0 ≤ s * ((r1 - r2) * t * (t ^ 2 - 1) ^ 2 / 40) := by
    have h1 : 0 ≤ (r1 - r2) * t := mul_nonneg_of_nonpos_of_nonpos (by linarith) ht_le
    have h2 : 0 ≤ (t ^ 2 - 1) ^ 2 := sq_nonneg _
    positivity
  linarith

theorem Rmid_crossing_right {s mu k q r1 r2 x : ℝ} (hs : 0 < s)
    (hr : r1 < r2) (hx : mu ≤ x) (hb : x ≤ mu + s) :
    Rmid s mu k q r1 x ≤ Rmid s mu k q r2 x := by
  set t := (x - mu) / s with ht_def
  have ht_nonneg : 0 ≤ t := by
    rw [ht_def]
    exact div_nonneg (by linarith) hs.le
  have hdiff : Rmid s mu k q r1 x - Rmid s mu k q r2 x
      = s * ((r1 - r2) * t * (t ^ 2 - 1) ^ 2 / 40) := by
    simp [Rmid, P, ht_def]
    ring
  have hnonpos : s * ((r1 - r2) * t * (t ^ 2 - 1) ^ 2 / 40) ≤ 0 := by
    have h1 : (r1 - r2) * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_nonneg
    have h2 : 0 ≤ (t ^ 2 - 1) ^ 2 := sq_nonneg _
    have h3 : (r1 - r2) * t * (t ^ 2 - 1) ^ 2 / 40 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    exact mul_nonpos_of_nonneg_of_nonpos hs.le h3
  linarith

/-- Exact rational witness that `r` is not a convex-order dial:
stop-loss `R` at `x = -1/2` decreases in `r` while at `x = 1/2` it
increases, so neither direction of convex order holds. -/
theorem not_convex_order_witness :
    Rmid 1 0 0 0 1 (-1 / 2) < Rmid 1 0 0 0 0 (-1 / 2) ∧
      Rmid 1 0 0 0 0 (1 / 2) < Rmid 1 0 0 0 1 (1 / 2) := by
  constructor <;> norm_num [Rmid, P]

/-- Integral of a degree-≤7 polynomial over `[-1, 1]`: odd terms vanish. -/
lemma integral_poly7 (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) :
    (∫ t in (-1 : ℝ)..1,
      c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5
        + c6 * t ^ 6 + c7 * t ^ 7)
      = 2 * c0 + 2 * c2 / 3 + 2 * c4 / 5 + 2 * c6 / 7 := by
  have hInt : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable f MeasureTheory.volume (-1) 1 :=
    fun f hf => hf.intervalIntegrable _ _
  calc (∫ t in (-1 : ℝ)..1,
        c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5
          + c6 * t ^ 6 + c7 * t ^ 7)
      = (∫ t in (-1 : ℝ)..1,
          c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5
            + c6 * t ^ 6)
        + ∫ t in (-1 : ℝ)..1, c7 * t ^ 7 :=
        intervalIntegral.integral_add
          (hInt _ (by fun_prop)) (hInt _ (by fun_prop))
    _ = ((∫ t in (-1 : ℝ)..1,
          c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5)
        + ∫ t in (-1 : ℝ)..1, c6 * t ^ 6)
        + ∫ t in (-1 : ℝ)..1, c7 * t ^ 7 := by
        rw [intervalIntegral.integral_add
          (hInt _ (by fun_prop)) (hInt _ (by fun_prop))]
    _ = (((∫ t in (-1 : ℝ)..1,
          c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4)
        + ∫ t in (-1 : ℝ)..1, c5 * t ^ 5)
        + ∫ t in (-1 : ℝ)..1, c6 * t ^ 6)
        + ∫ t in (-1 : ℝ)..1, c7 * t ^ 7 := by
        rw [intervalIntegral.integral_add
          (hInt _ (by fun_prop)) (hInt _ (by fun_prop))]
    _ = ((((∫ t in (-1 : ℝ)..1, c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)
        + ∫ t in (-1 : ℝ)..1, c4 * t ^ 4)
        + ∫ t in (-1 : ℝ)..1, c5 * t ^ 5)
        + ∫ t in (-1 : ℝ)..1, c6 * t ^ 6)
        + ∫ t in (-1 : ℝ)..1, c7 * t ^ 7 := by
        rw [intervalIntegral.integral_add
          (hInt _ (by fun_prop)) (hInt _ (by fun_prop))]
    _ = (((((∫ t in (-1 : ℝ)..1, c0 + c1 * t + c2 * t ^ 2)
        + ∫ t in (-1 : ℝ)..1, c3 * t ^ 3)
        + ∫ t in (-1 : ℝ)..1, c4 * t ^ 4)
        + ∫ t in (-1 : ℝ)..1, c5 * t ^ 5)
        + ∫ t in (-1 : ℝ)..1, c6 * t ^ 6)
        + ∫ t in (-1 : ℝ)..1, c7 * t ^ 7 := by
        rw [intervalIntegral.integral_add
          (hInt _ (by fun_prop)) (hInt _ (by fun_prop))]
    _ = ((((((∫ t in (-1 : ℝ)..1, c0 + c1 * t)
        + ∫ t in (-1 : ℝ)..1, c2 * t ^ 2)
        + ∫ t in (-1 : ℝ)..1, c3 * t ^ 3)
        + ∫ t in (-1 : ℝ)..1, c4 * t ^ 4)
        + ∫ t in (-1 : ℝ)..1, c5 * t ^ 5)
        + ∫ t in (-1 : ℝ)..1, c6 * t ^ 6)
        + ∫ t in (-1 : ℝ)..1, c7 * t ^ 7 := by
        rw [intervalIntegral.integral_add
          (hInt _ (by fun_prop)) (hInt _ (by fun_prop))]
    _ = (((((((∫ t in (-1 : ℝ)..1, c0)
        + ∫ t in (-1 : ℝ)..1, c1 * t)
        + ∫ t in (-1 : ℝ)..1, c2 * t ^ 2)
        + ∫ t in (-1 : ℝ)..1, c3 * t ^ 3)
        + ∫ t in (-1 : ℝ)..1, c4 * t ^ 4)
        + ∫ t in (-1 : ℝ)..1, c5 * t ^ 5)
        + ∫ t in (-1 : ℝ)..1, c6 * t ^ 6)
        + ∫ t in (-1 : ℝ)..1, c7 * t ^ 7 := by
        rw [intervalIntegral.integral_add
          (hInt _ (by fun_prop)) (hInt _ (by fun_prop))]
    _ = 2 * c0 + 2 * c2 / 3 + 2 * c4 / 5 + 2 * c6 / 7 := by
        simp [intervalIntegral.integral_const_mul,
          integral_pow, intervalIntegral.integral_const]
        rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
        ring

/-- Variance is `r`-independent: `Var = s^2 * (15 + 4q - 5k^2) / 45`. -/
theorem variance_eq (s k q r : ℝ) :
    s ^ 2 * moment k q r 2 = s ^ 2 * (15 + 4 * q - 5 * k ^ 2) / 45 := by
  have hexpand : moment k q r 2
      = ∫ t in (-1 : ℝ)..1,
          (-k ^ 2 * q / 54 + k ^ 2 / 18)
            + (k ^ 3 / 18 - k ^ 2 * r / 30 + k * q / 9 - k / 3) * t
            + (k ^ 2 * q / 18 - k ^ 2 / 3 + k * r / 5 - q / 6 + 1 / 2) * t ^ 2
            + (k ^ 2 * r / 18 - k * q / 3 + k / 2 - 3 * r / 10) * t ^ 3
            + (-k * r / 3 + q / 2) * t ^ 4
            + (r / 2) * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 := by
    unfold moment
    apply intervalIntegral.integral_congr
    intro t _
    simp [density]
    ring
  rw [hexpand, integral_poly7]
  ring

/-- Third central moment at `k = q = 0` is `4 * r * s^3 / 175`. -/
theorem m3_eq (s r : ℝ) :
    s ^ 3 * moment 0 0 r 3 = 4 * r * s ^ 3 / 175 := by
  have hexpand : moment 0 0 r 3
      = ∫ t in (-1 : ℝ)..1,
          0 + 0 * t + 0 * t ^ 2 + (1 / 2 : ℝ) * t ^ 3
            + (-3 * r / 10) * t ^ 4 + 0 * t ^ 5 + (r / 2) * t ^ 6
            + 0 * t ^ 7 := by
    unfold moment
    apply intervalIntegral.integral_congr
    intro t _
    simp [density]
    ring
  rw [hexpand, integral_poly7]
  ring

/-- Fourth central moment at `k = q = 0` is `s^4 / 5`, `r`-independent. -/
theorem m4_eq (s r : ℝ) :
    s ^ 4 * moment 0 0 r 4 = s ^ 4 / 5 := by
  have hexpand : moment 0 0 r 4
      = ∫ t in (-1 : ℝ)..1,
          0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + (1 / 2 : ℝ) * t ^ 4
            + (-3 * r / 10) * t ^ 5 + 0 * t ^ 6 + (r / 2) * t ^ 7 := by
    unfold moment
    apply intervalIntegral.integral_congr
    intro t _
    simp [density]
    ring
  rw [hexpand, integral_poly7]
  ring

/-- VOI envelope under the explicit envelope hypothesis: at the optimum
`tstar` (held fixed, as the first-order condition kills the `dt*/dr`
term), `VOI(r) = clair(r) + w * s * P(tstar)`, so
`dVOI/dr = dclair/dr + w * s * tstar * (tstar^2 - 1)^2 / 40`. -/
theorem voi_envelope {clair VOI : ℝ → ℝ} {dclair w s k q tstar r0 : ℝ}
    (hclair : HasDerivAt clair dclair r0)
    (hVOI : ∀ r, VOI r = clair r + w * s * P k q r tstar) :
    HasDerivAt VOI
      (dclair + w * s * tstar * (tstar ^ 2 - 1) ^ 2 / 40) r0 := by
  have hP : HasDerivAt (fun r : ℝ => w * s * P k q r tstar)
      (w * s * tstar * (tstar ^ 2 - 1) ^ 2 / 40) r0 := by
    have heq : (fun r : ℝ => w * s * P k q r tstar)
        = fun r : ℝ => w * s * P k q 0 tstar
            + (w * s * tstar * (tstar ^ 2 - 1) ^ 2 / 40) * r := by
      funext r
      simp [P]
      ring
    rw [heq]
    convert (hasDerivAt_const r0 (w * s * P k q 0 tstar)).add
      ((hasDerivAt_id r0).const_mul
        (w * s * tstar * (tstar ^ 2 - 1) ^ 2 / 40)) using 1 <;> first | (funext t; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]) | simp
  have hsum := hclair.add hP
  convert hsum using 1
  funext r
  simp [Pi.add_apply, hVOI r]

end CollatzConjecture.CubicLegendreCapLaw
