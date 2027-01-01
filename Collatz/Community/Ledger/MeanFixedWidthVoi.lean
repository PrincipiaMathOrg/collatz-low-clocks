import Mathlib
import Collatz.Community.Ledger.CapIntervalPrecommit

/-!
Mean-fixed width VOI, Jensen/clairvoyant value, width-response sign, and
two-point kink optimality (thinking-g, abstract reals only).

Reuses `gain`, `gp`, `regret`, `obj`, `clair` from the landed
`CapIntervalPrecommit`.  Cap `c` is uniform on `[c1, c2]` (mean
`m = (c1 + c2) / 2`, width `h = c2 - c1`), or two-point on `{c1, c2}`
with equal probability.  Explicit hypotheses: `0 < 10 + 10 * a0`,
`b0 < 1`, `0 ≤ c1 < c2 ≤ xmax`, `0 < w`.  The width-response statement
takes a differentiable interior branch satisfying the first-order
identity near the width as a hypothesis (existence is not proved).
No census identification, no persistence, no instantiation is claimed.
-/

namespace MeanFixedWidthVoi

open Filter Topology Set intervalIntegral CapIntervalPrecommit

/-- Expected gain under a uniform cap: `E[g(c)]`. -/
noncomputable def avgGain (a0 b0 c1 c2 : ℝ) : ℝ :=
  (1 / (c2 - c1)) * ∫ c in c1..c2, gain a0 b0 c

/-- Two-point expected regret `((x-c1)+ + (x-c2)+) / 2`. -/
noncomputable def regret2 (c1 c2 x : ℝ) : ℝ :=
  (max (x - c1) 0 + max (x - c2) 0) / 2

/-- Two-point objective `g x - w * R2 x`. -/
noncomputable def obj2 (a0 b0 c1 c2 w x : ℝ) : ℝ :=
  gain a0 b0 x - w * regret2 c1 c2 x

section Secant

variable {a0 b0 : ℝ}

/-- Exact secant identity for the gain. -/
theorem gain_sub_eq {x y : ℝ} (hx : (1 : ℝ) - b0 + x ≠ 0)
    (hy : (1 : ℝ) - b0 + y ≠ 0) :
    gain a0 b0 x - gain a0 b0 y =
      (10 + 10 * a0) * (x - y) / ((1 - b0 + y) * (1 - b0 + x)) := by
  unfold gain E
  rw [show (1 : ℝ) - (b0 - x) = 1 - b0 + x by ring,
    show (1 : ℝ) - (b0 - y) = 1 - b0 + y by ring]
  field_simp
  ring

/-- Secant slope from the left is at most `g'(y)`. -/
theorem secant_le (hK : 0 < 10 + 10 * a0) {x y : ℝ}
    (hy : (0 : ℝ) < 1 - b0 + y) (hxy : y ≤ x) :
    gain a0 b0 x - gain a0 b0 y ≤ gp a0 b0 y * (x - y) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hx : (0 : ℝ) < 1 - b0 + x := by linarith
    rw [gain_sub_eq (ne_of_gt hx) (ne_of_gt hy)]
    unfold gp
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left
      (mul_nonneg (le_of_lt hK) (sub_nonneg.mpr hxy)) (pow_pos hy 2)
    nlinarith [mul_le_mul_of_nonneg_right hxy (le_of_lt hy)]

/-- Secant slope to the right is at least `g'(x)`. -/
theorem secant_ge (hK : 0 < 10 + 10 * a0) {x y : ℝ}
    (hy : (0 : ℝ) < 1 - b0 + y) (hxy : y ≤ x) :
    gp a0 b0 x * (x - y) ≤ gain a0 b0 x - gain a0 b0 y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hx : (0 : ℝ) < 1 - b0 + x := by linarith
    rw [gain_sub_eq (ne_of_gt hx) (ne_of_gt hy)]
    unfold gp
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left
      (mul_nonneg (le_of_lt hK) (sub_nonneg.mpr hxy)) (mul_pos hy hx)
    nlinarith [mul_le_mul_of_nonneg_right hxy (le_of_lt hx)]

/-- Tangent bound: `g` lies below its tangent (concavity). -/
theorem tangent_le (hK : 0 < 10 + 10 * a0) {c m : ℝ}
    (hc : (0 : ℝ) < 1 - b0 + c) (hm : (0 : ℝ) < 1 - b0 + m) :
    gain a0 b0 c ≤ gain a0 b0 m + gp a0 b0 m * (c - m) := by
  rcases le_total m c with h | h
  · have := secant_le hK hm h
    linarith
  · have := secant_ge hK hc h
    have h2 : gp a0 b0 m * (m - c) ≤ gain a0 b0 m - gain a0 b0 c := this
    linarith [show gp a0 b0 m * (c - m) = -(gp a0 b0 m * (m - c)) by ring]

end Secant

section JensenClairvoyant

variable {a0 b0 c1 c2 xmax w : ℝ}

theorem gain_intervalIntegrable (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) :
    IntervalIntegrable (gain a0 b0) MeasureTheory.volume c1 c2 := by
  have hcont : ContinuousOn (gain a0 b0) (Set.uIcc c1 c2) := by
    rw [Set.uIcc_of_le (le_of_lt hcc)]
    unfold gain E
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.div continuousOn_const _ _
    · exact (continuous_const.sub
        (continuous_const.sub continuous_id)).continuousOn
    · intro x hx
      have hpos : (0 : ℝ) < 1 - (b0 - x) := by
        have := hx.1; linarith
      exact ne_of_gt hpos
  exact hcont.intervalIntegrable

/-- Jensen: `E[g(c)] ≤ g(m)` for `c` uniform on `[c1, c2]`,
`m = (c1 + c2) / 2`. -/
theorem avgGain_le_gain_mid (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) :
    avgGain a0 b0 c1 c2 ≤ gain a0 b0 ((c1 + c2) / 2) := by
  set m := (c1 + c2) / 2 with hm
  have hmpos : (0 : ℝ) < 1 - b0 + m := by
    rw [hm]; linarith
  have hintT : IntervalIntegrable
      (fun c => gain a0 b0 m + gp a0 b0 m * (c - m))
      MeasureTheory.volume c1 c2 :=
    (intervalIntegrable_const.add
      ((intervalIntegrable_id.sub intervalIntegrable_const).const_mul _))
  have hmono : ∫ c in c1..c2, gain a0 b0 c ≤
      ∫ c in c1..c2, (gain a0 b0 m + gp a0 b0 m * (c - m)) :=
    integral_mono_on (le_of_lt hcc)
      (gain_intervalIntegrable hK hb hc0 hcc hcx hw) hintT
      (fun c hc => tangent_le hK (by
        have := hc.1; linarith) hmpos)
  have hT : ∫ c in c1..c2, (gain a0 b0 m + gp a0 b0 m * (c - m)) =
      (c2 - c1) * gain a0 b0 m := by
    rw [integral_add intervalIntegrable_const
      ((intervalIntegrable_id.sub intervalIntegrable_const).const_mul _),
      integral_const, integral_const_mul,
      integral_sub intervalIntegrable_id intervalIntegrable_const,
      integral_id, integral_const]
    simp only [smul_eq_mul]
    rw [hm]
    field_simp
    ring
  rw [hT] at hmono
  unfold avgGain
  have hpos : (0 : ℝ) < c2 - c1 := by linarith
  calc (1 / (c2 - c1)) * ∫ c in c1..c2, gain a0 b0 c
      ≤ (1 / (c2 - c1)) * ((c2 - c1) * gain a0 b0 m) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = gain a0 b0 m := by field_simp

/-- Closed log form of `E[g(c)]`. -/
theorem avgGain_eq_log (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) :
    avgGain a0 b0 c1 c2 =
      (10 + 10 * a0) / (1 - b0) -
        ((10 + 10 * a0) / (c2 - c1)) *
          Real.log ((1 - b0 + c2) / (1 - b0 + c1)) := by
  have hs1 : (0 : ℝ) < 1 - b0 + c1 := by linarith
  have hs2 : (0 : ℝ) < 1 - b0 + c2 := by linarith
  have hgain : ∀ c : ℝ, gain a0 b0 c =
      (10 + 10 * a0) / (1 - b0) - (10 + 10 * a0) / (1 - b0 + c) := by
    intro c
    unfold gain E
    rw [show (1 : ℝ) - (b0 - c) = 1 - b0 + c by ring]
  have hderiv : ∀ c ∈ Set.uIcc c1 c2,
      HasDerivAt (fun s => (10 + 10 * a0) * Real.log (1 - b0 + s))
        ((10 + 10 * a0) / (1 - b0 + c)) c := by
    intro c hc
    rw [Set.uIcc_of_le (le_of_lt hcc)] at hc
    have hpos : (0 : ℝ) < 1 - b0 + c := by
      have := hc.1; linarith
    have hd : HasDerivAt (fun s : ℝ => (1 : ℝ) - b0 + s) 1 c := by
      convert (hasDerivAt_const c ((1 : ℝ) - b0)).add
        (hasDerivAt_id c) using 1
      · ext t; simp
      · norm_num
    have h := ((Real.hasDerivAt_log (ne_of_gt hpos)).comp c hd).const_mul
      (10 + 10 * a0)
    convert h using 1
    · ext t
      simp [Function.comp_def]
    · simp [div_eq_mul_inv]
  have hintInv : IntervalIntegrable
      (fun c => (10 + 10 * a0) / (1 - b0 + c))
      MeasureTheory.volume c1 c2 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (le_of_lt hcc)]
    apply ContinuousOn.div continuousOn_const _ _
    · exact ((continuous_const.add continuous_id)).continuousOn
    · intro x hx
      have hpos : (0 : ℝ) < 1 - b0 + x := by
        have := hx.1; linarith
      exact ne_of_gt hpos
  have hint : ∫ c in c1..c2, gain a0 b0 c =
      (c2 - c1) * ((10 + 10 * a0) / (1 - b0)) -
        (10 + 10 * a0) * Real.log ((1 - b0 + c2) / (1 - b0 + c1)) := by
    have hcongr : ∫ c in c1..c2, gain a0 b0 c =
        ∫ c in c1..c2, ((10 + 10 * a0) / (1 - b0) -
          (10 + 10 * a0) / (1 - b0 + c)) :=
      integral_congr (fun c _ => hgain c)
    rw [hcongr, integral_sub intervalIntegrable_const hintInv,
      integral_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintInv]
    simp only [smul_eq_mul]
    rw [Real.log_div (ne_of_gt hs2) (ne_of_gt hs1)]
    ring
  unfold avgGain
  rw [hint]
  have hne1 : c2 - c1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hcc)
  have hne2 : (1 : ℝ) - b0 ≠ 0 := by linarith
  field_simp

/-- Pointwise clairvoyant bound: if `w ≥ g'(c1)` then no cut beats
cutting exactly at the realised cap `c ∈ [c1, c2]`. -/
theorem obj_point_le_gain (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (hwge : gp a0 b0 c1 ≤ w)
    {c x : ℝ} (hc : c ∈ Set.Icc c1 c2) (hx : (0 : ℝ) ≤ x) :
    gain a0 b0 x - w * max (x - c) 0 ≤ gain a0 b0 c := by
  rcases le_total x c with h | h
  · have hmax : max (x - c) 0 = 0 := max_eq_right (by linarith)
    rw [hmax]
    simp only [mul_zero, sub_zero]
    exact gain_mono hK hb hx h
  · have hmax : max (x - c) 0 = x - c := max_eq_left (by linarith)
    rw [hmax]
    have hcpos : (0 : ℝ) < 1 - b0 + c := by
      have := hc.1; linarith
    have hsec := secant_le hK hcpos h
    have hgp : gp a0 b0 c ≤ gp a0 b0 c1 := by
      unfold gp
      apply div_le_div_of_nonneg_left (le_of_lt hK)
        (pow_pos (by linarith : (0 : ℝ) < 1 - b0 + c1) 2)
      have h1 : (0 : ℝ) < 1 - b0 + c1 := by linarith
      have h2 : (1 : ℝ) - b0 + c1 ≤ 1 - b0 + c := by
        have := hc.1; linarith
      nlinarith [mul_le_mul h2 h2 (le_of_lt h1) (by linarith)]
    have hw' : gp a0 b0 c ≤ w := le_trans hgp hwge
    nlinarith [mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr h)]

/-- Clairvoyant value at realised cap `c ∈ [c1, c2]` is exactly
`g(c)` when `w ≥ g'(c1)`. -/
theorem clair_eq_gain_of_ge (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (hwge : gp a0 b0 c1 ≤ w)
    {c : ℝ} (hc : c ∈ Set.Icc c1 c2) :
    clair a0 b0 xmax w c = gain a0 b0 c := by
  apply le_antisymm _ _
  · unfold clair
    haveI : Nonempty (Set.Icc (0 : ℝ) xmax) :=
      ⟨⟨0, ⟨le_rfl, by linarith⟩⟩⟩
    apply ciSup_le
    rintro ⟨x, hx⟩
    exact obj_point_le_gain hK hb hc0 hcc hcx hw hwge hc hx.1
  · have h := le_clair hK hb hc0 hcc hcx hw
      (c := c) (x := c) ⟨by have := hc.1; linarith, by have := hc.2; linarith⟩
    simpa using h

/-- Expected clairvoyant value equals `E[g(c)] ≤ g(m)` when
`w ≥ g'(c1)` (Jensen/clairvoyant). -/
theorem avg_clair_eq_avgGain (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (hwge : gp a0 b0 c1 ≤ w) :
    (1 / (c2 - c1)) * ∫ c in c1..c2, clair a0 b0 xmax w c =
      avgGain a0 b0 c1 c2 := by
  unfold avgGain
  congr 1
  apply integral_congr
  intro c hc
  have hc' : c ∈ Set.Icc c1 c2 := by
    rwa [Set.uIcc_of_le (le_of_lt hcc)] at hc
  exact clair_eq_gain_of_ge hK hb hc0 hcc hcx hw hwge hc'

/-- VOI sign, mean-fixed form: every precommit cut is dominated by
the expected clairvoyant value `E[g(c)]` when `w ≥ g'(c1)`. -/
theorem voi_mean_fixed (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (hwge : gp a0 b0 c1 ≤ w)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) xmax) :
    obj a0 b0 c1 c2 w x ≤ avgGain a0 b0 c1 c2 := by
  have hintφ : IntervalIntegrable (fun c => gain a0 b0 x - w * max (x - c) 0)
      MeasureTheory.volume c1 c2 :=
    (continuous_const.sub
      (((continuous_const.sub continuous_id).max
        continuous_const).const_mul w)).intervalIntegrable c1 c2
  have hmono : ∫ c in c1..c2, (gain a0 b0 x - w * max (x - c) 0) ≤
      ∫ c in c1..c2, gain a0 b0 c :=
    integral_mono_on (le_of_lt hcc) hintφ
      (gain_intervalIntegrable hK hb hc0 hcc hcx hw)
      (fun c hc => obj_point_le_gain hK hb hc0 hcc hcx hw hwge hc hx.1)
  have hφ : ∫ c in c1..c2, (gain a0 b0 x - w * max (x - c) 0) =
      (c2 - c1) * obj a0 b0 c1 c2 w x := by
    have hint2 : IntervalIntegrable (fun c => w * max (x - c) 0)
        MeasureTheory.volume c1 c2 :=
      (((continuous_const.sub continuous_id).max
        continuous_const).intervalIntegrable c1 c2).const_mul w
    rw [integral_sub intervalIntegrable_const hint2,
      integral_const, integral_const_mul,
      integral_max_sub hK hb hc0 hcc hcx hw]
    unfold obj
    simp [smul_eq_mul]
    ring
  rw [hφ] at hmono
  unfold avgGain
  have hpos : (0 : ℝ) < c2 - c1 := by linarith
  calc obj a0 b0 c1 c2 w x
      = (1 / (c2 - c1)) * ((c2 - c1) * obj a0 b0 c1 c2 w x) := by
        field_simp
    _ ≤ (1 / (c2 - c1)) * ∫ c in c1..c2, gain a0 b0 c :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/-- VOI equality in the cap regime `w ≤ g'(xmax)` (both optima cap
at `xmax`), mean-fixed restatement of the landed equality. -/
theorem voi_eq_cap (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w)
    (hInt : IntervalIntegrable (clair a0 b0 xmax w)
      MeasureTheory.volume c1 c2)
    (hwle : w ≤ gp a0 b0 xmax) :
    (1 / (c2 - c1)) * ∫ c in c1..c2, clair a0 b0 xmax w c =
      ⨆ x : Set.Icc (0 : ℝ) xmax, obj a0 b0 c1 c2 w x :=
  voi_eq_of_le hK hb hc0 hcc hcx hw hInt hwle

end JensenClairvoyant

section WidthResponse

variable {a0 b0 m w : ℝ}

/-- At the mean, the width-`h` first-order condition holds iff
`w = 2 g'(m)`, independently of `h > 0`. -/
theorem foc_mid_iff {h : ℝ} (hh : h ≠ 0) :
    gp a0 b0 m = w * (m - m + h / 2) / h ↔ w = 2 * gp a0 b0 m := by
  constructor
  · intro h1
    have : gp a0 b0 m = w / 2 := by
      rw [h1]; field_simp; ring
    linarith
  · intro h1
    rw [h1]; field_simp; ring

/-- Width response: a differentiable interior branch `xs h`
satisfying `g'(xs h) = w (xs h - m + h/2) / h` near `h₀ > 0` has
`dx*/dh` of the same sign as `x* - m`, with the exact formula. -/
theorem width_deriv_sign {xs : ℝ → ℝ} {h₀ : ℝ}
    (hK : 0 < 10 + 10 * a0) (hw : 0 < w) (hh : 0 < h₀)
    (hpos : (0 : ℝ) < 1 - b0 + xs h₀)
    (hdiff : DifferentiableAt ℝ xs h₀)
    (hident : ∀ᶠ h in 𝓝 h₀,
      gp a0 b0 (xs h) = w * (xs h - m + h / 2) / h) :
    deriv xs h₀ =
        w * (xs h₀ - m) /
          (h₀ ^ 2 * (w / h₀ -
            (-2 * (10 + 10 * a0) / (1 - b0 + xs h₀) ^ 3))) ∧
    (0 < deriv xs h₀ ↔ m < xs h₀) ∧
    (deriv xs h₀ < 0 ↔ xs h₀ < m) ∧
    (deriv xs h₀ = 0 ↔ xs h₀ = m) := by
  set D := deriv xs h₀ with hD
  set G := -2 * (10 + 10 * a0) / (1 - b0 + xs h₀) ^ 3 with hG
  have hGneg : G < 0 := by
    rw [hG]
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos hpos 3)
  have hleft : deriv (fun h => gp a0 b0 (xs h)) h₀ = G * D := by
    have hcomp := (hasDerivAt_gp (a0 := a0) (b0 := b0)
      (x := xs h₀) (ne_of_gt hpos)).comp h₀ hdiff.hasDerivAt
    exact hcomp.deriv
  have hright : deriv (fun h => w * (xs h - m + h / 2) / h) h₀ =
      w * (D * h₀ - (xs h₀ - m)) / h₀ ^ 2 := by
    have hnum : HasDerivAt (fun h => w * (xs h - m + h / 2))
        (w * (D + 1 / 2)) h₀ := by
      have h1 : HasDerivAt (fun h => xs h - m + h / 2) (D + 1 / 2) h₀ := by
        have h2 := (hdiff.hasDerivAt.sub_const m).add
          ((hasDerivAt_id h₀).div_const 2)
        convert h2 using 1
        ext t
        simp only [Pi.add_apply, Pi.sub_apply, id_eq]
      exact h1.const_mul w
    have hder := hnum.div (hasDerivAt_id h₀) (ne_of_gt hh)
    have hfun : (fun h => w * (xs h - m + h / 2) / h) =
        (fun h => w * (xs h - m + h / 2)) / id := by
      ext h
      simp [Pi.div_apply]
    rw [hfun, hder.deriv]
    simp only [id_eq]
    have hfoc : gp a0 b0 (xs h₀) = w * (xs h₀ - m + h₀ / 2) / h₀ :=
      hident.self_of_nhds
    field_simp
    nlinarith [hfoc]
  have heq : G * D = w * (D * h₀ - (xs h₀ - m)) / h₀ ^ 2 := by
    have hdeq := Filter.EventuallyEq.deriv_eq hident
    rw [hleft, hright] at hdeq
    exact hdeq
  have hwh : (0 : ℝ) < w / h₀ := div_pos hw hh
  have hden : (0 : ℝ) < h₀ ^ 2 * (w / h₀ - G) :=
    mul_pos (pow_pos hh 2) (by linarith)
  have hD_eq : D = w * (xs h₀ - m) / (h₀ ^ 2 * (w / h₀ - G)) := by
    rw [eq_div_iff (ne_of_gt hden)]
    have heq2 : G * D * h₀ ^ 2 = w * (D * h₀ - (xs h₀ - m)) := by
      rw [heq]; field_simp
    have h3 : D * (h₀ ^ 2 * (w / h₀ - G)) =
        w * D * h₀ - G * D * h₀ ^ 2 := by
      field_simp
    rw [h3, heq2]
    ring
  refine ⟨hD_eq, ?_, ?_, ?_⟩
  · rw [hD_eq]
    constructor
    · intro hpos'
      have : 0 < w * (xs h₀ - m) :=
        (div_pos_iff_of_pos_right hden).mp hpos'
      nlinarith [mul_pos hw (show (0:ℝ) < xs h₀ - m from by
        by_contra hc
        push Not at hc
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw)
          (by linarith : xs h₀ - m ≤ 0)])]
    · intro hlt
      apply div_pos _ hden
      exact mul_pos hw (by linarith)
  · rw [hD_eq]
    constructor
    · intro hneg
      have : w * (xs h₀ - m) < 0 := by
        by_contra hc
        push Not at hc
        exact not_lt.mpr (div_nonneg hc (le_of_lt hden)) hneg
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (le_of_lt hw)
        (by linarith : (0:ℝ) ≤ xs h₀ - m)]
    · intro hlt
      apply div_neg_of_neg_of_pos _ hden
      exact mul_neg_of_pos_of_neg hw (by linarith)
  · rw [hD_eq, div_eq_zero_iff]
    constructor
    · rintro (h1 | h1)
      · have : xs h₀ - m = 0 := by
          by_contra hc
          exact (mul_ne_zero (ne_of_gt hw) hc) h1
        linarith
      · exact absurd h1 (ne_of_gt hden)
    · intro h1
      left
      rw [h1]
      simp

end WidthResponse

section TwoPoint

variable {a0 b0 c1 c2 xmax w : ℝ}

/-- Chord bound for the convex shortfall `c ↦ (x-c)+`. -/
theorem chord_bound (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) {x c : ℝ} (hc : c ∈ Set.Icc c1 c2) :
    max (x - c) 0 ≤
      ((c2 - c) * max (x - c1) 0 + (c - c1) * max (x - c2) 0) /
        (c2 - c1) := by
  have hpos : (0 : ℝ) < c2 - c1 := by linarith
  rw [le_div_iff₀ hpos]
  have hA : (0 : ℝ) ≤ max (x - c1) 0 := le_max_right _ _
  have hB : (0 : ℝ) ≤ max (x - c2) 0 := le_max_right _ _
  have hc1 : (0 : ℝ) ≤ c2 - c := by have := hc.2; linarith
  have hc2 : (0 : ℝ) ≤ c - c1 := by have := hc.1; linarith
  rcases le_total x c with hx | hx
  · rw [max_eq_right (by linarith : x - c ≤ 0)]
    have : (0 : ℝ) ≤ (c2 - c) * max (x - c1) 0 +
        (c - c1) * max (x - c2) 0 :=
      add_nonneg (mul_nonneg hc1 hA) (mul_nonneg hc2 hB)
    nlinarith
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ x - c),
      max_eq_left (by have := hc.1; linarith : (0 : ℝ) ≤ x - c1)]
    rcases le_total x c2 with hx2 | hx2
    · rw [max_eq_right (by linarith : x - c2 ≤ 0)]
      nlinarith [mul_nonneg hc1 (show (0:ℝ) ≤ x - c from by linarith),
        mul_nonneg hc2 (show (0:ℝ) ≤ c2 - x from by linarith)]
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ x - c2)]
      have heq : (x - c) * (c2 - c1) =
          (c2 - c) * (x - c1) + (c - c1) * (x - c2) := by ring
      linarith

/-- Two-point regret dominates uniform regret at fixed mean/support:
`R_unif(x) ≤ R2(x)`. -/
theorem regret_le_regret2 (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (x : ℝ) :
    regret c1 c2 x ≤ regret2 c1 c2 x := by
  have hpos : (0 : ℝ) < c2 - c1 := by linarith
  have hintφ : IntervalIntegrable (fun c => max (x - c) 0)
      MeasureTheory.volume c1 c2 :=
    ((continuous_const.sub continuous_id).max
      continuous_const).intervalIntegrable c1 c2
  have hintChord : IntervalIntegrable
      (fun c => ((c2 - c) * max (x - c1) 0 +
        (c - c1) * max (x - c2) 0) / (c2 - c1))
      MeasureTheory.volume c1 c2 := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have hmono : ∫ c in c1..c2, max (x - c) 0 ≤
      ∫ c in c1..c2, ((c2 - c) * max (x - c1) 0 +
        (c - c1) * max (x - c2) 0) / (c2 - c1) :=
    integral_mono_on (le_of_lt hcc) hintφ hintChord
      (fun c hc => chord_bound hK hb hc0 hcc hcx hw hc)
  have hChord : ∫ c in c1..c2, ((c2 - c) * max (x - c1) 0 +
        (c - c1) * max (x - c2) 0) / (c2 - c1) =
      (c2 - c1) * regret2 c1 c2 x := by
    have h1 : ∫ c in c1..c2, (c2 - c) = (c2 - c1) ^ 2 / 2 := by
      rw [integral_sub intervalIntegrable_const intervalIntegrable_id,
        integral_const, integral_id]
      simp only [smul_eq_mul]
      ring
    have h2 : ∫ c in c1..c2, (c - c1) = (c2 - c1) ^ 2 / 2 := by
      rw [integral_sub intervalIntegrable_id intervalIntegrable_const,
        integral_id, integral_const]
      simp only [smul_eq_mul]
      ring
    have hint1 : IntervalIntegrable (fun c => (c2 - c) * max (x - c1) 0)
        MeasureTheory.volume c1 c2 :=
      (by fun_prop : Continuous fun c => (c2 - c) * max (x - c1) 0).intervalIntegrable c1 c2
    have hint2 : IntervalIntegrable (fun c => (c - c1) * max (x - c2) 0)
        MeasureTheory.volume c1 c2 :=
      (by fun_prop : Continuous fun c => (c - c1) * max (x - c2) 0).intervalIntegrable c1 c2
    rw [integral_div, integral_add hint1 hint2,
      integral_mul_const, integral_mul_const, h1, h2]
    unfold regret2
    field_simp
  rw [hChord, integral_max_sub hK hb hc0 hcc hcx hw] at hmono
  exact le_of_mul_le_mul_left hmono hpos

theorem regret2_c1 (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) : regret2 c1 c2 c1 = 0 := by
  unfold regret2
  rw [max_eq_right (by linarith : c1 - c2 ≤ 0)]
  simp

theorem regret2_c2 (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) : regret2 c1 c2 c2 = (c2 - c1) / 2 := by
  unfold regret2
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ c2 - c1)]
  simp

theorem regret2_nonneg (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (x : ℝ) : 0 ≤ regret2 c1 c2 x := by
  unfold regret2
  positivity

/-- Kink optimality at `c1`: if `g'(c1) ≤ w/2` then `c1` maximises
the two-point objective on `[0, xmax]`. -/
theorem kink_c1_isMaxOn (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (hgp : gp a0 b0 c1 ≤ w / 2) :
    IsMaxOn (obj2 a0 b0 c1 c2 w) (Set.Icc 0 xmax) c1 := by
  intro x hx
  show obj2 a0 b0 c1 c2 w x ≤ obj2 a0 b0 c1 c2 w c1
  unfold obj2
  rw [regret2_c1 hK hb hc0 hcc hcx hw]
  simp only [mul_zero, sub_zero]
  rcases le_total x c1 with h | h
  · have hg := gain_mono hK hb hx.1 h
    have hr := regret2_nonneg hK hb hc0 hcc hcx hw x
    nlinarith [mul_nonneg (le_of_lt hw) hr]
  · have hcpos : (0 : ℝ) < 1 - b0 + c1 := by linarith
    have hsec := secant_le hK hcpos h
    have hr : (x - c1) / 2 ≤ regret2 c1 c2 x := by
      unfold regret2
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ x - c1)]
      have hB : (0 : ℝ) ≤ max (x - c2) 0 := le_max_right _ _
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hgp (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hr (le_of_lt hw)]

/-- Kink optimality at `c2`: if `w/2 ≤ g'(c2) ≤ w` then `c2`
maximises the two-point objective on `[0, xmax]`. -/
theorem kink_c2_isMaxOn (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
    (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (hgp1 : w / 2 ≤ gp a0 b0 c2)
    (hgp2 : gp a0 b0 c2 ≤ w) :
    IsMaxOn (obj2 a0 b0 c1 c2 w) (Set.Icc 0 xmax) c2 := by
  intro x hx
  show obj2 a0 b0 c1 c2 w x ≤ obj2 a0 b0 c1 c2 w c2
  unfold obj2
  rw [regret2_c2 hK hb hc0 hcc hcx hw]
  rcases le_total x c2 with h | h
  · have hxpos : (0 : ℝ) < 1 - b0 + x := by
      have := hx.1; linarith
    have hsec := secant_ge hK hxpos h
    have hr : regret2 c1 c2 c2 - regret2 c1 c2 x ≤ (c2 - x) / 2 := by
      rw [regret2_c2 hK hb hc0 hcc hcx hw]
      unfold regret2
      rw [max_eq_right (by linarith : x - c2 ≤ 0)]
      rcases le_total x c1 with hx1 | hx1
      · rw [max_eq_right (by linarith : x - c1 ≤ 0)]
        simp
        linarith
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ x - c1)]
        linarith
    have hrw : w * regret2 c1 c2 c2 - w * regret2 c1 c2 x ≤
        w * ((c2 - x) / 2) := by
      have := mul_le_mul_of_nonneg_left hr (le_of_lt hw)
      nlinarith [this]
    have hrc : regret2 c1 c2 c2 = (c2 - c1) / 2 :=
      regret2_c2 hK hb hc0 hcc hcx hw
    nlinarith [mul_le_mul_of_nonneg_right hgp1 (sub_nonneg.mpr h), hsec, hrw, hrc]
  · have hcpos : (0 : ℝ) < 1 - b0 + c2 := by linarith
    have hsec := secant_le hK hcpos h
    have hr : regret2 c1 c2 x - (c2 - c1) / 2 = x - c2 := by
      unfold regret2
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ x - c1),
        max_eq_left (by linarith : (0 : ℝ) ≤ x - c2)]
      ring
    nlinarith [mul_le_mul_of_nonneg_right hgp2 (sub_nonneg.mpr h)]

end TwoPoint

/-- Numeric instance: threshold `2 g'(m) = 8188920000000/146931922489
≈ 55.732749` at `a0 = 0.637784`, `b0 = 0.288366`, `m = 0.055`. -/
theorem threshold_instance :
    2 * gp (637784 / 1000000) (288366 / 1000000) (55 / 1000) =
      8188920000000 / 146931922489 ∧
    (55.732749 : ℝ) < 8188920000000 / 146931922489 ∧
    (8188920000000 : ℝ) / 146931922489 < 55.732750 := by
  refine ⟨by norm_num [gp], by norm_num, by norm_num⟩

#print axioms avgGain_le_gain_mid
#print axioms avgGain_eq_log
#print axioms clair_eq_gain_of_ge
#print axioms voi_mean_fixed
#print axioms width_deriv_sign
#print axioms regret_le_regret2
#print axioms kink_c1_isMaxOn
#print axioms kink_c2_isMaxOn

end MeanFixedWidthVoi
