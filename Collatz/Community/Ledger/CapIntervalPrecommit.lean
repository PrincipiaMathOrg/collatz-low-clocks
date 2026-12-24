import Mathlib

/-!
Cap-interval precommit thresholds, floor pass-through, and VOI sign
(thinking-g, abstract reals only).

`E a b = (10 + 10a) / (1 - b)`, gain `g x = E a0 b0 - E a0 (b0 - x)`,
cap interval `[c1, c2]`, `h = c2 - c1 > 0`, regret
`R x = E_c[(x - c)+]` for `c` uniform on `[c1, c2]`, i.e. `0` below `c1`,
`(x - c1)^2 / (2h)` on `[c1, c2]`, `x - (c1 + c2)/2` above `c2`
(`regret_eq` below; the max-square form is used as the definition).

Explicit hypotheses where the delegated statement needs them:
`0 < 10 + 10 * a0` (else `g'` is not decreasing), `0 ≤ c1 < c2 ≤ xmax ≤ b0 < 1`,
`0 < w`.  The floor pass-through is stated for a differentiable interior
maximiser branch `xs` satisfying the first-order identity near `c1`
(existence/differentiability of the branch is a hypothesis, not proved).
The VOI inequality takes interval-integrability of the clairvoyant value
as an explicit hypothesis.  No census identification, no persistence,
no instantiation is claimed.
-/

namespace CapIntervalPrecommit

open Filter Topology Set intervalIntegral

/-- Abstract frontier function. -/
noncomputable def E (a b : ℝ) : ℝ := (10 + 10 * a) / (1 - b)

/-- Gain from a db precommit cut `x`. -/
noncomputable def gain (a0 b0 x : ℝ) : ℝ := E a0 b0 - E a0 (b0 - x)

/-- Marginal gain `g'(x)`. -/
noncomputable def gp (a0 b0 x : ℝ) : ℝ := (10 + 10 * a0) / (1 - b0 + x) ^ 2

/-- Expected regret `E_c[(x-c)+]`, `c` uniform on `[c1,c2]`, in
max-square form. -/
noncomputable def regret (c1 c2 x : ℝ) : ℝ :=
  ((max (x - c1) 0) ^ 2 - (max (x - c2) 0) ^ 2) / (2 * (c2 - c1))

/-- Regret slope `R'(x)`, clamped linear. -/
noncomputable def r (c1 c2 x : ℝ) : ℝ :=
  (max (x - c1) 0 - max (x - c2) 0) / (c2 - c1)

/-- Objective `g x - w * R x`. -/
noncomputable def obj (a0 b0 c1 c2 w x : ℝ) : ℝ :=
  gain a0 b0 x - w * regret c1 c2 x

/-- Clairvoyant value at realised cap `c`: sup over cuts in `[0,xmax]`. -/
noncomputable def clair (a0 b0 xmax w c : ℝ) : ℝ :=
  ⨆ x : Set.Icc (0 : ℝ) xmax, gain a0 b0 x - w * max ((x : ℝ) - c) 0

section Basic

variable {a0 b0 c1 c2 xmax w : ℝ}

/-- Piecewise form of the regret. -/
theorem regret_eq (hcc : c1 < c2) (x : ℝ) :
    regret c1 c2 x =
      if x ≤ c1 then 0
      else if x ≤ c2 then (x - c1) ^ 2 / (2 * (c2 - c1))
      else x - (c1 + c2) / 2 := by
  unfold regret
  by_cases h1 : x ≤ c1
  · rw [if_pos h1, max_eq_right (by linarith), max_eq_right (by linarith)]
    norm_num
  · rw [if_neg h1, max_eq_left (by linarith)]
    by_cases h2 : x ≤ c2
    · rw [if_pos h2, max_eq_right (by linarith)]
      norm_num
    · rw [if_neg h2, max_eq_left (by linarith)]
      field_simp
      ring

/-- Piecewise form of the regret slope. -/
theorem r_eq (hcc : c1 < c2) (x : ℝ) :
    r c1 c2 x =
      if x ≤ c1 then 0
      else if x ≤ c2 then (x - c1) / (c2 - c1)
      else 1 := by
  unfold r
  by_cases h1 : x ≤ c1
  · rw [if_pos h1, max_eq_right (by linarith), max_eq_right (by linarith)]
    norm_num
  · rw [if_neg h1, max_eq_left (by linarith)]
    by_cases h2 : x ≤ c2
    · rw [if_pos h2, max_eq_right (by linarith)]
      norm_num
    · rw [if_neg h2, max_eq_left (by linarith)]
      field_simp
      ring

theorem r_num_eq (hcc : c1 < c2) (x : ℝ) :
    max (x - c1) 0 - max (x - c2) 0 = max (min (x - c1) (c2 - c1)) 0 := by
  by_cases h1 : x ≤ c1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by simp [min_le_iff]; left; linarith)]
    norm_num
  · rw [max_eq_left (by linarith)]
    by_cases h2 : x ≤ c2
    · rw [max_eq_right (by linarith), min_eq_left (by linarith),
        max_eq_left (by linarith)]
      norm_num
    · rw [max_eq_left (by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith)]
      ring

theorem r_nonneg (hcc : c1 < c2) (x : ℝ) : 0 ≤ r c1 c2 x := by
  unfold r
  rw [r_num_eq hcc]
  exact div_nonneg (le_max_right _ _) (by linarith)

theorem r_le_one (hcc : c1 < c2) (x : ℝ) : r c1 c2 x ≤ 1 := by
  unfold r
  rw [r_num_eq hcc, div_le_one (by linarith)]
  exact max_le (min_le_right _ _) (by linarith)

theorem r_mono (hcc : c1 < c2) : Monotone (r c1 c2) := by
  intro x y hxy
  unfold r
  rw [r_num_eq hcc, r_num_eq hcc]
  gcongr

theorem r_of_ge (hcc : c1 < c2) {x : ℝ} (hx : c2 ≤ x) : r c1 c2 x = 1 := by
  rw [r_eq hcc]
  by_cases h : x ≤ c1
  · linarith
  · rw [if_neg h]
    by_cases h2 : x ≤ c2
    · have : x = c2 := le_antisymm h2 hx
      subst this
      rw [if_pos le_rfl]
      field_simp
    · rw [if_neg h2]

theorem r_of_mem (hcc : c1 < c2) {x : ℝ} (h1 : c1 < x) (h2 : x ≤ c2) :
    r c1 c2 x = (x - c1) / (c2 - c1) := by
  rw [r_eq hcc, if_neg (by linarith), if_pos h2]

theorem r_of_le (hcc : c1 < c2) {x : ℝ} (hx : x ≤ c1) : r c1 c2 x = 0 := by
  rw [r_eq hcc, if_pos hx]

/-- Derivative of `(max (t-a) 0)^2`. -/
theorem hasDerivAt_sq_max_sub (a x : ℝ) :
    HasDerivAt (fun t => (max (t - a) 0) ^ 2) (2 * max (x - a) 0) x := by
  rcases lt_trichotomy x a with h | h | h
  · have hev : (fun t => (max (t - a) 0) ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with t ht
      have ht' : t < a := ht
      rw [max_eq_right (by linarith : t - a ≤ 0)]
      norm_num
    rw [max_eq_right (by linarith : x - a ≤ 0)]
    norm_num only [mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · subst h
    rw [max_eq_right (by norm_num : x - x ≤ 0)]
    norm_num only [mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (a := fun t : ℝ => ‖t - x‖) ?_ ?_
    · intro t
      by_cases hta : t = x
      · subst hta
        simp [slope_def_field]
      · have hfa : (max (x - x) 0) ^ 2 = 0 := by norm_num
        rw [slope_def_field, hfa, sub_zero, norm_div, norm_pow]
        have h1 : ‖max (t - x) 0‖ ≤ ‖t - x‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          rcases le_total (t - x) 0 with hle | hle
          · rw [max_eq_right hle]
            simp [abs_nonneg]
          · rw [max_eq_left hle]
        have h2 : ‖t - x‖ ≠ 0 := by
          rw [ne_eq, norm_eq_zero, sub_eq_zero]
          exact hta
        calc ‖max (t - x) 0‖ ^ 2 / ‖t - x‖
            ≤ ‖t - x‖ ^ 2 / ‖t - x‖ := by
              gcongr
          _ = ‖t - x‖ := by field_simp
    · have hlim : Tendsto (fun t => |t - x|) (𝓝 x) (𝓝 0) := by
        have hc : Continuous fun t : ℝ => |t - x| :=
          continuous_abs.comp (continuous_id.sub continuous_const)
        simpa using hc.tendsto x
      simpa only [Real.norm_eq_abs] using
        tendsto_nhdsWithin_of_tendsto_nhds hlim
  · have hev : (fun t => (max (t - a) 0) ^ 2) =ᶠ[𝓝 x] fun t => (t - a) ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      have ht' : a < t := ht
      rw [max_eq_left (by linarith : (0:ℝ) ≤ t - a)]
    have hd : HasDerivAt (fun t => (t - a) ^ 2) (2 * (x - a)) x := by
      have hpow := ((hasDerivAt_id x).sub_const a).pow 2
      convert hpow using 1
      · ext t; simp
      · norm_num
    rw [max_eq_left (by linarith : (0:ℝ) ≤ x - a)]
    exact hd.congr_of_eventuallyEq hev

/-- Derivative of `(max (x-t) 0)^2` in `t`. -/
theorem hasDerivAt_sq_max_sub' (x t : ℝ) :
    HasDerivAt (fun s => (max (x - s) 0) ^ 2) (-2 * max (x - t) 0) t := by
  have hcomp := (hasDerivAt_sq_max_sub (a := 0) (x := x - t)).comp t
    ((hasDerivAt_const t x).sub (hasDerivAt_id t))
  convert hcomp using 1
  · ext s
    simp
  · simp

theorem hasDerivAt_gain {x : ℝ} (hx : (1 : ℝ) - b0 + x ≠ 0) :
    HasDerivAt (gain a0 b0) (gp a0 b0 x) x := by
  unfold gain E gp
  have h1 : HasDerivAt (fun t => (10 + 10 * a0) / (1 - (b0 - t)))
      (-(10 + 10 * a0) / (1 - b0 + x) ^ 2) x := by
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) - (b0 - t)) 1 x := by
      convert ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_const x b0).sub (hasDerivAt_id x))) using 1
      · ext t; simp
      · norm_num
    have := (hasDerivAt_const x (10 + 10 * a0)).div hd (fun h => hx (by linarith))
    convert this using 1
    have hne : (1:ℝ) - (b0 - x) ≠ 0 := fun h => hx (by linarith)
    field_simp [hne, hx]
    ring
  have := (hasDerivAt_const x ((10 + 10 * a0) / (1 - b0))).sub h1
  convert this using 1
  ring

theorem hasDerivAt_gp {x : ℝ} (hx : (1 : ℝ) - b0 + x ≠ 0) :
    HasDerivAt (gp a0 b0) (-2 * (10 + 10 * a0) / (1 - b0 + x) ^ 3) x := by
  unfold gp
  have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) - b0 + t) 1 x := by
    convert (hasDerivAt_const x ((1 : ℝ) - b0)).add (hasDerivAt_id x) using 1
    · ext t; simp
    · norm_num
  have := (hasDerivAt_const x (10 + 10 * a0)).div (hd.pow 2) (by
    simp [hx])
  convert this using 1
  simp only [Pi.div_apply, Pi.pow_apply, Pi.add_apply, id_eq]
  field_simp [hx]
  ring

theorem hasDerivAt_regret (hcc : c1 < c2) (x : ℝ) :
    HasDerivAt (regret c1 c2) (r c1 c2 x) x := by
  unfold regret r
  have h := ((hasDerivAt_sq_max_sub c1 x).sub
    (hasDerivAt_sq_max_sub c2 x)).div_const (2 * (c2 - c1))
  convert h using 1
  field_simp

theorem hasDerivAt_obj (hcc : c1 < c2) {x : ℝ} (hx : (1 : ℝ) - b0 + x ≠ 0) :
    HasDerivAt (obj a0 b0 c1 c2 w) (gp a0 b0 x - w * r c1 c2 x) x :=
  (hasDerivAt_gain hx).sub ((hasDerivAt_regret hcc x).const_mul w)

theorem deriv_obj (hcc : c1 < c2) {x : ℝ} (hx : (1 : ℝ) - b0 + x ≠ 0) :
    deriv (obj a0 b0 c1 c2 w) x = gp a0 b0 x - w * r c1 c2 x :=
  (hasDerivAt_obj hcc hx).deriv

theorem gp_pos (hK : 0 < 10 + 10 * a0) {x : ℝ} (hx : (1 : ℝ) - b0 + x ≠ 0) :
    0 < gp a0 b0 x := by
  unfold gp
  exact div_pos hK (lt_of_le_of_ne (sq_nonneg _)
    (Ne.symm (pow_ne_zero 2 hx)))

theorem gp_strictAntiOn (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) :
    StrictAntiOn (gp a0 b0) (Set.Icc 0 xmax) := by
  intro x hx y hy hxy
  have hdx : (0:ℝ) < 1 - b0 + x := by have := hx.1; linarith
  unfold gp
  apply div_lt_div_of_pos_left hK (pow_pos hdx 2)
  gcongr

/-- Slope bound: marginal gain over `[x,y]` exceeds `g'(y)`. -/
theorem gain_slope_gt (hK : 0 < 10 + 10 * a0) (hb : b0 < 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    gp a0 b0 y * (y - x) < gain a0 b0 y - gain a0 b0 x := by
  have hdx : (0:ℝ) < 1 - b0 + x := by linarith
  have hdy : (0:ℝ) < 1 - b0 + y := by linarith
  have hid : gain a0 b0 y - gain a0 b0 x =
      (10 + 10 * a0) * (y - x) / ((1 - b0 + x) * (1 - b0 + y)) := by
    unfold gain E
    rw [show (1:ℝ) - (b0 - y) = 1 - b0 + y by ring,
      show (1:ℝ) - (b0 - x) = 1 - b0 + x by ring]
    field_simp
    ring
  rw [hid]
  unfold gp
  rw [div_mul_eq_mul_div]
  apply div_lt_div_of_pos_left (mul_pos hK (sub_pos.mpr hxy)) (mul_pos hdx hdy)
  nlinarith [mul_lt_mul_of_pos_right (show (1:ℝ) - b0 + x < 1 - b0 + y by linarith) hdy]

theorem gain_mono (hK : 0 < 10 + 10 * a0) (hb : b0 < 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gain a0 b0 x ≤ gain a0 b0 y := by
  rcases eq_or_lt_of_le hxy with rfl | h
  · exact le_rfl
  · have := gain_slope_gt hK hb hx h
    have hgp : 0 < gp a0 b0 y :=
      gp_pos hK (ne_of_gt (by linarith : (0:ℝ) < 1 - b0 + y))
    nlinarith [mul_pos hgp (sub_pos.mpr h)]

theorem continuous_regret (hcc : c1 < c2) : Continuous (regret c1 c2) := by
  unfold regret
  fun_prop

theorem continuousOn_obj (hcc : c1 < c2) (hb : b0 < 1) :
    ContinuousOn (obj a0 b0 c1 c2 w) (Set.Icc 0 xmax) := by
  apply ContinuousOn.sub _ ((continuous_regret hcc).continuousOn.const_mul w)
  unfold gain E
  apply ContinuousOn.sub continuousOn_const
  apply ContinuousOn.div continuousOn_const _ _
  · exact (continuous_const.sub
      (continuous_const.sub continuous_id)).continuousOn
  · intro x hx
    have hpos : (0:ℝ) < 1 - (b0 - x) := by
      have := hx.1; linarith
    exact ne_of_gt hpos

/-- Right-slope existence: positive derivative gives a larger value nearby. -/
theorem exists_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, x < y ∧ y < x + ε ∧ f x < f y := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp
    (hf.hasDerivWithinAt (s := Set.Ioi x))
  have hdiff : Set.Ioi x \ {x} = Set.Ioi x := by
    ext y; simp [and_comm]
  rw [hdiff] at h
  have hev : ∀ᶠ y in 𝓝[Set.Ioi x] x, d / 2 < slope f x y :=
    h.eventually (Ioi_mem_nhds (by linarith))
  have hclose : ∀ᶠ y in 𝓝[Set.Ioi x] x, y < x + ε :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨y, ⟨hy, hys⟩, hyc⟩ := ((hev.and self_mem_nhdsWithin).and hclose).exists
  refine ⟨y, hys, hyc, ?_⟩
  rw [slope_def_field] at hy
  have hdiv : (0:ℝ) < (f y - f x) / (y - x) := by linarith
  have hprod := mul_pos hdiv (sub_pos.mpr hys)
  rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hys))] at hprod
  linarith

/-- Left-slope existence: negative derivative gives a larger value to the left. -/
theorem exists_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hd : d < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, x - ε < y ∧ y < x ∧ f x < f y := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp
    (hf.hasDerivWithinAt (s := Set.Iio x))
  have hdiff : Set.Iio x \ {x} = Set.Iio x := by
    ext y; simp [and_comm]
  rw [hdiff] at h
  have hev : ∀ᶠ y in 𝓝[Set.Iio x] x, slope f x y < d / 2 :=
    h.eventually (Iio_mem_nhds (by linarith))
  have hclose : ∀ᶠ y in 𝓝[Set.Iio x] x, x - ε < y :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  obtain ⟨y, ⟨hy, hys⟩, hyc⟩ := ((hev.and self_mem_nhdsWithin).and hclose).exists
  refine ⟨y, hyc, hys, ?_⟩
  rw [slope_def_field] at hy
  have hdiv : (f y - f x) / (y - x) < 0 := by linarith
  have hprod := mul_pos_of_neg_of_neg hdiv (sub_neg.mpr hys)
  rw [div_mul_cancel₀ _ (ne_of_lt (sub_neg.mpr hys))] at hprod
  linarith

end Basic

section Maximiser

variable {a0 b0 c1 c2 xmax w : ℝ}
variable (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
  (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w)

theorem xmax_nonneg (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) : 0 ≤ xmax := by linarith

theorem denom_ne (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) {x : ℝ} (hx : 0 ≤ x) : (1 : ℝ) - b0 + x ≠ 0 := by
  have : (0:ℝ) < 1 - b0 + x := by linarith
  exact ne_of_gt this

/-- (1a) `xmax` is the maximiser iff `w ≤ g'(xmax)`, independent of `[c1,c2]`
(beyond `c2 ≤ xmax`). -/
theorem isMaxOn_xmax_iff (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) :
    IsMaxOn (obj a0 b0 c1 c2 w) (Set.Icc 0 xmax) xmax ↔ w ≤ gp a0 b0 xmax := by
  constructor
  · intro hmax
    by_contra hlt
    push_neg at hlt
    have hderiv : HasDerivAt (obj a0 b0 c1 c2 w) (gp a0 b0 xmax - w) xmax := by
      have h := hasDerivAt_obj (a0 := a0) (b0 := b0) (c1 := c1) (c2 := c2)
        (w := w) hcc (denom_ne hK hb hc0 hcc hcx hw (xmax_nonneg hK hb hc0 hcc hcx hw))
      rwa [r_of_ge hcc hcx, mul_one] at h
    obtain ⟨y, hy0, hyx, hyf⟩ := exists_lt_of_hasDerivAt_neg hderiv
      (by linarith) (show (0:ℝ) < xmax by
        have := xmax_nonneg hK hb hc0 hcc hcx hw; linarith)
    have hymem : y ∈ Set.Icc (0:ℝ) xmax := ⟨by linarith, le_of_lt hyx⟩
    exact absurd (hmax hymem) (not_le.mpr hyf)
  · intro hwle
    have hmono : StrictMonoOn (obj a0 b0 c1 c2 w) (Set.Icc 0 xmax) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 xmax)
        (continuousOn_obj (xmax := xmax) hcc hb)
      intro x hx
      rw [interior_Icc] at hx
      rw [deriv_obj hcc (denom_ne hK hb hc0 hcc hcx hw (le_of_lt hx.1))]
      have hgp : gp a0 b0 xmax < gp a0 b0 x :=
        gp_strictAntiOn hK hb ⟨le_of_lt hx.1, le_of_lt hx.2⟩
          ⟨xmax_nonneg hK hb hc0 hcc hcx hw, le_rfl⟩ hx.2
      have hr := r_le_one hcc x
      nlinarith [mul_le_mul_of_nonneg_left hr (le_of_lt hw)]
    intro y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · show obj a0 b0 c1 c2 w y ≤ obj a0 b0 c1 c2 w y
      exact le_rfl
    · exact le_of_lt (hmono hy ⟨xmax_nonneg hK hb hc0 hcc hcx hw, le_rfl⟩ hlt)

/-- Existence of a maximiser on `[0,xmax]`. -/
theorem exists_isMaxOn (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) :
    ∃ x ∈ Set.Icc (0:ℝ) xmax, IsMaxOn (obj a0 b0 c1 c2 w) (Set.Icc 0 xmax) x :=
  isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, xmax_nonneg hK hb hc0 hcc hcx hw⟩⟩
    (continuousOn_obj (xmax := xmax) hcc hb)

/-- (1b) Some maximiser is `≥ c2` iff `w ≤ g'(c2)`. -/
theorem exists_isMaxOn_ge_c2_iff (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) :
    (∃ x ∈ Set.Icc (0:ℝ) xmax,
      IsMaxOn (obj a0 b0 c1 c2 w) (Set.Icc 0 xmax) x ∧ c2 ≤ x) ↔
      w ≤ gp a0 b0 c2 := by
  constructor
  · rintro ⟨x, hxmem, hmax, hxc2⟩
    by_contra hlt
    push_neg at hlt
    -- derivative at c2 negative: nearby left point beats c2, and c2 beats x
    have hderiv : HasDerivAt (obj a0 b0 c1 c2 w) (gp a0 b0 c2 - w) c2 := by
      have h := hasDerivAt_obj (a0 := a0) (b0 := b0) (c1 := c1) (c2 := c2)
        (w := w) hcc (denom_ne hK hb hc0 hcc hcx hw (x := c2) (by linarith))
      rwa [r_of_ge hcc le_rfl, mul_one] at h
    obtain ⟨y, hy0, hyc2, hyf⟩ := exists_lt_of_hasDerivAt_neg hderiv
      (by linarith) (show (0:ℝ) < c2 by linarith)
    have hymem : y ∈ Set.Icc (0:ℝ) xmax := ⟨by linarith, by linarith⟩
    have hle1 : obj a0 b0 c1 c2 w y ≤ obj a0 b0 c1 c2 w x := hmax hymem
    have hle2 : obj a0 b0 c1 c2 w x ≤ obj a0 b0 c1 c2 w c2 := by
      rcases eq_or_lt_of_le hxc2 with rfl | hltx
      · exact le_rfl
      · have hanti : StrictAntiOn (obj a0 b0 c1 c2 w) (Set.Icc c2 xmax) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc c2 xmax)
          · exact (continuousOn_obj (xmax := xmax) hcc hb).mono (Set.Icc_subset_Icc (by linarith) le_rfl)
          · intro t ht
            rw [interior_Icc] at ht
            rw [deriv_obj hcc (denom_ne hK hb hc0 hcc hcx hw (by linarith [ht.1])),
              r_of_ge hcc (le_of_lt ht.1), mul_one]
            have hgp : gp a0 b0 t < gp a0 b0 c2 :=
              gp_strictAntiOn hK hb ⟨by linarith, hcx⟩
                ⟨by linarith [ht.1], le_of_lt ht.2⟩ ht.1
            linarith
        exact le_of_lt (hanti ⟨le_rfl, hcx⟩ ⟨hxc2, hxmem.2⟩ hltx)
    linarith
  · intro hwle
    obtain ⟨x, hxmem, hmax⟩ := exists_isMaxOn hK hb hc0 hcc hcx hw
    refine ⟨x, hxmem, hmax, ?_⟩
    by_contra hlt
    push_neg at hlt
    have hmono : StrictMonoOn (obj a0 b0 c1 c2 w) (Set.Icc 0 c2) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 c2)
      · exact (continuousOn_obj (xmax := xmax) hcc hb).mono (Set.Icc_subset_Icc le_rfl hcx)
      · intro t ht
        rw [interior_Icc] at ht
        rw [deriv_obj hcc (denom_ne hK hb hc0 hcc hcx hw (le_of_lt ht.1))]
        have hgp : gp a0 b0 c2 < gp a0 b0 t :=
          gp_strictAntiOn hK hb ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hcx⟩
            ⟨by linarith, hcx⟩ ht.2
        have hr := r_le_one hcc t
        nlinarith [mul_le_mul_of_nonneg_left hr (le_of_lt hw)]
    have hlt2 : obj a0 b0 c1 c2 w x < obj a0 b0 c1 c2 w c2 :=
      hmono ⟨hxmem.1, le_of_lt hlt⟩ ⟨by linarith, le_rfl⟩ hlt
    have hle : obj a0 b0 c1 c2 w c2 ≤ obj a0 b0 c1 c2 w x :=
      hmax ⟨by linarith, hcx⟩
    linarith

/-- (1c) Else (`w > g'(c2)`) every maximiser is interior with the FOC
`g'(x) = w (x - c1) / (c2 - c1)`. -/
theorem interior_foc_of_gt (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (hlt : gp a0 b0 c2 < w) :
    ∃ x ∈ Set.Icc (0:ℝ) xmax,
      IsMaxOn (obj a0 b0 c1 c2 w) (Set.Icc 0 xmax) x ∧
      c1 < x ∧ x < c2 ∧ gp a0 b0 x = w * (x - c1) / (c2 - c1) := by
  obtain ⟨x, hxmem, hmax⟩ := exists_isMaxOn hK hb hc0 hcc hcx hw
  have hxc2 : x < c2 := by
    by_contra hge
    push_neg at hge
    have : w ≤ gp a0 b0 c2 :=
      (exists_isMaxOn_ge_c2_iff hK hb hc0 hcc hcx hw).mp ⟨x, hxmem, hmax, hge⟩
    linarith
  have hxc1 : c1 < x := by
    by_contra hle
    push_neg at hle
    -- nearby point right of c1 beats c1, and c1 beats x
    have hderiv : HasDerivAt (obj a0 b0 c1 c2 w) (gp a0 b0 c1) c1 := by
      have h := hasDerivAt_obj (a0 := a0) (b0 := b0) (c1 := c1) (c2 := c2)
        (w := w) hcc (denom_ne hK hb hc0 hcc hcx hw hc0)
      rwa [r_of_le hcc le_rfl, mul_zero, sub_zero] at h
    have hgp : 0 < gp a0 b0 c1 :=
      gp_pos hK (denom_ne hK hb hc0 hcc hcx hw hc0)
    obtain ⟨y, hyc1, hyc2, hyf⟩ := exists_gt_of_hasDerivAt_pos hderiv hgp
      (show (0:ℝ) < (c2 - c1) / 2 by linarith)
    have hymem : y ∈ Set.Icc (0:ℝ) xmax := ⟨by linarith, by linarith⟩
    have hle1 : obj a0 b0 c1 c2 w y ≤ obj a0 b0 c1 c2 w x := hmax hymem
    have hle2 : obj a0 b0 c1 c2 w x ≤ obj a0 b0 c1 c2 w c1 := by
      rcases eq_or_lt_of_le hle with rfl | hltx
      · exact le_rfl
      · have hmono : StrictMonoOn (obj a0 b0 c1 c2 w) (Set.Icc 0 c1) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc 0 c1)
          · exact (continuousOn_obj (xmax := xmax) hcc hb).mono
              (Set.Icc_subset_Icc le_rfl (by linarith))
          · intro t ht
            rw [interior_Icc] at ht
            rw [deriv_obj hcc (denom_ne hK hb hc0 hcc hcx hw (le_of_lt ht.1)),
              r_of_le hcc (le_of_lt ht.2), mul_zero, sub_zero]
            exact gp_pos hK (denom_ne hK hb hc0 hcc hcx hw (le_of_lt ht.1))
        exact le_of_lt (hmono ⟨hxmem.1, hle⟩ ⟨hc0, le_rfl⟩ hltx)
    linarith
  refine ⟨x, hxmem, hmax, hxc1, hxc2, ?_⟩
  have hlocal : IsLocalMax (obj a0 b0 c1 c2 w) x :=
    hmax.isLocalMax (Icc_mem_nhds (by linarith) (by linarith))
  have hderiv := hasDerivAt_obj (a0 := a0) (b0 := b0) (c1 := c1) (c2 := c2)
    (w := w) hcc (denom_ne hK hb hc0 hcc hcx hw hxmem.1)
  have hzero : gp a0 b0 x - w * r c1 c2 x = 0 :=
    IsLocalExtr.hasDerivAt_eq_zero (Or.inr hlocal) hderiv
  rw [r_of_mem hcc hxc1 (le_of_lt hxc2)] at hzero
  have : gp a0 b0 x = w * ((x - c1) / (c2 - c1)) := by linarith
  rw [this]
  ring

end Maximiser

section FloorPassThrough

/-- (2) Floor pass-through: a differentiable interior maximiser branch
`xs c` at fixed width `h`, satisfying the FOC
`g'(xs c) = w (xs c - c) / h` near `c1`, has derivative
`(w/h) / (w/h - g''(xs c1)) ∈ (0,1)`, where
`g''(x) = -2(10+10a0)/(1-b0+x)^3 < 0`. -/
theorem floor_pass_through {a0 b0 w h c1 : ℝ} {xs : ℝ → ℝ}
    (hK : 0 < 10 + 10 * a0) (hw : 0 < w) (hh : 0 < h)
    (hpos : (0 : ℝ) < 1 - b0 + xs c1)
    (hdiff : DifferentiableAt ℝ xs c1)
    (hident : ∀ᶠ c in 𝓝 c1, gp a0 b0 (xs c) = w * (xs c - c) / h) :
    deriv xs c1 =
      (w / h) / (w / h - (-2 * (10 + 10 * a0) / (1 - b0 + xs c1) ^ 3)) ∧
    deriv xs c1 ∈ Set.Ioo (0 : ℝ) 1 := by
  set D := deriv xs c1 with hD
  set G := -2 * (10 + 10 * a0) / (1 - b0 + xs c1) ^ 3 with hG
  have hGneg : G < 0 := by
    rw [hG]
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos hpos 3)
  have hleft : deriv (fun c => gp a0 b0 (xs c)) c1 = G * D := by
    have hcomp := (hasDerivAt_gp (a0 := a0) (b0 := b0)
      (x := xs c1) (ne_of_gt hpos)).comp c1 hdiff.hasDerivAt
    exact hcomp.deriv
  have hright : deriv (fun c => w * (xs c - c) / h) c1 = w * (D - 1) / h := by
    have hder := ((hdiff.hasDerivAt.sub (hasDerivAt_id c1)).const_mul w).div_const h
    have hfun : (fun c => w * (xs c - c) / h) = (fun c => w * ((xs - id : ℝ → ℝ) c) / h) := by
      ext c
      simp only [Pi.sub_apply, id_eq]
    rw [hfun, hder.deriv]
  have heq : G * D = w * (D - 1) / h := by
    have hdeq := Filter.EventuallyEq.deriv_eq hident
    rw [hleft, hright] at hdeq
    exact hdeq
  have hwh : (0:ℝ) < w / h := div_pos hw hh
  have hden : (0:ℝ) < w / h - G := by linarith
  have hD_eq : D = (w / h) / (w / h - G) := by
    rw [eq_div_iff (ne_of_gt hden)]
    have heq2 : G * D = (w * D - w) / h := by
      rw [heq]; ring_nf
    calc D * (w / h - G) = w * D / h - G * D := by ring
      _ = w * D / h - (w * D - w) / h := by rw [heq2]
      _ = w / h := by rw [← sub_div]; congr 1; ring
  refine ⟨hD_eq, ?_⟩
  rw [hD_eq]
  constructor
  · exact div_pos hwh hden
  · rw [div_lt_one hden]
    linarith

end FloorPassThrough

section VOI

variable {a0 b0 c1 c2 xmax w : ℝ}
variable (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1)
  (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w)

theorem regret_nonneg (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (x : ℝ) : 0 ≤ regret c1 c2 x := by
  unfold regret
  apply div_nonneg _ (by linarith)
  have hle : max (x - c2) 0 ≤ max (x - c1) 0 :=
    max_le_max (by linarith) le_rfl
  have hnn : (0:ℝ) ≤ max (x - c2) 0 := le_max_right _ _
  nlinarith [sq_nonneg (max (x - c1) 0), sq_nonneg (max (x - c2) 0)]

/-- `∫_{c1}^{c2} (x-c)+ dc = (c2-c1) * R x`: regret is expected shortfall. -/
theorem integral_max_sub (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (x : ℝ) :
    ∫ c in c1..c2, max (x - c) 0 = (c2 - c1) * regret c1 c2 x := by
  have hderiv : ∀ c ∈ Set.uIcc c1 c2,
      HasDerivAt (fun s => -((max (x - s) 0) ^ 2 - (max (x - c2) 0) ^ 2) / 2)
        (max (x - c) 0) c := by
    intro c _
    have h := ((hasDerivAt_sq_max_sub' x c).sub_const
      ((max (x - c2) 0) ^ 2)).neg.div_const 2
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun c => max (x - c) 0) MeasureTheory.volume c1 c2 :=
    ((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable c1 c2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold regret
  field_simp
  ring

theorem clair_bddAbove (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (c : ℝ) :
    BddAbove (Set.range fun x : Set.Icc (0:ℝ) xmax =>
      gain a0 b0 x - w * max ((x : ℝ) - c) 0) := by
  refine ⟨gain a0 b0 xmax, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hgain : gain a0 b0 y ≤ gain a0 b0 xmax :=
    gain_mono hK hb y.2.1 y.2.2
  have hnn : (0:ℝ) ≤ w * max ((y : ℝ) - c) 0 :=
    mul_nonneg (le_of_lt hw) (le_max_right _ _)
  linarith

theorem le_clair (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) {c x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) xmax) :
    gain a0 b0 x - w * max (x - c) 0 ≤ clair a0 b0 xmax w c := by
  unfold clair
  exact le_ciSup (clair_bddAbove hK hb hc0 hcc hcx hw c) ⟨x, hx⟩

/-- At the cap threshold the clairvoyant optimum is `xmax` for every
realised cap `c ≤ c2`. -/
theorem clair_eq_of_le (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w) (hwle : w ≤ gp a0 b0 xmax) {c : ℝ} (hc : c ≤ c2) :
    clair a0 b0 xmax w c = gain a0 b0 xmax - w * max (xmax - c) 0 := by
  apply le_antisymm _ (le_clair hK hb hc0 hcc hcx hw
    ⟨xmax_nonneg hK hb hc0 hcc hcx hw, le_rfl⟩)
  unfold clair
  haveI : Nonempty (Set.Icc (0:ℝ) xmax) := ⟨⟨0, ⟨le_rfl, xmax_nonneg hK hb hc0 hcc hcx hw⟩⟩⟩
  apply ciSup_le
  rintro ⟨x, hx⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact le_rfl
  · have hslope := gain_slope_gt hK hb hx.1 hlt
    have hmaxdiff : max (xmax - c) 0 ≤ max (x - c) 0 + (xmax - x) := by
      apply max_le
      · have h1 : x - c ≤ max (x - c) 0 := le_max_left _ _
        linarith
      · have h2 : (0:ℝ) ≤ max (x - c) 0 := le_max_right _ _
        linarith
    nlinarith [mul_le_mul_of_nonneg_left hmaxdiff (le_of_lt hw),
      mul_le_mul_of_nonneg_right hwle (sub_nonneg.mpr (le_of_lt hlt))]

/-- (3) VOI sign, pointwise form: clairvoyant average dominates every
precommit cut.  Integrability of the clairvoyant value is explicit. -/
theorem voi_pointwise (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w)
    (hInt : IntervalIntegrable (clair a0 b0 xmax w) MeasureTheory.volume c1 c2)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) xmax) :
    obj a0 b0 c1 c2 w x ≤
      (1 / (c2 - c1)) * ∫ c in c1..c2, clair a0 b0 xmax w c := by
  have hintφ : IntervalIntegrable (fun c => gain a0 b0 x - w * max (x - c) 0)
      MeasureTheory.volume c1 c2 :=
    (continuous_const.sub
      (((continuous_const.sub continuous_id).max
        continuous_const).const_mul w)).intervalIntegrable c1 c2
  have hmono : ∫ c in c1..c2, (gain a0 b0 x - w * max (x - c) 0) ≤
      ∫ c in c1..c2, clair a0 b0 xmax w c :=
    integral_mono_on (le_of_lt hcc) hintφ hInt
      (fun c _ => le_clair hK hb hc0 hcc hcx hw hx)
  have hφ : ∫ c in c1..c2, (gain a0 b0 x - w * max (x - c) 0) =
      (c2 - c1) * obj a0 b0 c1 c2 w x := by
    have hint2 : IntervalIntegrable (fun c => w * max (x - c) 0)
        MeasureTheory.volume c1 c2 :=
      (((continuous_const.sub continuous_id).max
        continuous_const).intervalIntegrable c1 c2).const_mul w
    rw [integral_sub intervalIntegrable_const hint2,
      integral_const, integral_const_mul, integral_max_sub hK hb hc0 hcc hcx hw]
    unfold obj
    simp [smul_eq_mul]
    ring
  rw [hφ] at hmono
  have hpos : (0:ℝ) < c2 - c1 := by linarith
  calc obj a0 b0 c1 c2 w x
      = (1 / (c2 - c1)) * ((c2 - c1) * obj a0 b0 c1 c2 w x) := by
        field_simp
    _ ≤ (1 / (c2 - c1)) * ∫ c in c1..c2, clair a0 b0 xmax w c :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/-- (3) VOI sign, sup form. -/
theorem voi_sup (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w)
    (hInt : IntervalIntegrable (clair a0 b0 xmax w) MeasureTheory.volume c1 c2) :
    (⨆ x : Set.Icc (0:ℝ) xmax, obj a0 b0 c1 c2 w x) ≤
      (1 / (c2 - c1)) * ∫ c in c1..c2, clair a0 b0 xmax w c :=
  by
  haveI : Nonempty (Set.Icc (0:ℝ) xmax) :=
    ⟨⟨0, ⟨le_rfl, xmax_nonneg hK hb hc0 hcc hcx hw⟩⟩⟩
  exact ciSup_le (fun x => voi_pointwise hK hb hc0 hcc hcx hw hInt x.2)

/-- (3) Equality in VOI when both optima cap at `xmax`
(`w ≤ g'(xmax)`). -/
theorem voi_eq_of_le (hK : 0 < 10 + 10 * a0) (hb : b0 < 1) (hc0 : 0 ≤ c1) (hcc : c1 < c2) (hcx : c2 ≤ xmax) (hw : 0 < w)
    (hInt : IntervalIntegrable (clair a0 b0 xmax w) MeasureTheory.volume c1 c2)
    (hwle : w ≤ gp a0 b0 xmax) :
    (1 / (c2 - c1)) * ∫ c in c1..c2, clair a0 b0 xmax w c =
      ⨆ x : Set.Icc (0:ℝ) xmax, obj a0 b0 c1 c2 w x := by
  have hIntEq : ∫ c in c1..c2, clair a0 b0 xmax w c =
      (c2 - c1) * obj a0 b0 c1 c2 w xmax := by
    have hcongr : ∫ c in c1..c2, clair a0 b0 xmax w c =
        ∫ c in c1..c2, (gain a0 b0 xmax - w * max (xmax - c) 0) := by
      apply integral_congr
      intro c hc
      rw [Set.uIcc_of_le (le_of_lt hcc)] at hc
      exact clair_eq_of_le hK hb hc0 hcc hcx hw hwle hc.2
    have hint2 : IntervalIntegrable (fun c => w * max (xmax - c) 0)
        MeasureTheory.volume c1 c2 :=
      (((continuous_const.sub continuous_id).max
        continuous_const).intervalIntegrable c1 c2).const_mul w
    rw [hcongr, integral_sub intervalIntegrable_const hint2,
      integral_const, integral_const_mul, integral_max_sub hK hb hc0 hcc hcx hw]
    unfold obj
    simp [smul_eq_mul]
    ring
  have hsup : (⨆ x : Set.Icc (0:ℝ) xmax, obj a0 b0 c1 c2 w x) =
      obj a0 b0 c1 c2 w xmax := by
    apply le_antisymm _ _
    · haveI : Nonempty (Set.Icc (0:ℝ) xmax) := ⟨⟨0, ⟨le_rfl, xmax_nonneg hK hb hc0 hcc hcx hw⟩⟩⟩
      apply ciSup_le
      rintro ⟨x, hx⟩
      exact (isMaxOn_xmax_iff hK hb hc0 hcc hcx hw).mpr hwle hx
    · refine le_ciSup (f := fun x : Set.Icc (0:ℝ) xmax =>
        obj a0 b0 c1 c2 w x) ?_
        (⟨xmax, ⟨xmax_nonneg hK hb hc0 hcc hcx hw, le_rfl⟩⟩ :
          Set.Icc (0:ℝ) xmax)
      refine ⟨gain a0 b0 xmax, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hgain : gain a0 b0 y ≤ gain a0 b0 xmax :=
        gain_mono hK hb y.2.1 y.2.2
      have hreg : (0:ℝ) ≤ w * regret c1 c2 y :=
        mul_nonneg (le_of_lt hw) (regret_nonneg hK hb hc0 hcc hcx hw y)
      unfold obj
      linarith
  rw [hIntEq, hsup, one_div,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr (ne_of_gt hcc))]

end VOI

/-- Numeric instance thresholds: `g'(xmax) = 5000000/204723 ≈ 24.423245`,
`g'(0.08) ≈ 26.134112`. -/
theorem gp_instance :
    gp (637784 / 1000000) (288366 / 1000000) (107258 / 1000000) =
      5000000 / 204723 ∧
    gp (637784 / 1000000) (288366 / 1000000) (8 / 100) =
      454940000000 / 17407899721 ∧
    (24.423245 : ℝ) < 5000000 / 204723 ∧
    (5000000 : ℝ) / 204723 < 24.423246 ∧
    (26.134111 : ℝ) < 454940000000 / 17407899721 ∧
    (454940000000 : ℝ) / 17407899721 < 26.134112 := by
  refine ⟨by norm_num [gp], by norm_num [gp], by norm_num, by norm_num,
    by norm_num, by norm_num⟩


#print axioms isMaxOn_xmax_iff
#print axioms exists_isMaxOn_ge_c2_iff
#print axioms interior_foc_of_gt
#print axioms floor_pass_through
#print axioms voi_sup
#print axioms voi_eq_of_le

end CapIntervalPrecommit
