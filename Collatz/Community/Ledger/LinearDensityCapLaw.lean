import Mathlib

/-!
Linear-density cap law: exact stop-loss `R`, CDF `F`, no-pin interior FOC,
variance / third central moment, and exact crossing instances.

Abstract closed-form definitions only (no measure, no census identification).
The cap `c` has density proportional to `1 + k*t` on `[a, b]`, where
`t = (x - mu)/s`, `mu = 11/200 - k*s/3`, `a = mu - s`, `b = mu + s`, so the
mean is `m = 11/200`.  `R(x) = E[(x-c)+]` and `F` is the CDF, given by the
closed forms below.  Persistence / StepOnS instantiation is NOT proved here.
-/

namespace LinearDensityCapLaw

noncomputable section

/-- Mean of the cap law. -/
def m : ℝ := 11 / 200

/-- Centre of the support; shifted so the mean is `m`. -/
def mu (k s : ℝ) : ℝ := m - k * s / 3

/-- Left endpoint of the support. -/
def a (k s : ℝ) : ℝ := mu k s - s

/-- Right endpoint of the support. -/
def b (k s : ℝ) : ℝ := mu k s + s

/-- Standardised coordinate. -/
def tt (k s x : ℝ) : ℝ := (x - mu k s) / s

/-- Middle-branch stop-loss as a function of `t`. -/
def Rmid (k s t : ℝ) : ℝ := s * (t + 1) ^ 2 / 4 * (1 + k * (t - 2) / 3)

/-- Middle-branch CDF as a function of `t`. -/
def Fmid (k t : ℝ) : ℝ := (t + 1) * (2 + k * (t - 1)) / 4

/-- Stop-loss `R(x) = E[(x-c)+]`, closed form. -/
def R (k s x : ℝ) : ℝ :=
  if x ≤ a k s then 0
  else if x < b k s then Rmid k s (tt k s x)
  else x - m

/-- CDF `F(x) = P(c ≤ x)`, closed form. -/
def F (k s x : ℝ) : ℝ :=
  if x ≤ a k s then 0
  else if x < b k s then Fmid k (tt k s x)
  else 1

/-- First moment of `t` under density `(1 + k*t)/2` on `[-1,1]`. -/
def Et (k : ℝ) : ℝ := k / 3

/-- Second moment of `t`. -/
def Et2 : ℝ := 1 / 3

/-- Third moment of `t`. -/
def Et3 (k : ℝ) : ℝ := k / 5

/-- Variance of the cap, from the `t`-moments: `s^2 (E t^2 - (E t)^2)`. -/
def Var (k s : ℝ) : ℝ := s ^ 2 * (Et2 - Et k ^ 2)

/-- Third central moment of the cap, from the `t`-moments. -/
def M3 (k s : ℝ) : ℝ := s ^ 3 * (Et3 k - 3 * Et2 * Et k + 2 * Et k ^ 3)

theorem a_lt_b {k s : ℝ} (hs : 0 < s) : a k s < b k s := by
  unfold a b; linarith

/-- (1) Feasibility of the support inside `[3/100, 8/100]`. -/
theorem feasibility_iff (k s : ℝ) :
    (3 / 100 ≤ a k s ∧ b k s ≤ 8 / 100) ↔
      s * (1 + k / 3) ≤ 1 / 40 ∧ s * (1 - k / 3) ≤ 1 / 40 := by
  unfold a b mu m
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem R_of_le_a {k s x : ℝ} (hx : x ≤ a k s) : R k s x = 0 := by
  unfold R; rw [if_pos hx]

theorem R_b {k s : ℝ} (hs : 0 < s) : R k s (b k s) = b k s - m := by
  unfold R
  rw [if_neg (not_le.mpr (a_lt_b hs)), if_neg (lt_irrefl _)]

theorem R_eight {k s : ℝ} (hs : 0 < s) (hb : b k s ≤ 8 / 100) :
    R k s (8 / 100) = 1 / 40 := by
  unfold R m
  rw [if_neg (by
        have := a_lt_b (k := k) hs; linarith : ¬ (8 / 100 : ℝ) ≤ a k s),
    if_neg (not_lt.mpr hb)]
  norm_num

theorem F_a {k s : ℝ} : F k s (a k s) = 0 := by
  unfold F; rw [if_pos le_rfl]

theorem F_b {k s : ℝ} (hs : 0 < s) : F k s (b k s) = 1 := by
  unfold F
  rw [if_neg (not_le.mpr (a_lt_b hs)), if_neg (lt_irrefl _)]

theorem Fmid_nonneg {k t : ℝ} (hk : |k| ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    0 ≤ Fmid k t := by
  rw [abs_le] at hk
  unfold Fmid
  have h1 : (0:ℝ) ≤ t + 1 := by linarith
  have h2 : (0:ℝ) ≤ 2 + k * (t - 1) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + k by linarith)
      (show (0:ℝ) ≤ 1 - t by linarith),
      mul_nonneg (show (0:ℝ) ≤ 1 - k by linarith)
      (show (0:ℝ) ≤ 1 - t by linarith)]
  positivity

theorem Fmid_le_one {k t : ℝ} (hk : |k| ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    Fmid k t ≤ 1 := by
  rw [abs_le] at hk
  have h : (1:ℝ) - Fmid k t = (1 - t) * (2 + k * (t + 1)) / 4 := by
    unfold Fmid; ring
  have h2 : (0:ℝ) ≤ 2 + k * (t + 1) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + k by linarith)
      (show (0:ℝ) ≤ t + 1 by linarith),
      mul_nonneg (show (0:ℝ) ≤ 1 - k by linarith)
      (show (0:ℝ) ≤ t + 1 by linarith)]
  have : (0:ℝ) ≤ (1 - t) * (2 + k * (t + 1)) / 4 := by positivity
  linarith

theorem Fmid_mono {k t₁ t₂ : ℝ} (hk : |k| ≤ 1)
    (h1 : -1 ≤ t₁) (h2 : t₂ ≤ 1) (hle : t₁ ≤ t₂) :
    Fmid k t₁ ≤ Fmid k t₂ := by
  rw [abs_le] at hk
  have hdiff : Fmid k t₂ - Fmid k t₁ = (t₂ - t₁) * (2 + k * (t₁ + t₂)) / 4 := by
    unfold Fmid; ring
  have hbr : (0:ℝ) ≤ 2 + k * (t₁ + t₂) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + k by linarith)
      (show (0:ℝ) ≤ 2 + (t₁ + t₂) by linarith),
      mul_nonneg (show (0:ℝ) ≤ 1 - k by linarith)
      (show (0:ℝ) ≤ 2 - (t₁ + t₂) by linarith)]
  have : (0:ℝ) ≤ (t₂ - t₁) * (2 + k * (t₁ + t₂)) / 4 := by positivity
  linarith

/-- (2) `F` is monotone. -/
theorem F_mono {k s : ℝ} (hs : 0 < s) (hk : |k| ≤ 1) : Monotone (F k s) := by
  intro x y hxy
  have hab := a_lt_b (k := k) hs
  have tt_mono : tt k s x ≤ tt k s y := by
    unfold tt; exact div_le_div_of_nonneg_right (by linarith) hs.le
  have tt_bounds : ∀ z : ℝ, a k s < z → z < b k s → -1 ≤ tt k s z ∧ tt k s z ≤ 1 := by
    intro z hz1 hz2
    unfold tt a b at *
    constructor
    · rw [le_div_iff₀ hs]; linarith
    · rw [div_le_iff₀ hs]; linarith
  unfold F
  by_cases hx1 : x ≤ a k s
  · rw [if_pos hx1]
    by_cases hy1 : y ≤ a k s
    · rw [if_pos hy1]
    · by_cases hy2 : y < b k s
      · rw [if_neg hy1, if_pos hy2]
        exact Fmid_nonneg hk (tt_bounds y (lt_of_not_ge hy1) hy2).1
          (tt_bounds y (lt_of_not_ge hy1) hy2).2
      · rw [if_neg hy1, if_neg hy2]; norm_num
  · by_cases hx2 : x < b k s
    · rw [if_neg hx1, if_pos hx2]
      have hxb := tt_bounds x (lt_of_not_ge hx1) hx2
      by_cases hy1 : y ≤ a k s
      · linarith
      · by_cases hy2 : y < b k s
        · rw [if_neg hy1, if_pos hy2]
          exact Fmid_mono hk hxb.1 (tt_bounds y (lt_of_not_ge hy1) hy2).2 tt_mono
        · rw [if_neg hy1, if_neg hy2]
          exact Fmid_le_one hk hxb.1 hxb.2
    · rw [if_neg hx1, if_neg hx2]
      have hy1 : ¬ y ≤ a k s := by linarith
      have hy2 : ¬ y < b k s := by linarith
      rw [if_neg hy1, if_neg hy2]

/-- (2) `R'(x) = F(x)` on the open support interval. -/
theorem hasDerivAt_R {k s x : ℝ} (hs : 0 < s)
    (hx1 : a k s < x) (hx2 : x < b k s) :
    HasDerivAt (R k s) (F k s x) x := by
  have hs' : s ≠ 0 := ne_of_gt hs
  -- derivative of the middle branch in `t`
  have hQ : HasDerivAt (Rmid k s) (s * Fmid k (tt k s x)) (tt k s x) := by
    have h1 : HasDerivAt (fun t : ℝ => (t + 1) ^ 2) (2 * (tt k s x + 1)) (tt k s x) := by
      have hbase := (hasDerivAt_id (tt k s x)).add_const (1 : ℝ)
      have hmul := hbase.mul hbase
      convert hmul using 1
      · ext t; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    have h2 : HasDerivAt (fun t : ℝ => 1 + k * (t - 2) / 3) (k / 3) (tt k s x) := by
      have := (((hasDerivAt_id (tt k s x)).sub_const (2 : ℝ)).const_mul k).div_const 3
      simpa using this.const_add (1 : ℝ)
    have hmul := h1.mul h2
    have := hmul.const_mul (s / 4)
    convert this using 1
    · ext t; simp only [Pi.mul_apply]; unfold Rmid; ring
    · unfold Fmid; ring
  have ht : HasDerivAt (tt k s) (1 / s) x := by
    unfold tt
    simpa using ((hasDerivAt_id x).sub_const (mu k s)).div_const s
  have hcomp := hQ.comp x ht
  rw [show s * Fmid k (tt k s x) * (1 / s) = Fmid k (tt k s x) by field_simp] at hcomp
  have hF : F k s x = Fmid k (tt k s x) := by
    unfold F; rw [if_neg (not_le.mpr hx1), if_pos hx2]
  rw [hF]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
  unfold R
  rw [if_neg (not_le.mpr hy.1), if_pos hy.2]
  rfl

/-- (4) Variance closed form and sign-swap symmetry. -/
theorem Var_eq (k s : ℝ) : Var k s = s ^ 2 * (3 - k ^ 2) / 9 := by
  unfold Var Et2 Et; ring

theorem Var_neg (k s : ℝ) : Var (-k) s = Var k s := by
  rw [Var_eq, Var_eq]; ring

/-- (4) Third central moment closed form and sign-swap antisymmetry. -/
theorem M3_eq (k s : ℝ) : M3 k s = -(2 * k * s ^ 3 / 135) * (9 - 5 * k ^ 2) := by
  unfold M3 Et3 Et2 Et; ring

theorem M3_neg (k s : ℝ) : M3 (-k) s = -M3 k s := by
  rw [M3_eq, M3_eq]; ring

/-- (5) Exact crossing instances at `s = 3/200`. -/
theorem crossing_one : R 0 (3 / 200) (1 / 25) < R 1 (3 / 200) (1 / 25) := by
  norm_num [R, Rmid, tt, a, b, mu, m]

theorem crossing_two : R 1 (3 / 200) (9 / 200) < R 0 (3 / 200) (9 / 200) := by
  norm_num [R, Rmid, tt, a, b, mu, m]

theorem crossing_three : R 0 (3 / 200) (7 / 100) < R (-1) (3 / 200) (7 / 100) := by
  norm_num [R, Rmid, tt, a, b, mu, m]

/-- Objective `g(x) - w * R(x)` with `g(x) = E0 - A / (d + x)`. -/
def obj (k s E0 A d w x : ℝ) : ℝ := E0 - A / (d + x) - w * R k s x

theorem hasDerivAt_obj {k s E0 A d w x : ℝ} (hs : 0 < s) (hd : d + x ≠ 0)
    (hx1 : a k s < x) (hx2 : x < b k s) :
    HasDerivAt (obj k s E0 A d w) (A / (d + x) ^ 2 - w * F k s x) x := by
  have hg : HasDerivAt (fun y : ℝ => E0 - A / (d + y)) (A / (d + x) ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ => d + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add d
    have h2 := (h1.inv hd).const_mul A
    have h3 := h2.const_sub E0
    convert h3 using 1
    · ext y; simp [div_eq_mul_inv]
    · rw [div_eq_mul_inv]; ring
  have hR := (hasDerivAt_R hs hx1 hx2).const_mul w
  exact hg.sub hR

set_option maxHeartbeats 800000 in
/-- (3) No pin: any maximiser of `g - wR` over `x ≥ 3/100`, with
`w ≥ A / (d + 3/100)^2`, lies in `(a, b]`, and an interior maximiser
satisfies the FOC `A / (d+x)^2 = w * F(x)`. -/
theorem no_pin {k s E0 A d w xstar : ℝ} (hs : 0 < s) (hk : |k| ≤ 1)
    (hA : 0 < A) (hd : 0 < d)
    (hfeas : 3 / 100 ≤ a k s ∧ b k s ≤ 8 / 100)
    (hw : A / (d + 3 / 100) ^ 2 ≤ w)
    (hxge : 3 / 100 ≤ xstar)
    (hmax : ∀ x : ℝ, 3 / 100 ≤ x → obj k s E0 A d w x ≤ obj k s E0 A d w xstar) :
    a k s < xstar ∧ xstar ≤ b k s ∧
      (xstar < b k s → A / (d + xstar) ^ 2 = w * F k s xstar) := by
  rw [abs_le] at hk
  have hab := a_lt_b (k := k) hs
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hda : 0 < d + a k s := by linarith [hfeas.1]
  -- Step 1: `xstar ≤ b`, else `b` strictly beats it.
  have hle_b : xstar ≤ b k s := by
    by_contra hcon
    push_neg at hcon
    have hbge : 3 / 100 ≤ b k s := by linarith
    have hle := hmax (b k s) hbge
    have hdb : 0 < d + b k s := by linarith
    have hdx : 0 < d + xstar := by linarith
    have hfrac : A / ((d + b k s) * (d + xstar)) < w := by
      have e1 : (d + 3 / 100 : ℝ) ^ 2 < (d + b k s) * (d + xstar) := by
        nlinarith [mul_pos (show (0:ℝ) < b k s - 3 / 100 by linarith)
          (show (0:ℝ) < xstar - 3 / 100 by linarith),
          mul_pos hd (show (0:ℝ) < b k s - 3 / 100 by linarith),
          mul_pos hd (show (0:ℝ) < xstar - 3 / 100 by linarith)]
      have hlt := div_lt_div_of_pos_left hA (by positivity) e1
      linarith [hw, hlt]
    -- obj b - obj xstar = (xstar - b) * (w - A / ((d+b)(d+xstar))) > 0
    have hdiff : obj k s E0 A d w (b k s) - obj k s E0 A d w xstar
        = (xstar - b k s) * (w - A / ((d + b k s) * (d + xstar))) := by
      unfold obj
      rw [R_b hs]
      have hRx : R k s xstar = xstar - m := by
        unfold R
        rw [if_neg (by linarith : ¬ xstar ≤ a k s), if_neg (not_lt.mpr hcon.le)]
      rw [hRx]
      field_simp
      ring
    have hpos : 0 < obj k s E0 A d w (b k s) - obj k s E0 A d w xstar := by
      rw [hdiff]
      exact mul_pos (by linarith) (by linarith)
    linarith
  -- Step 2: `a < xstar`, else a point just right of `a` strictly beats it.
  have hgt_a : a k s < xstar := by
    by_contra hcon
    push_neg at hcon
    -- choose small h > 0
    set h : ℝ := min s (A * s / (w * (d + a k s + s) ^ 2)) with hh
    have hpos : 0 < h := by
      rw [hh]
      exact lt_min hs (by positivity)
    have hle_s : h ≤ s := min_le_left _ _
    have hle2 : h ≤ A * s / (w * (d + a k s + s) ^ 2) := min_le_right _ _
    have hlt_b : a k s + h < b k s := by
      have : b k s = a k s + 2 * s := by unfold a b; ring
      linarith
    have hge : 3 / 100 ≤ a k s + h := by linarith [hfeas.1]
    have hle := hmax (a k s + h) hge
    -- R(a+h) bound
    have hRah : R k s (a k s + h)
        = h ^ 2 / (4 * s) * (1 + k * (tt k s (a k s + h) - 2) / 3) := by
      unfold R
      rw [if_neg (by linarith : ¬ a k s + h ≤ a k s), if_pos hlt_b]
      unfold Rmid tt a mu
      field_simp
      ring
    have htt : -1 ≤ tt k s (a k s + h) ∧ tt k s (a k s + h) ≤ 0 := by
      unfold tt a
      constructor
      · rw [le_div_iff₀ hs]; linarith
      · rw [div_le_iff₀ hs]; simp; linarith
    have hfac : 1 + k * (tt k s (a k s + h) - 2) / 3 ≤ 2 := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + k by linarith)
        (show (0:ℝ) ≤ 2 - tt k s (a k s + h) by linarith [htt.2])]
    have hRbound : w * R k s (a k s + h) ≤ w * h ^ 2 / (2 * s) := by
      rw [hRah]
      have hnn : (0:ℝ) ≤ h ^ 2 / (4 * s) := by positivity
      have := mul_le_mul_of_nonneg_left hfac hnn
      have hw' := mul_le_mul_of_nonneg_left this hwpos.le
      calc w * (h ^ 2 / (4 * s) * (1 + k * (tt k s (a k s + h) - 2) / 3))
          ≤ w * (h ^ 2 / (4 * s) * 2) := hw'
        _ = w * h ^ 2 / (2 * s) := by ring
    -- g gain from xstar to a+h exceeds w * R(a+h)
    have hdx : 0 < d + xstar := by linarith
    have hgain : w * h ^ 2 / (2 * s)
        < A / (d + xstar) - A / (d + (a k s + h)) := by
      have hkey : w * h * (d + a k s + s) ^ 2 ≤ A * s := by
        have hden : (0:ℝ) < w * (d + a k s + s) ^ 2 := by positivity
        have := (le_div_iff₀ hden).mp hle2
        nlinarith [this]
      have hfrac : A / (d + xstar) - A / (d + (a k s + h))
          = A * (a k s + h - xstar) / ((d + xstar) * (d + (a k s + h))) := by
        field_simp
        ring
      rw [hfrac]
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 * s), div_mul_eq_mul_div,
        lt_div_iff₀ (by positivity : (0:ℝ) < (d + xstar) * (d + (a k s + h)))]
      have e1 : (d + xstar) * (d + (a k s + h)) ≤ (d + a k s + s) ^ 2 := by
        nlinarith [mul_nonneg (show (0:ℝ) ≤ a k s - xstar by linarith)
          (show (0:ℝ) ≤ s - h by linarith),
          mul_nonneg hda.le (show (0:ℝ) ≤ s - h by linarith),
          mul_nonneg (show (0:ℝ) ≤ a k s - xstar by linarith) hs.le]
      have e2 : h ≤ a k s + h - xstar := by linarith
      calc w * h ^ 2 * ((d + xstar) * (d + (a k s + h)))
          ≤ w * h ^ 2 * (d + a k s + s) ^ 2 :=
            mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = h * (w * h * (d + a k s + s) ^ 2) := by ring
        _ ≤ h * (A * s) := mul_le_mul_of_nonneg_left hkey hpos.le
        _ ≤ (a k s + h - xstar) * (A * s) :=
            mul_le_mul_of_nonneg_right e2 (mul_pos hA hs).le
        _ < 2 * ((a k s + h - xstar) * (A * s)) :=
            lt_mul_of_one_lt_left
              (mul_pos (by linarith : (0:ℝ) < a k s + h - xstar) (mul_pos hA hs))
              one_lt_two
        _ = A * (a k s + h - xstar) * (2 * s) := by ring
    -- assemble contradiction
    have hRx : R k s xstar = 0 := R_of_le_a hcon
    unfold obj at hle
    rw [hRx] at hle
    simp at hle
    linarith only [hRbound, hgain, hle]
  refine ⟨hgt_a, hle_b, ?_⟩
  intro hlt
  have hderiv := hasDerivAt_obj (k := k) (s := s) (E0 := E0) (A := A) (d := d)
    (w := w) hs (by linarith [hfeas.1] : d + xstar ≠ 0) hgt_a hlt
  have hlocal : IsLocalMax (obj k s E0 A d w) xstar := by
    have hlt100 : (3 / 100 : ℝ) < xstar := by linarith [hfeas.1]
    have hmem : Set.Ici (3 / 100 : ℝ) ∈ nhds xstar :=
      Filter.mem_of_superset (Ioi_mem_nhds hlt100) Set.Ioi_subset_Ici_self
    exact Filter.eventually_of_mem hmem (fun x hx => hmax x hx)
  have hzero := hlocal.hasDerivAt_eq_zero hderiv
  linarith [hzero]

end

end LinearDensityCapLaw
