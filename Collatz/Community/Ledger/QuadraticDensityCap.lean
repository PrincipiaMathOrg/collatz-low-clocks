import Mathlib

/-!
Quadratic-density cap law (thinking-g slices 242-246), abstract closed forms.
No census identification; persistence/StepOnS remain open.
Correction: q = -1 does NOT force k = 0; positivity gives |k| ≤ 1/3
(counterexample k = 3/10, s = 1/100 satisfies support and positivity).
-/

namespace QuadraticDensityCap

noncomputable section

open intervalIntegral

def meanCap : ℝ := 11 / 200
def mu (k s : ℝ) : ℝ := meanCap - k * s / 3
def aEnd (k s : ℝ) : ℝ := mu k s - s
def bEnd (k s : ℝ) : ℝ := mu k s + s
def tOf (k s x : ℝ) : ℝ := (x - mu k s) / s

def rMid (k q s x : ℝ) : ℝ :=
  (s / 4) * (tOf k s x + 1) ^ 2
    + (s * k / 12) * (tOf k s x + 1) ^ 2 * (tOf k s x - 2)
    + (s * q / 24) * ((tOf k s x) ^ 2 - 1) ^ 2

def fMid (k q s x : ℝ) : ℝ :=
  (tOf k s x + 1) / 2 + k * ((tOf k s x) ^ 2 - 1) / 4
    + q * tOf k s x * ((tOf k s x) ^ 2 - 1) / 6

def R (k q s x : ℝ) : ℝ :=
  if x ≤ aEnd k s then 0 else if x ≤ bEnd k s then rMid k q s x else x - meanCap

def F (k q s x : ℝ) : ℝ :=
  if x ≤ aEnd k s then 0 else if x ≤ bEnd k s then fMid k q s x else 1

def density (k q u : ℝ) : ℝ := (1 + k * u + q * (u ^ 2 - 1 / 3)) / 2

theorem a_lt_b {k s : ℝ} (hs : 0 < s) : aEnd k s < bEnd k s := by
  unfold aEnd bEnd; linarith

theorem tOf_a {k s : ℝ} (hs : s ≠ 0) : tOf k s (aEnd k s) = -1 := by
  unfold tOf aEnd; field_simp; ring

theorem tOf_b {k s : ℝ} (hs : s ≠ 0) : tOf k s (bEnd k s) = 1 := by
  unfold tOf bEnd; field_simp; ring

theorem F_a {k q s : ℝ} : F k q s (aEnd k s) = 0 := by
  unfold F; simp

theorem F_b {k q s : ℝ} (hs : 0 < s) : F k q s (bEnd k s) = 1 := by
  unfold F fMid
  rw [if_neg (not_le.mpr (a_lt_b hs)), if_pos le_rfl, tOf_b hs.ne']
  norm_num

theorem R_a {k q s : ℝ} : R k q s (aEnd k s) = 0 := by
  unfold R; simp

theorem R_b {k q s : ℝ} (hs : 0 < s) : R k q s (bEnd k s) = bEnd k s - meanCap := by
  unfold R rMid
  rw [if_neg (not_le.mpr (a_lt_b hs)), if_pos le_rfl, tOf_b hs.ne']
  unfold bEnd mu; ring

theorem hasDerivAt_rMid {k q s x : ℝ} (hs : s ≠ 0) :
    HasDerivAt (rMid k q s) (fMid k q s x) x := by
  have ht : HasDerivAt (fun y => tOf k s y) (1 / s) x := by
    unfold tOf
    simpa using ((hasDerivAt_id x).sub_const (mu k s)).div_const s
  have h1 := (((ht.add_const 1).pow 2).const_mul (s / 4))
  have h2 := ((((ht.add_const 1).pow 2).mul (ht.sub_const 2)).const_mul (s * k / 12))
  have h3 := ((((ht.pow 2).sub_const 1).pow 2).const_mul (s * q / 24))
  have h := (h1.add h2).add h3
  unfold rMid fMid
  convert h using 1
  · ext y; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring
  · simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring

theorem hasDerivAt_R {k q s x : ℝ} (hs : 0 < s)
    (ha : aEnd k s < x) (hb : x < bEnd k s) :
    HasDerivAt (R k q s) (F k q s x) x := by
  have hF : F k q s x = fMid k q s x := by
    unfold F; rw [if_neg (not_le.mpr ha), if_pos hb.le]
  rw [hF]
  apply HasDerivAt.congr_of_eventuallyEq (hasDerivAt_rMid hs.ne')
  · filter_upwards [Ioo_mem_nhds ha hb] with y hy
    unfold R
    rw [if_neg (not_le.mpr hy.1), if_pos hy.2.le]

theorem R_sub_q {k q₁ q₂ s x : ℝ} (ha : aEnd k s < x) (hb : x ≤ bEnd k s) :
    R k q₂ s x - R k q₁ s x = s * (q₂ - q₁) * ((tOf k s x) ^ 2 - 1) ^ 2 / 24 := by
  unfold R rMid
  rw [if_neg (not_le.mpr ha), if_pos hb, if_neg (not_le.mpr ha), if_pos hb]
  ring

theorem R_mono_q {k q₁ q₂ s x : ℝ} (hs : 0 < s) (hq : q₁ ≤ q₂) :
    R k q₁ s x ≤ R k q₂ s x := by
  by_cases ha : x ≤ aEnd k s
  · unfold R; rw [if_pos ha, if_pos ha]
  · by_cases hb : x ≤ bEnd k s
    · have h := R_sub_q (q₁ := q₁) (q₂ := q₂) (not_le.mp ha) hb
      have hnn : 0 ≤ s * (q₂ - q₁) * ((tOf k s x) ^ 2 - 1) ^ 2 / 24 := by positivity
      linarith
    · unfold R; rw [if_neg ha, if_neg hb, if_neg ha, if_neg hb]

theorem hasDerivAt_R_q {k q s x : ℝ} (ha : aEnd k s < x) (hb : x ≤ bEnd k s) :
    HasDerivAt (fun qq => R k qq s x) (s * ((tOf k s x) ^ 2 - 1) ^ 2 / 24) q := by
  have heq : (fun qq => R k qq s x) =
      fun qq => ((s / 4) * (tOf k s x + 1) ^ 2
        + (s * k / 12) * (tOf k s x + 1) ^ 2 * (tOf k s x - 2))
        + (s * ((tOf k s x) ^ 2 - 1) ^ 2 / 24) * qq := by
    ext qq
    unfold R rMid
    rw [if_neg (not_le.mpr ha), if_pos hb]; ring
  rw [heq]
  simpa using ((hasDerivAt_id q).const_mul (s * ((tOf k s x) ^ 2 - 1) ^ 2 / 24)).const_add
    ((s / 4) * (tOf k s x + 1) ^ 2 + (s * k / 12) * (tOf k s x + 1) ^ 2 * (tOf k s x - 2))

-- Positivity region
theorem positivity_iff {k q : ℝ} :
    (∀ u : ℝ, -1 ≤ u → u ≤ 1 → 0 ≤ 1 + k * u + q * (u ^ 2 - 1 / 3)) ↔
    0 ≤ 1 - |k| + 2 * q / 3 ∧
      (q ≤ 0 ∨ 2 * q ≤ |k| ∨ 0 ≤ 1 - q / 3 - k ^ 2 / (4 * q)) := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num) le_rfl
    have hm := h (-1) le_rfl (by norm_num)
    constructor
    · by_cases hk : 0 ≤ k
      · rw [abs_of_nonneg hk]; linarith
      · push_neg at hk; rw [abs_of_neg hk]; linarith
    · by_contra hcon
      push_neg at hcon
      obtain ⟨hq, hk, hneg⟩ := hcon
      have hu : -1 ≤ -k / (2 * q) ∧ -k / (2 * q) ≤ 1 := by
        have habs : |k| < 2 * q := hk
        have hlt := abs_lt.mp habs
        constructor
        · rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * q)]; linarith [hlt.1, hlt.2]
        · rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * q)]; linarith [hlt.1, hlt.2]
      have hv := h (-k / (2 * q)) hu.1 hu.2
      have hq' : q ≠ 0 := ne_of_gt hq
      have heq : 1 + k * (-k / (2 * q)) + q * ((-k / (2 * q)) ^ 2 - 1 / 3)
          = 1 - q / 3 - k ^ 2 / (4 * q) := by field_simp; ring
      linarith
  · rintro ⟨hend, hcase⟩ u hu1 hu2
    have hend1 : 0 ≤ 1 + k + 2 * q / 3 := by
      have := neg_abs_le k; linarith
    have hendm : 0 ≤ 1 - k + 2 * q / 3 := by
      have := le_abs_self k; linarith
    rcases hcase with hq | hk | hmin
    · have hprod : 0 ≤ q * (u ^ 2 - 1) := by
        apply mul_nonneg_of_nonpos_of_nonpos hq
        nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]
      nlinarith [hend1, hendm, hu1, hu2, hprod]
    · by_cases hq : q ≤ 0
      · have hprod : 0 ≤ q * (u ^ 2 - 1) := by
          apply mul_nonneg_of_nonpos_of_nonpos hq
          nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]
        nlinarith [hend1, hendm, hu1, hu2, hprod]
      · push_neg at hq
        by_cases hkpos : 0 ≤ k
        · have hk2 : 2 * q ≤ k := by rwa [abs_of_nonneg hkpos] at hk
          have hprod : 0 ≤ (u + 1) * (k + q * (u - 1)) := by
            apply mul_nonneg (by linarith)
            nlinarith [hq, hk2, hu1, hu2]
          nlinarith [hendm, hprod]
        · push_neg at hkpos
          have hk2 : 2 * q ≤ -k := by rwa [abs_of_neg hkpos] at hk
          have hprod : 0 ≤ (u - 1) * (k + q * (u + 1)) := by
            apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
            nlinarith [hq, hk2, hu1, hu2]
          nlinarith [hend1, hprod]
    · by_cases hq : q ≤ 0
      · have hprod : 0 ≤ q * (u ^ 2 - 1) :=
          mul_nonneg_of_nonpos_of_nonpos hq
            (by nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)])
        nlinarith [hend1, hendm, hu1, hu2, hprod]
      · push_neg at hq
        have hsq : 0 ≤ q * (u + k / (2 * q)) ^ 2 := by positivity
        have heq : 1 + k * u + q * (u ^ 2 - 1 / 3)
            = q * (u + k / (2 * q)) ^ 2 + (1 - q / 3 - k ^ 2 / (4 * q)) := by
          field_simp; ring
        linarith

theorem positivity_k_zero {q : ℝ} :
    (∀ u : ℝ, -1 ≤ u → u ≤ 1 → 0 ≤ 1 + q * (u ^ 2 - 1 / 3)) ↔
    -3 / 2 ≤ q ∧ q ≤ 3 := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num) le_rfl
    have h0 := h 0 (by norm_num) (by norm_num)
    norm_num at h1 h0 ⊢; constructor <;> linarith
  · rintro ⟨hlo, hhi⟩ u hu1 hu2
    have hw : (0:ℝ) ≤ 1 - u ^ 2 := by nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]
    nlinarith [mul_nonneg hw (show (0:ℝ) ≤ 1 - q / 3 by linarith),
      mul_nonneg (sq_nonneg u) (show (0:ℝ) ≤ 1 + 2 * q / 3 by linarith)]

theorem positivity_q_neg_one {k : ℝ}
    (h : ∀ u : ℝ, -1 ≤ u → u ≤ 1 → 0 ≤ 1 + k * u - (u ^ 2 - 1 / 3)) :
    |k| ≤ 1 / 3 := by
  have h1 := h 1 (by norm_num) le_rfl
  have hm := h (-1) le_rfl (by norm_num)
  rw [abs_le]; constructor <;> linarith

-- Moments as integrals against the density on [-1,1], centred at meanCap
def moment2 (k q s : ℝ) : ℝ :=
  ∫ u in (-1)..1, (s * (u - k / 3)) ^ 2 * density k q u

def moment3 (k q s : ℝ) : ℝ :=
  ∫ u in (-1)..1, (s * (u - k / 3)) ^ 3 * density k q u


theorem integral_poly5 (c0 c1 c2 c3 c4 c5 : ℝ) :
    (∫ u in (-1)..1, (c0 * u ^ 0 + c1 * u ^ 1 + c2 * u ^ 2 + c3 * u ^ 3
      + c4 * u ^ 4 + c5 * u ^ 5)) = 2 * c0 + 2 * c2 / 3 + 2 * c4 / 5 := by
  have hi : ∀ (c : ℝ) (n : ℕ),
      IntervalIntegrable (fun u : ℝ => c * u ^ n) MeasureTheory.volume (-1) 1 :=
    fun c n => (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (((((hi c0 0).add (hi c1 1)).add (hi c2 2)).add (hi c3 3)).add (hi c4 4)) (hi c5 5),
    intervalIntegral.integral_add ((((hi c0 0).add (hi c1 1)).add (hi c2 2)).add (hi c3 3)) (hi c4 4),
    intervalIntegral.integral_add (((hi c0 0).add (hi c1 1)).add (hi c2 2)) (hi c3 3),
    intervalIntegral.integral_add ((hi c0 0).add (hi c1 1)) (hi c2 2),
    intervalIntegral.integral_add (hi c0 0) (hi c1 1)]
  have h1 : (∫ x : ℝ in (-1)..1, c1 * x) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  simp only [pow_one]
  simp [intervalIntegral.integral_const_mul, integral_pow, integral_id, h1]
  ring

theorem moment2_eq {k q s : ℝ} :
    moment2 k q s = s ^ 2 * (15 + 4 * q - 5 * k ^ 2) / 45 := by
  unfold moment2 density
  rw [intervalIntegral.integral_congr (fun u _ => by ring : ∀ u ∈ Set.uIcc (-1) 1,
    (s * (u - k / 3)) ^ 2 * ((1 + k * u + q * (u ^ 2 - 1 / 3)) / 2) =
    s ^ 2 * ((k ^ 2 / 18 - k ^ 2 * q / 54) * u ^ 0
      + (-k / 3 + k * q / 9 + k ^ 3 / 18) * u ^ 1
      + (1 / 2 - q / 6 - k ^ 2 / 3 + k ^ 2 * q / 18) * u ^ 2
      + (k / 2 - k * q / 3) * u ^ 3 + (q / 2) * u ^ 4 + 0 * u ^ 5))]
  rw [intervalIntegral.integral_const_mul, integral_poly5]
  ring

theorem moment3_eq {k q s : ℝ} :
    moment3 k q s = s ^ 3 * k * (-2 / 15 - 4 * q / 45 + 2 * k ^ 2 / 27) := by
  unfold moment3 density
  rw [intervalIntegral.integral_congr (fun u _ => by ring : ∀ u ∈ Set.uIcc (-1) 1,
    (s * (u - k / 3)) ^ 3 * ((1 + k * u + q * (u ^ 2 - 1 / 3)) / 2) =
    s ^ 3 * ((-k ^ 3 / 54 + k ^ 3 * q / 162) * u ^ 0
      + (k ^ 2 / 6 - k ^ 2 * q / 18 - k ^ 4 / 54) * u ^ 1
      + (-k / 2 + k * q / 6 + k ^ 3 / 6 - k ^ 3 * q / 54) * u ^ 2
      + (1 / 2 - q / 6 - k ^ 2 / 2 + k ^ 2 * q / 6) * u ^ 3
      + (k / 2 - k * q / 2) * u ^ 4 + (q / 2) * u ^ 5))]
  rw [intervalIntegral.integral_const_mul, integral_poly5]
  ring

-- VOI envelope under named hypotheses; clair linear in q.
theorem voi_envelope {clair value : ℝ → ℝ} {c₀ c w s k q xstar : ℝ}
    (hclair : ∀ qq, clair qq = c₀ + c * qq)
    (hvalue : HasDerivAt value (-(w * s * ((tOf k s xstar) ^ 2 - 1) ^ 2 / 24)) q) :
    HasDerivAt (fun qq => clair qq - value qq)
      (c + w * s * ((tOf k s xstar) ^ 2 - 1) ^ 2 / 24) q := by
  have hc : HasDerivAt clair c q := by
    have : clair = fun qq => c₀ + c * qq := funext hclair
    rw [this]
    simpa using ((hasDerivAt_id q).const_mul c).const_add c₀
  convert hc.sub hvalue using 1
  ring

end

end QuadraticDensityCap
