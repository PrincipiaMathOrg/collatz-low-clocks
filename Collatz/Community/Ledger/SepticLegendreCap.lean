import Mathlib

/-!
Septic Legendre cap law (thinking-g): exact `F`, `R`, six-region sign,
moments through `p = 8`, and the endpoint bound for
`B7(u) = u^7 - 21u^5/13 + 105u^3/143 - 35u/429 = (16/429) P7(u)`.
Abstract polynomial package only; Gamma/persistence not claimed.
-/

namespace SepticLegendreCap

open intervalIntegral

noncomputable def B7 (u : ℝ) : ℝ :=
  u^7 - 21*u^5/13 + 105*u^3/143 - 35*u/429

noncomputable def F (t : ℝ) : ℝ :=
  5/6864 - 35*t^2/1716 + 105*t^4/1144 - 7*t^6/52 + t^8/16

noncomputable def R (t : ℝ) : ℝ :=
  t * (t^2 - 1)^2 * (t^4/144 - 5*t^2/936 + 5/6864)

theorem hasDerivAt_F (t : ℝ) : HasDerivAt F (B7 t / 2) t := by
  have h := (((hasDerivAt_const t (5/6864 : ℝ)).sub
    ((hasDerivAt_pow 2 t).const_mul (35/1716 : ℝ))).add
    ((hasDerivAt_pow 4 t).const_mul (105/1144 : ℝ))).sub
    ((hasDerivAt_pow 6 t).const_mul (7/52 : ℝ)) |>.add
    ((hasDerivAt_pow 8 t).const_mul (1/16 : ℝ))
  convert h using 1
  · ext x
    unfold F
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · unfold B7
    ring

theorem hasDerivAt_R (t : ℝ) : HasDerivAt R (F t) t := by
  have hA : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
  have hB := ((hasDerivAt_pow 2 t).sub_const (1 : ℝ)).pow 2
  have hC := (((hasDerivAt_pow 4 t).const_mul (1/144 : ℝ)).sub
    ((hasDerivAt_pow 2 t).const_mul (5/936 : ℝ))).add
    (hasDerivAt_const t (5/6864 : ℝ))
  have h := (hA.mul hB).mul hC
  convert h using 1
  · ext x
    unfold R
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · unfold F
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring

theorem F_one : F 1 = 0 := by norm_num [F]
theorem F_neg_one : F (-1) = 0 := by norm_num [F]
theorem R_zero : R 0 = 0 := by norm_num [R]
theorem R_one : R 1 = 0 := by norm_num [R]
theorem R_neg_one : R (-1) = 0 := by norm_num [R]

theorem continuous_B7 : Continuous B7 := by
  unfold B7
  fun_prop

theorem continuous_F : Continuous F := by
  unfold F
  fun_prop

theorem integral_B7_half (t : ℝ) :
    ∫ u in (-1)..t, B7 u / 2 = F t := by
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_F x)
    ((continuous_B7.div_const 2).intervalIntegrable (-1) t)
  rw [h, F_neg_one, sub_zero]

theorem integral_F (t : ℝ) :
    ∫ u in (-1)..t, F u = R t := by
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_R x)
    (continuous_F.intervalIntegrable (-1) t)
  rw [h, R_neg_one, sub_zero]

theorem B7_one : B7 1 = 16/429 := by norm_num [B7]
theorem B7_neg_one : B7 (-1) = -16/429 := by norm_num [B7]

/-- Quartic factor of `R`, in `s = t^2`. -/
noncomputable def Q (s : ℝ) : ℝ := s^2/144 - 5*s/936 + 5/6864

theorem Q_eq (s : ℝ) : Q s = (143*s^2 - 110*s + 15) / 20592 := by
  unfold Q; ring

/-- Exact roots of the quartic factor. -/
noncomputable def s₁ : ℝ := (55 - 4 * Real.sqrt 55) / 143
noncomputable def s₂ : ℝ := (55 + 4 * Real.sqrt 55) / 143

theorem Q_factor (s : ℝ) : Q s = 143 * (s - s₁) * (s - s₂) / 20592 := by
  rw [Q_eq]
  unfold s₁ s₂
  have h : (Real.sqrt 55)^2 = 55 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h]

theorem s₁_pos : 0 < s₁ := by
  unfold s₁
  have h : Real.sqrt 55 < 55/4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem s₁_lt_s₂ : s₁ < s₂ := by
  unfold s₁ s₂
  have h : (0:ℝ) < Real.sqrt 55 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem s₂_lt_one : s₂ < 1 := by
  unfold s₂
  have h : Real.sqrt 55 < 22 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Rational brackets for the sign-change points `|t| = sqrt sᵢ`. -/
theorem sqrt_s₁_bracket : 4209/10000 < Real.sqrt s₁ ∧ Real.sqrt s₁ < 4210/10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    unfold s₁
    have h : Real.sqrt 55 < 74162/10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 143)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    unfold s₁
    have h : 7416/1000 < Real.sqrt 55 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 143)]
    nlinarith

theorem sqrt_s₂_bracket : 7694/10000 < Real.sqrt s₂ ∧ Real.sqrt s₂ < 7695/10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    unfold s₂
    have h : 7416/1000 < Real.sqrt 55 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 143)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    unfold s₂
    have h : Real.sqrt 55 < 7417/1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 143)]
    nlinarith

/-- Sign of `R` on `(-1,1)`: `sign R = sign t * sign Q(t^2)`, with
`Q` positive outside `[s₁,s₂]` and negative inside: six regions. -/
theorem R_sign {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) (ht0 : t ≠ 0) :
    (0 < R t ↔ (0 < t ∧ (t^2 < s₁ ∨ s₂ < t^2))
      ∨ (t < 0 ∧ s₁ < t^2 ∧ t^2 < s₂)) ∧
    (R t < 0 ↔ (0 < t ∧ s₁ < t^2 ∧ t^2 < s₂)
      ∨ (t < 0 ∧ (t^2 < s₁ ∨ s₂ < t^2))) := by
  have ht2 : t^2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact abs_lt.mpr ht
  have hsq : (0:ℝ) < (t^2 - 1)^2 :=
    sq_pos_of_ne_zero (ne_of_lt (by linarith))
  have hC : (0:ℝ) < 143 * (t^2 - 1)^2 / 20592 := by positivity
  have hR : R t = (143 * (t^2 - 1)^2 / 20592)
      * (t * ((t^2 - s₁) * (t^2 - s₂))) := by
    unfold R
    have hQ : t^4/144 - 5*t^2/936 + 5/6864 = Q (t^2) := by
      unfold Q; ring
    rw [hQ, Q_factor]
    ring
  set P : ℝ := (t^2 - s₁) * (t^2 - s₂) with hPdef
  have hPpos : (t^2 < s₁ ∨ s₂ < t^2) → 0 < P := by
    intro h
    rw [hPdef]
    rcases h with h | h
    · apply mul_pos_of_neg_of_neg <;> linarith [s₁_lt_s₂]
    · apply mul_pos <;> linarith [s₁_lt_s₂]
  have hPneg : s₁ < t^2 → t^2 < s₂ → P < 0 := by
    intro h1 h2
    rw [hPdef]
    apply mul_neg_of_pos_of_neg <;> linarith
  have hPpos_inv : 0 < P → t^2 < s₁ ∨ s₂ < t^2 := by
    intro h
    by_contra hcon
    push_neg at hcon
    have : P ≤ 0 := by
      rw [hPdef]
      apply mul_nonpos_of_nonneg_of_nonpos <;> linarith
    linarith
  have hPneg_inv : P < 0 → s₁ < t^2 ∧ t^2 < s₂ := by
    intro h
    constructor
    · by_contra hcon
      push_neg at hcon
      have : (0:ℝ) ≤ P := by
        rw [hPdef]
        apply mul_nonneg_of_nonpos_of_nonpos <;> linarith [s₁_lt_s₂]
      linarith
    · by_contra hcon
      push_neg at hcon
      have : (0:ℝ) ≤ P := by
        rw [hPdef]
        apply mul_nonneg <;> linarith [s₁_lt_s₂]
      linarith
  have htpos_or_neg : 0 < t ∨ t < 0 := lt_or_gt_of_ne (Ne.symm ht0)
  constructor
  · constructor
    · intro h
      rw [hR] at h
      have hprod : 0 < t * P := pos_of_mul_pos_right h (le_of_lt hC)
      rcases htpos_or_neg with htpos | htneg
      · exact Or.inl ⟨htpos, hPpos_inv (pos_of_mul_pos_right hprod (le_of_lt htpos))⟩
      · have hP : P < 0 := by
          by_contra hcon
          push_neg at hcon
          have : t * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt htneg) hcon
          linarith
        exact Or.inr ⟨htneg, hPneg_inv hP⟩
    · intro h
      rw [hR]
      apply mul_pos hC
      rcases h with ⟨htpos, hcase⟩ | ⟨htneg, h1, h2⟩
      · exact mul_pos htpos (hPpos hcase)
      · exact mul_pos_of_neg_of_neg htneg (hPneg h1 h2)
  · constructor
    · intro h
      rw [hR] at h
      have hprod : t * P < 0 := by
        by_contra hcon
        push_neg at hcon
        have : (0:ℝ) ≤ (143 * (t^2 - 1)^2 / 20592) * (t * P) :=
          mul_nonneg (le_of_lt hC) hcon
        linarith
      rcases htpos_or_neg with htpos | htneg
      · have hP : P < 0 := by
          by_contra hcon
          push_neg at hcon
          have : (0:ℝ) ≤ t * P := mul_nonneg (le_of_lt htpos) hcon
          linarith
        exact Or.inl ⟨htpos, hPneg_inv hP⟩
      · have hP : 0 < P := by
          by_contra hcon
          push_neg at hcon
          have : (0:ℝ) ≤ t * P :=
            mul_nonneg_of_nonpos_of_nonpos (le_of_lt htneg) hcon
          linarith
        exact Or.inr ⟨htneg, hPpos_inv hP⟩
    · intro h
      rw [hR]
      apply mul_neg_of_pos_of_neg hC
      rcases h with ⟨htpos, h1, h2⟩ | ⟨htneg, hcase⟩
      · exact mul_neg_of_pos_of_neg htpos (hPneg h1 h2)
      · exact mul_neg_of_neg_of_pos htneg (hPpos hcase)

theorem moment_0 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^0 * (B7 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-35/1716) * u^2 + (105/1144) * u^4 + (-7/52) * u^6 + (1/16) * u^8)
      ((u - k/3)^0 * (B7 u / 2)) u := by
    intro u
    have h := (((((hasDerivAt_pow 2 u).const_mul (-35/1716 : ℝ)).add ((hasDerivAt_pow 4 u).const_mul (105/1144 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-7/52 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (1/16 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^0 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num

theorem moment_1 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^1 * (B7 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (35*k/5148) * u^2 + (-35/2574) * u^3 + (-35*k/1144) * u^4 + (21/286) * u^5 + (7*k/156) * u^6 + (-3/26) * u^7 + (-k/48) * u^8 + (1/18) * u^9)
      ((u - k/3)^1 * (B7 u / 2)) u := by
    intro u
    have h := (((((((((hasDerivAt_pow 2 u).const_mul (35*k/5148 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-35/2574 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-35*k/1144 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (21/286 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (7*k/156 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-3/26 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-k/48 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (1/18 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^1 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num
  ring

theorem moment_2 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^2 * (B7 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-35*k^2/15444) * u^2 + (35*k/3861) * u^3 + (35*k^2/3432 - 35/3432) * u^4 + (-7*k/143) * u^5 + (35/572 - 7*k^2/468) * u^6 + (k/13) * u^7 + (k^2/144 - 21/208) * u^8 + (-k/27) * u^9 + (1/20) * u^10)
      ((u - k/3)^2 * (B7 u / 2)) u := by
    intro u
    have h := ((((((((((hasDerivAt_pow 2 u).const_mul (-35*k^2/15444 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (35*k/3861 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (35*k^2/3432 - 35/3432 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-7*k/143 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (35/572 - 7*k^2/468 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (k/13 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (k^2/144 - 21/208 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-k/27 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (1/20 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^2 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num
  ring

theorem moment_3 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^3 * (B7 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (35*k^3/46332) * u^2 + (-35*k^2/7722) * u^3 + (-35*k^3/10296 + 35*k/3432) * u^4 + (7*k^2/286 - 7/858) * u^5 + (7*k^3/1404 - 35*k/572) * u^6 + (15/286 - k^2/26) * u^7 + (-k^3/432 + 21*k/208) * u^8 + (k^2/54 - 7/78) * u^9 + (-k/20) * u^10 + (1/22) * u^11)
      ((u - k/3)^3 * (B7 u / 2)) u := by
    intro u
    have h := (((((((((((hasDerivAt_pow 2 u).const_mul (35*k^3/46332 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-35*k^2/7722 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-35*k^3/10296 + 35*k/3432 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (7*k^2/286 - 7/858 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (7*k^3/1404 - 35*k/572 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (15/286 - k^2/26 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-k^3/432 + 21*k/208 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (k^2/54 - 7/78 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-k/20 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (1/22 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^3 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num
  ring

theorem moment_4 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^4 * (B7 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-35*k^4/138996) * u^2 + (70*k^3/34749) * u^3 + (35*k^4/30888 - 35*k^2/5148) * u^4 + (-14*k^3/1287 + 14*k/1287) * u^5 + (-7*k^4/4212 + 35*k^2/858 - 35/5148) * u^6 + (2*k^3/117 - 10*k/143) * u^7 + (k^4/1296 - 7*k^2/104 + 105/2288) * u^8 + (-2*k^3/243 + 14*k/117) * u^9 + (k^2/30 - 21/260) * u^10 + (-2*k/33) * u^11 + (1/24) * u^12)
      ((u - k/3)^4 * (B7 u / 2)) u := by
    intro u
    have h := ((((((((((((hasDerivAt_pow 2 u).const_mul (-35*k^4/138996 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (70*k^3/34749 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (35*k^4/30888 - 35*k^2/5148 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-14*k^3/1287 + 14*k/1287 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-7*k^4/4212 + 35*k^2/858 - 35/5148 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (2*k^3/117 - 10*k/143 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (k^4/1296 - 7*k^2/104 + 105/2288 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-2*k^3/243 + 14*k/117 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (k^2/30 - 21/260 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-2*k/33 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (1/24 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^4 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num
  ring

theorem moment_5 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^5 * (B7 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (35*k^5/416988) * u^2 + (-175*k^4/208494) * u^3 + (-35*k^5/92664 + 175*k^3/46332) * u^4 + (35*k^4/7722 - 35*k^2/3861) * u^5 + (7*k^5/12636 - 175*k^3/7722 + 175*k/15444) * u^6 + (-5*k^4/702 + 25*k^2/429 - 5/858) * u^7 + (-k^5/3888 + 35*k^3/936 - 175*k/2288) * u^8 + (5*k^4/1458 - 35*k^2/351 + 35/858) * u^9 + (-k^3/54 + 7*k/52) * u^10 + (5*k^2/99 - 21/286) * u^11 + (-5*k/72) * u^12 + (1/26) * u^13)
      ((u - k/3)^5 * (B7 u / 2)) u := by
    intro u
    have h := (((((((((((((hasDerivAt_pow 2 u).const_mul (35*k^5/416988 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-175*k^4/208494 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-35*k^5/92664 + 175*k^3/46332 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (35*k^4/7722 - 35*k^2/3861 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (7*k^5/12636 - 175*k^3/7722 + 175*k/15444 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-5*k^4/702 + 25*k^2/429 - 5/858 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-k^5/3888 + 35*k^3/936 - 175*k/2288 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (5*k^4/1458 - 35*k^2/351 + 35/858 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-k^3/54 + 7*k/52 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (5*k^2/99 - 21/286 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (-5*k/72 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (1/26 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^5 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num
  ring

theorem moment_6 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^6 * (B7 u / 2) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-35*k^6/1250964) * u^2 + (35*k^5/104247) * u^3 + (35*k^6/277992 - 175*k^4/92664) * u^4 + (-7*k^5/3861 + 70*k^3/11583) * u^5 + (-7*k^6/37908 + 175*k^4/15444 - 175*k^2/15444) * u^6 + (k^5/351 - 50*k^3/1287 + 5*k/429) * u^7 + (k^6/11664 - 35*k^4/1872 + 175*k^2/2288 - 35/6864) * u^8 + (-k^5/729 + 70*k^3/1053 - 35*k/429) * u^9 + (k^4/108 - 7*k^2/52 + 21/572) * u^10 + (-10*k^3/297 + 21*k/143) * u^11 + (5*k^2/72 - 7/104) * u^12 + (-k/13) * u^13 + (1/28) * u^14)
      ((u - k/3)^6 * (B7 u / 2)) u := by
    intro u
    have h := ((((((((((((((hasDerivAt_pow 2 u).const_mul (-35*k^6/1250964 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (35*k^5/104247 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (35*k^6/277992 - 175*k^4/92664 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-7*k^5/3861 + 70*k^3/11583 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-7*k^6/37908 + 175*k^4/15444 - 175*k^2/15444 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (k^5/351 - 50*k^3/1287 + 5*k/429 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (k^6/11664 - 35*k^4/1872 + 175*k^2/2288 - 35/6864 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-k^5/729 + 70*k^3/1053 - 35*k/429 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (k^4/108 - 7*k^2/52 + 21/572 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-10*k^3/297 + 21*k/143 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (5*k^2/72 - 7/104 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (-k/13 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (1/28 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^6 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num
  ring

theorem moment_7 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^7 * (B7 u / 2) = 256/2760615 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (35*k^7/3752892) * u^2 + (-245*k^6/1876446) * u^3 + (-35*k^7/833976 + 245*k^5/277992) * u^4 + (49*k^6/69498 - 245*k^4/69498) * u^5 + (7*k^7/113724 - 245*k^5/46332 + 1225*k^3/138996) * u^6 + (-7*k^6/6318 + 175*k^4/7722 - 35*k^2/2574) * u^7 + (-k^7/34992 + 49*k^5/5616 - 1225*k^3/20592 + 245*k/20592) * u^8 + (7*k^6/13122 - 245*k^4/6318 + 245*k^2/2574 - 35/7722) * u^9 + (-7*k^5/1620 + 49*k^3/468 - 49*k/572) * u^10 + (35*k^4/1782 - 49*k^2/286 + 105/3146) * u^11 + (-35*k^3/648 + 49*k/312) * u^12 + (7*k^2/78 - 21/338) * u^13 + (-k/12) * u^14 + (1/30) * u^15)
      ((u - k/3)^7 * (B7 u / 2)) u := by
    intro u
    have h := (((((((((((((((hasDerivAt_pow 2 u).const_mul (35*k^7/3752892 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (-245*k^6/1876446 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (-35*k^7/833976 + 245*k^5/277992 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (49*k^6/69498 - 245*k^4/69498 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (7*k^7/113724 - 245*k^5/46332 + 1225*k^3/138996 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (-7*k^6/6318 + 175*k^4/7722 - 35*k^2/2574 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (-k^7/34992 + 49*k^5/5616 - 1225*k^3/20592 + 245*k/20592 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (7*k^6/13122 - 245*k^4/6318 + 245*k^2/2574 - 35/7722 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (-7*k^5/1620 + 49*k^3/468 - 49*k/572 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (35*k^4/1782 - 49*k^2/286 + 105/3146 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (-35*k^3/648 + 49*k/312 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (7*k^2/78 - 21/338 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (-k/12 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (1/30 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^7 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num
  ring

theorem moment_8 (k : ℝ) :
    ∫ u in (-1)..1, (u - k/3)^8 * (B7 u / 2) = -2048*k/8281845 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => (-35*k^8/11258676) * u^2 + (140*k^7/2814669) * u^3 + (35*k^8/2501928 - 245*k^6/625482) * u^4 + (-28*k^7/104247 + 196*k^5/104247) * u^5 + (-7*k^8/341172 + 245*k^6/104247 - 1225*k^4/208494) * u^6 + (4*k^7/9477 - 140*k^5/11583 + 140*k^3/11583) * u^7 + (k^8/104976 - 49*k^6/12636 + 1225*k^4/30888 - 245*k^2/15444) * u^8 + (-4*k^7/19683 + 196*k^5/9477 - 980*k^3/11583 + 140*k/11583) * u^9 + (7*k^6/3645 - 49*k^4/702 + 49*k^2/429 - 7/1716) * u^10 + (-28*k^5/2673 + 196*k^3/1287 - 140*k/1573) * u^11 + (35*k^4/972 - 49*k^2/234 + 35/1144) * u^12 + (-28*k^3/351 + 28*k/169) * u^13 + (k^2/9 - 3/52) * u^14 + (-4*k/45) * u^15 + (1/32) * u^16)
      ((u - k/3)^8 * (B7 u / 2)) u := by
    intro u
    have h := ((((((((((((((((hasDerivAt_pow 2 u).const_mul (-35*k^8/11258676 : ℝ)).add ((hasDerivAt_pow 3 u).const_mul (140*k^7/2814669 : ℝ))).add ((hasDerivAt_pow 4 u).const_mul (35*k^8/2501928 - 245*k^6/625482 : ℝ))).add ((hasDerivAt_pow 5 u).const_mul (-28*k^7/104247 + 196*k^5/104247 : ℝ))).add ((hasDerivAt_pow 6 u).const_mul (-7*k^8/341172 + 245*k^6/104247 - 1225*k^4/208494 : ℝ))).add ((hasDerivAt_pow 7 u).const_mul (4*k^7/9477 - 140*k^5/11583 + 140*k^3/11583 : ℝ))).add ((hasDerivAt_pow 8 u).const_mul (k^8/104976 - 49*k^6/12636 + 1225*k^4/30888 - 245*k^2/15444 : ℝ))).add ((hasDerivAt_pow 9 u).const_mul (-4*k^7/19683 + 196*k^5/9477 - 980*k^3/11583 + 140*k/11583 : ℝ))).add ((hasDerivAt_pow 10 u).const_mul (7*k^6/3645 - 49*k^4/702 + 49*k^2/429 - 7/1716 : ℝ))).add ((hasDerivAt_pow 11 u).const_mul (-28*k^5/2673 + 196*k^3/1287 - 140*k/1573 : ℝ))).add ((hasDerivAt_pow 12 u).const_mul (35*k^4/972 - 49*k^2/234 + 35/1144 : ℝ))).add ((hasDerivAt_pow 13 u).const_mul (-28*k^3/351 + 28*k/169 : ℝ))).add ((hasDerivAt_pow 14 u).const_mul (k^2/9 - 3/52 : ℝ))).add ((hasDerivAt_pow 15 u).const_mul (-4*k/45 : ℝ))).add ((hasDerivAt_pow 16 u).const_mul (1/32 : ℝ)))
    convert h using 1
    unfold B7
    ring
  have hcont : Continuous fun u => (u - k/3)^8 * (B7 u / 2) := by
    have hB := continuous_B7
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num
  ring

/-- Endpoint bound: `|B7 t| ≤ 16/429` on `[-1,1]`, via
`256 - s·g(s)^2 = (1-s)·H(s)` for `s = t^2`,
`g(s) = 429s^3 - 693s^2 + 315s - 35`, and a degree-14 Bernstein
representation of `H` with all coefficients positive. -/
theorem B7_abs_le {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    |B7 t| ≤ 16/429 := by
  set s : ℝ := t^2 with hs
  have hs0 : (0:ℝ) ≤ s := sq_nonneg t
  have hs1 : s ≤ 1 := by
    rw [hs, sq_le_one_iff_abs_le_one]
    exact abs_le.mpr ht
  have hH : (0:ℝ) ≤ 184041*s^6 - 410553*s^5 + 339966*s^4 - 126654*s^3
      + 21081*s^2 - 969*s + 256 := by
    have hid : 184041*s^6 - 410553*s^5 + 339966*s^4 - 126654*s^3
        + 21081*s^2 - 969*s + 256 = 256 * s^0 * (1-s)^14 + 2615 * s^1 * (1-s)^13 + 31780 * s^2 * (1-s)^12 + 143920 * s^3 * (1-s)^11 + 317240 * s^4 * (1-s)^10 + 480634 * s^5 * (1-s)^9 + 846384 * s^6 * (1-s)^8 + 1604460 * s^7 * (1-s)^7 + 2130216 * s^8 * (1-s)^6 + 1695463 * s^9 * (1-s)^5 + 748748 * s^10 * (1-s)^4 + 171724 * s^11 * (1-s)^3 + 44800 * s^12 * (1-s)^2 + 27776 * s^13 * (1-s)^1 + 7168 * s^14 * (1-s)^0 := by ring
    rw [hid]
    positivity
  have hkey : s * (429*s^3 - 693*s^2 + 315*s - 35)^2 ≤ 256 := by
    have hid : 256 - s * (429*s^3 - 693*s^2 + 315*s - 35)^2
        = (1 - s) * (184041*s^6 - 410553*s^5 + 339966*s^4 - 126654*s^3
          + 21081*s^2 - 969*s + 256) := by ring
    have : (0:ℝ) ≤ (1 - s) * (184041*s^6 - 410553*s^5 + 339966*s^4
        - 126654*s^3 + 21081*s^2 - 969*s + 256) :=
      mul_nonneg (by linarith) hH
    linarith
  have hB : B7 t = t * (429*s^3 - 693*s^2 + 315*s - 35) / 429 := by
    unfold B7
    rw [hs]
    ring
  rw [hB]
  rw [abs_div]
  have hsq : (t * (429*s^3 - 693*s^2 + 315*s - 35))^2 ≤ 16^2 := by
    have : (t * (429*s^3 - 693*s^2 + 315*s - 35))^2
        = s * (429*s^3 - 693*s^2 + 315*s - 35)^2 := by
      rw [hs]; ring
    rw [this]
    linarith [hkey]
  have habs : |t * (429*s^3 - 693*s^2 + 315*s - 35)| ≤ 16 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 16)]
    rwa [sq_abs] 
  rw [abs_of_pos (by norm_num : (0:ℝ) < 429)]
  gcongr

/-- a-only positivity range. -/
theorem a_B7_pos_iff {a : ℝ} :
    (∀ t ∈ Set.Icc (-1) 1, 0 ≤ 1 + a * B7 t) ↔ |a| ≤ 429/16 := by
  constructor
  · intro h
    by_cases ha : 0 ≤ a
    · have h1 := h (-1) (by norm_num)
      rw [B7_neg_one] at h1
      rw [abs_of_nonneg ha]
      linarith
    · have h1 := h 1 (by norm_num)
      rw [B7_one] at h1
      rw [abs_of_neg (lt_of_not_ge ha)]
      linarith
  · intro ha t ht
    have hB := B7_abs_le ht
    have : |a * B7 t| ≤ 1 := by
      rw [abs_mul]
      calc |a| * |B7 t| ≤ (429/16) * (16/429) :=
            mul_le_mul ha hB (abs_nonneg _) (by positivity)
        _ = 1 := by norm_num
    have := neg_abs_le (a * B7 t)
    linarith

end SepticLegendreCap
