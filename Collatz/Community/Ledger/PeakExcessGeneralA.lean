import Mathlib

namespace PeakExcessGeneralA

noncomputable section

def blockVal (P f v : ℝ) : ℝ := P * v + (1 - P) * f

def beta4 (P1 f1 P2 f2 P3 f3 P4 f4 : ℝ) : ℝ :=
  blockVal P4 f4 (blockVal P3 f3 (blockVal P2 f2 (blockVal P1 f1 0)))

/-- CDEA, general `a = r-s`, `d = t+a`, `r = s+a`, `k = s+d`. -/
def cdea (a s δ d : ℕ) (c : ℝ) : ℝ :=
  beta4 ((1/2 : ℝ)^(s+δ)) c ((3/2 : ℝ)^d) (-c) ((3/2 : ℝ)^s) 2 ((1/2 : ℝ)^a) (-2)

def acde (a s δ d i : ℕ) (c : ℝ) : ℝ :=
  beta4 ((1/2 : ℝ)^(s+a-i)) (-2) ((1/2 : ℝ)^(i+δ)) c
    ((3/2 : ℝ)^(s+d-i)) (-c) ((3/2 : ℝ)^i) 2

def deac (a s δ d i : ℕ) (c : ℝ) : ℝ :=
  beta4 ((3/2 : ℝ)^(s+d-i)) (-c) ((3/2 : ℝ)^i) 2
    ((1/2 : ℝ)^(s+a-i)) (-2) ((1/2 : ℝ)^(i+δ)) c

def eacd (a s δ d i : ℕ) (c : ℝ) : ℝ :=
  beta4 ((3/2 : ℝ)^i) 2 ((1/2 : ℝ)^(s+a-i)) (-2)
    ((1/2 : ℝ)^(i+δ)) c ((3/2 : ℝ)^(s+d-i)) (-c)

def qq (a : ℕ) : ℝ := (1/2 : ℝ)^a
def ppow (a : ℕ) : ℝ := (3/2 : ℝ)^a
def Cval (a : ℕ) : ℝ := 2 * qq a * (ppow a - 1)
def Vv (s : ℕ) : ℝ := (3/2 : ℝ)^s
def Uu (d : ℕ) : ℝ := (3/2 : ℝ)^d
def ww (a s δ : ℕ) : ℝ := (1/2 : ℝ)^(s+a+δ)
def WW (a s δ d : ℕ) : ℝ := Uu d * ww a s δ
def Xi (a s i : ℕ) : ℝ := qq a * (1/2 : ℝ)^s / (1/2 : ℝ)^i
def Yi (δ i : ℕ) : ℝ := (1/2 : ℝ)^(i+δ)
def pp (s i : ℕ) : ℝ := (3/2 : ℝ)^i / Vv s

theorem xi_eq (a s i : ℕ) (hi : i ≤ s + a) :
    Xi a s i = (1/2 : ℝ)^(s+a-i) := by
  unfold Xi qq
  rw [div_eq_iff (by positivity : ((1/2:ℝ)^i) ≠ 0), ← pow_add, ← pow_add]
  congr 1
  omega

theorem dpow_eq (s d i : ℕ) (hi : i ≤ s + d) :
    (3/2 : ℝ)^(s+d-i) = Vv s * Uu d / (3/2 : ℝ)^i := by
  unfold Vv Uu
  rw [eq_div_iff (by positivity : ((3/2:ℝ)^i) ≠ 0), ← pow_add, ← pow_add]
  congr 1
  omega

theorem gap_acde (a s δ d i : ℕ) (hi1 : i ≤ s + a) (hi2 : i ≤ s + d) (c : ℝ) :
    (cdea a s δ d c - acde a s δ d i c) / Vv s =
      (Yi δ i * Uu d - WW a s δ d + 2 * Uu d * qq a - 2 * Uu d - qq a + pp s i) * c
        + (2 * pp s i - 2 * qq a + 2 * (1 - Xi a s i) * Yi δ i * Uu d
          - 4 * (1 - qq a) / Vv s) := by
  unfold cdea acde beta4 blockVal WW ww Yi pp
  rw [← xi_eq a s i hi1, dpow_eq s d i hi2]
  have h1 : (1/2 : ℝ)^(s+δ) = (1/2)^s * (1/2)^δ := pow_add _ _ _
  have h2 : (1/2 : ℝ)^(i+δ) = (1/2)^i * (1/2)^δ := pow_add _ _ _
  have h3 : (1/2 : ℝ)^(s+a+δ) = (1/2)^s * qq a * (1/2)^δ := by
    unfold qq; rw [pow_add, pow_add]
  rw [h1, h2, h3]
  unfold Xi Vv Uu qq
  field_simp
  ring

theorem gap_deac (a s δ d i : ℕ) (hi1 : i ≤ s + a) (hi2 : i ≤ s + d) (c : ℝ) :
    (cdea a s δ d c - deac a s δ d i c) / Vv s =
      (-2 * WW a s δ d + 2 * Uu d * qq a - qq a + ww a s δ * pp s i
        + (Yi δ i - 1) / Vv s) * c
        + (-2 * qq a + 2 * ww a s δ * pp s i
          + (2 * Yi δ i - 4 * ww a s δ + 4 * qq a - 2) / Vv s) := by
  unfold cdea deac beta4 blockVal WW ww Yi pp
  rw [← xi_eq a s i hi1, dpow_eq s d i hi2]
  have h1 : (1/2 : ℝ)^(s+δ) = (1/2)^s * (1/2)^δ := pow_add _ _ _
  have h2 : (1/2 : ℝ)^(i+δ) = (1/2)^i * (1/2)^δ := pow_add _ _ _
  have h3 : (1/2 : ℝ)^(s+a+δ) = (1/2)^s * qq a * (1/2)^δ := by
    unfold qq; rw [pow_add, pow_add]
  rw [h1, h2, h3]
  unfold Xi Vv Uu qq
  field_simp
  ring

theorem gap_eacd (a s δ d i : ℕ) (hi1 : i ≤ s + a) (hi2 : i ≤ s + d) (c : ℝ) :
    (cdea a s δ d c - eacd a s δ d i c) / Vv s =
      (-WW a s δ d + 2 * Uu d * qq a - qq a
        + Yi δ i * Uu d / (3/2 : ℝ)^i - 2 * Uu d / (3/2 : ℝ)^i + 1 / Vv s) * c
        + (2 * WW a s δ d + 2 * Yi δ i * Uu d / (3/2 : ℝ)^i
          - 4 * WW a s δ d / (3/2 : ℝ)^i - 2 * qq a
          + 4 * qq a / Vv s - 2 / Vv s) := by
  unfold cdea eacd beta4 blockVal WW ww Yi
  rw [← xi_eq a s i hi1, dpow_eq s d i hi2]
  have h1 : (1/2 : ℝ)^(s+δ) = (1/2)^s * (1/2)^δ := pow_add _ _ _
  have h2 : (1/2 : ℝ)^(i+δ) = (1/2)^i * (1/2)^δ := pow_add _ _ _
  have h3 : (1/2 : ℝ)^(s+a+δ) = (1/2)^s * qq a * (1/2)^δ := by
    unfold qq; rw [pow_add, pow_add]
  rw [h1, h2, h3]
  unfold Xi Vv Uu qq
  field_simp
  ring

def gapA (a s δ d i : ℕ) (c : ℝ) : ℝ := (cdea a s δ d c - acde a s δ d i c) / Vv s
def gapD (a s δ d i : ℕ) (c : ℝ) : ℝ := (cdea a s δ d c - deac a s δ d i c) / Vv s
def gapE (a s δ d i : ℕ) (c : ℝ) : ℝ := (cdea a s δ d c - eacd a s δ d i c) / Vv s

def peakScaled (a s δ d : ℕ) : ℝ :=
  sSup {x | ∃ c ∈ Set.Icc (0:ℝ) 2,
    x = (Finset.range (min (s+a) (s+d) + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun i => min (gapA a s δ d i c)
        (min (gapD a s δ d i c) (gapE a s δ d i c)))}

theorem qq_pos (a : ℕ) : 0 < qq a := by unfold qq; positivity
theorem ppow_pos (a : ℕ) : 0 < ppow a := by unfold ppow; positivity
theorem Vv_pos (s : ℕ) : 0 < Vv s := by unfold Vv; positivity
theorem Uu_pos (d : ℕ) : 0 < Uu d := by unfold Uu; positivity
theorem ww_pos (a s δ : ℕ) : 0 < ww a s δ := by unfold ww; positivity

theorem xi_self (a s : ℕ) : Xi a s s = qq a := by
  unfold Xi; field_simp
theorem xi_r (a s : ℕ) : Xi a s (s+a) = 1 := by
  rw [xi_eq a s (s+a) (by omega)]
  simp
theorem yi_r (a s δ : ℕ) : Yi δ (s+a) = ww a s δ := by
  unfold Yi ww
  rfl
theorem yi_self (a s δ : ℕ) : Yi δ s = ww a s δ / qq a := by
  unfold Yi ww qq
  rw [pow_add, pow_add]
  field_simp
  ring
theorem pp_self (s : ℕ) : pp s s = 1 := by unfold pp Vv; field_simp
theorem pp_r (a s : ℕ) : pp s (s+a) = ppow a := by
  unfold pp Vv ppow
  rw [pow_add]
  field_simp

theorem gapD_self (a s δ d : ℕ) (c : ℝ) :
    gapD a s δ d s c =
      (-2 * WW a s δ d + 2 * Uu d * qq a - qq a + ww a s δ
        + (Yi δ s - 1) / Vv s) * c
        + (-2 * qq a + 2 * ww a s δ
          + (2 * Yi δ s - 4 * ww a s δ + 4 * qq a - 2) / Vv s) := by
  unfold gapD
  rw [gap_deac a s δ d s (by omega) (by omega) c, pp_self]
  ring

theorem gapA_self (a s δ d : ℕ) (c : ℝ) :
    gapA a s δ d s c =
      (Yi δ s * Uu d - WW a s δ d + 2 * Uu d * qq a - 2 * Uu d - qq a + 1) * c
        + (2 - 2 * qq a + 2 * (1 - qq a) * Yi δ s * Uu d
          - 4 * (1 - qq a) / Vv s) := by
  unfold gapA
  rw [gap_acde a s δ d s (by omega) (by omega) c, xi_self, pp_self]
  ring

theorem gapD_r (a s δ d : ℕ) (hd : a ≤ d) (c : ℝ) :
    gapD a s δ d (s+a) c =
      (-2 * WW a s δ d + 2 * Uu d * qq a - qq a + ww a s δ * ppow a
        + (ww a s δ - 1) / Vv s) * c
        + (-2 * qq a + 2 * ww a s δ * ppow a
          + (2 * ww a s δ - 4 * ww a s δ + 4 * qq a - 2) / Vv s) := by
  unfold gapD
  rw [gap_deac a s δ d (s+a) (by omega) (by omega) c, yi_r, pp_r]

theorem gapA_r (a s δ d : ℕ) (hd : a ≤ d) (c : ℝ) :
    gapA a s δ d (s+a) c =
      (-2 * (1 - qq a) * Uu d - qq a + ppow a) * c
        + (2 * (ppow a - qq a) - 4 * (1 - qq a) / Vv s) := by
  unfold gapA
  rw [gap_acde a s δ d (s+a) (by omega) (by omega) c, xi_r, yi_r, pp_r]
  unfold WW
  ring


theorem qq_le_half {a : ℕ} (ha : 1 ≤ a) : qq a ≤ 1/2 := by
  unfold qq
  calc (1/2 : ℝ)^a ≤ (1/2)^1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    _ = 1/2 := by norm_num

theorem ppow_ge {a : ℕ} (ha : 1 ≤ a) : 3/2 ≤ ppow a := by
  unfold ppow
  calc (3/2 : ℝ) = (3/2)^1 := by norm_num
    _ ≤ (3/2)^a := pow_le_pow_right₀ (by norm_num) ha

theorem qp_eq (a : ℕ) : qq a * ppow a = (3/4 : ℝ)^a := by
  unfold qq ppow
  rw [← mul_pow]
  norm_num

theorem C_ge_qq {a : ℕ} (ha : 1 ≤ a) : qq a ≤ Cval a := by
  unfold Cval
  have hq := qq_pos a
  have hp := ppow_ge ha
  nlinarith only [hq, hp]

theorem C_le {a : ℕ} : Cval a ≤ 2 * (1 - qq a) := by
  unfold Cval
  have h : qq a * ppow a ≤ 1 := by
    rw [qp_eq]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith only [h]

theorem V_ge_400 {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) : 400 ≤ Vv s := by
  unfold Vv
  calc (400:ℝ) ≤ (3/2)^15 := by norm_num
    _ ≤ (3/2)^s := pow_le_pow_right₀ (by norm_num) (by omega)

theorem Vq_ge_100 {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) :
    100 ≤ Vv s * qq a := by
  have h1 : (3/2 : ℝ)^(3*a+12) ≤ Vv s := by
    unfold Vv
    exact pow_le_pow_right₀ (by norm_num) hs
  have h2 : (3/2 : ℝ)^(3*a+12) * qq a = (27/16 : ℝ)^a * (3/2)^12 := by
    unfold qq
    rw [pow_add, pow_mul]
    have h : ((3/2 : ℝ)^3)^a * (1/2)^a = (27/16)^a := by
      rw [← mul_pow]
      norm_num
    calc ((3/2 : ℝ)^3)^a * (3/2)^12 * (1/2)^a
        = (((3/2)^3)^a * (1/2)^a) * (3/2)^12 := by ring
      _ = (27/16)^a * (3/2)^12 := by rw [h]
  have h3 : (1:ℝ) ≤ (27/16)^a := one_le_pow₀ (by norm_num)
  have h4 : (100:ℝ) ≤ (27/16 : ℝ)^a * (3/2)^12 := by
    have h5 : (100:ℝ) ≤ (3/2)^12 := by norm_num
    nlinarith only [h3, h5, pow_pos (show (0:ℝ) < 3/2 by norm_num) 12]
  have h6 := mul_le_mul_of_nonneg_right h1 (qq_pos a).le
  rw [h2] at h6
  linarith only [h4, h6]

theorem p_mul_100_le_V {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) :
    100 * ppow a ≤ Vv s := by
  have hV : Vv s = ppow a * (3/2 : ℝ)^(s-a) := by
    unfold Vv ppow
    rw [← pow_add]
    congr 1
    omega
  have h1 : (100:ℝ) ≤ (3/2 : ℝ)^(s-a) := by
    calc (100:ℝ) ≤ (3/2)^14 := by norm_num
      _ ≤ (3/2)^(s-a) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hV]
  nlinarith only [h1, ppow_pos a]

theorem ww_le {a s δ : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) (hδ : 2 ≤ δ) :
    ww a s δ ≤ qq a / 10000 := by
  have hw : ww a s δ = qq a * (1/2 : ℝ)^s * (1/2)^δ := by
    unfold ww qq
    rw [pow_add, pow_add]
    ring
  have h1 : (1/2 : ℝ)^s ≤ 1/32768 := by
    calc (1/2 : ℝ)^s ≤ (1/2)^15 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1/32768 := by norm_num
  have h2 : (1/2 : ℝ)^δ ≤ 1/4 := by
    calc (1/2 : ℝ)^δ ≤ (1/2)^2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ
      _ = 1/4 := by norm_num
  rw [hw]
  have hq := qq_pos a
  have hpos1 : (0:ℝ) ≤ (1/2)^s := by positivity
  have hpos2 : (0:ℝ) ≤ (1/2)^δ := by positivity
  nlinarith only [h1, h2, hq, hpos1, hpos2,
    mul_le_mul h1 h2 hpos2 (by norm_num : (0:ℝ) ≤ 1/32768)]

theorem yi_self_le {a s δ : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) (hδ : 2 ≤ δ) :
    Yi δ s ≤ 1/10000 := by
  unfold Yi
  calc (1/2 : ℝ)^(s+δ) ≤ (1/2)^17 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ 1/10000 := by norm_num

theorem invV_le {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) :
    1 / Vv s ≤ qq a / 100 := by
  rw [div_le_div_iff₀ (Vv_pos s) (by norm_num : (0:ℝ) < 100)]
  have h := Vq_ge_100 ha hs
  nlinarith only [h]


theorem min_le_pair {Sd Sa Id Ia c : ℝ} (hSd : 0 < Sd) (hSa : Sa < 0) :
    min (Sd * c + Id) (Sa * c + Ia) ≤ (Sd * Ia - Sa * Id) / (Sd - Sa) := by
  have hden : 0 < Sd - Sa := by linarith only [hSd, hSa]
  have h1 : min (Sd * c + Id) (Sa * c + Ia)
      ≤ ((-Sa) * (Sd * c + Id) + Sd * (Sa * c + Ia)) / (Sd - Sa) := by
    rw [le_div_iff₀ hden]
    have hm1 := min_le_left (Sd * c + Id) (Sa * c + Ia)
    have hm2 := min_le_right (Sd * c + Id) (Sa * c + Ia)
    have e1 := mul_le_mul_of_nonneg_left hm1 (neg_nonneg.mpr hSa.le)
    have e2 := mul_le_mul_of_nonneg_left hm2 hSd.le
    nlinarith only [e1, e2]
  have heq : ((-Sa) * (Sd * c + Id) + Sd * (Sa * c + Ia)) / (Sd - Sa)
      = (Sd * Ia - Sa * Id) / (Sd - Sa) := by
    congr 1
    ring
  rw [heq] at h1
  exact h1

theorem WW_le_of_lt {a s δ d : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) (hδ : 2 ≤ δ)
    (hU : Uu d < 2 * ppow a * Vv s) :
    WW a s δ d ≤ qq a / 50 := by
  have hVw : Vv s * ww a s δ = qq a * (3/4 : ℝ)^s * (1/2)^δ := by
    unfold Vv ww qq
    rw [pow_add, pow_add]
    have h : (3/2 : ℝ)^s * (1/2)^s = (3/4)^s := by
      rw [← mul_pow]; norm_num
    calc (3/2 : ℝ)^s * ((1/2)^s * (1/2)^a * (1/2)^δ)
        = ((3/2)^s * (1/2)^s) * (1/2)^a * (1/2)^δ := by ring
      _ = (1/2)^a * (3/4)^s * (1/2)^δ := by rw [h]; ring
  have hp34 : ppow a * (3/4 : ℝ)^s ≤ (3/4)^12 := by
    have h1 : (3/4 : ℝ)^s ≤ (3/4)^(3*a+12) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    have h2 : ppow a * (3/4 : ℝ)^(3*a+12) ≤ (3/4)^12 := by
      unfold ppow
      rw [pow_add, pow_mul]
      have h3 : (3/2 : ℝ)^a * ((3/4)^3)^a = (81/128)^a := by
        rw [← mul_pow]
        norm_num
      calc (3/2 : ℝ)^a * (((3/4)^3)^a * (3/4)^12)
          = ((3/2)^a * ((3/4)^3)^a) * (3/4)^12 := by ring
        _ = (81/128)^a * (3/4)^12 := by rw [h3]
        _ ≤ 1 * (3/4)^12 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = (3/4)^12 := one_mul _
    calc ppow a * (3/4 : ℝ)^s ≤ ppow a * (3/4)^(3*a+12) :=
          mul_le_mul_of_nonneg_left h1 (ppow_pos a).le
      _ ≤ (3/4)^12 := h2
  have hδ4 : (1/2 : ℝ)^δ ≤ 1/4 := by
    calc (1/2 : ℝ)^δ ≤ (1/2)^2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ
      _ = 1/4 := by norm_num
  have hWW : WW a s δ d < 2 * ppow a * (Vv s * ww a s δ) := by
    unfold WW
    have hw := ww_pos a s δ
    nlinarith only [hU, hw, mul_lt_mul_of_pos_right hU hw]
  rw [hVw] at hWW
  have hq := qq_pos a
  have h34pos : (0:ℝ) ≤ (3/4)^s := by positivity
  have hδpos : (0:ℝ) ≤ (1/2)^δ := by positivity
  have hbound : 2 * ppow a * (qq a * (3/4 : ℝ)^s * (1/2)^δ) ≤ qq a / 50 := by
    have e : 2 * ppow a * (qq a * (3/4 : ℝ)^s * (1/2)^δ)
        = 2 * qq a * (ppow a * (3/4)^s) * (1/2)^δ := by ring
    rw [e]
    have h1 : 2 * qq a * (ppow a * (3/4 : ℝ)^s) * (1/2)^δ
        ≤ 2 * qq a * (3/4)^12 * (1/4) := by
      apply mul_le_mul _ hδ4 hδpos (by positivity)
      apply mul_le_mul_of_nonneg_left hp34 (by positivity)
    refine le_trans h1 ?_
    have h2 : (3/4 : ℝ)^12 ≤ 1/25 := by norm_num
    nlinarith only [h2, hq]
  linarith only [hWW, hbound]

set_option maxHeartbeats 6400000 in
theorem upper_pointwise {a s δ d : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) (hδ : 2 ≤ δ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ∃ i ≤ min (s+a) (s+d),
      min (gapA a s δ d i c) (min (gapD a s δ d i c) (gapE a s δ d i c))
        ≤ Cval a - 3 * (1 - qq a) / (2 * Vv s) := by
  have hq := qq_pos a
  have hq2 := qq_le_half ha
  have hp := ppow_ge ha
  have hppos := ppow_pos a
  have hV := Vv_pos s
  have hU := Uu_pos d
  have hw := ww_pos a s δ
  have hwle := ww_le ha hs hδ
  have hV400 := V_ge_400 ha hs
  have hVq := Vq_ge_100 ha hs
  have hCq := C_ge_qq ha
  have hinvV := invV_le ha hs
  by_cases hreg : Cval a * ppow a / (1 - qq a) * Vv s ≤ Uu d ∧ Vv s ≤ Uu d
  · -- Large U: partner i = s+a, pair F_r.
    obtain ⟨hβU, hVU⟩ := hreg
    have hds : s ≤ d := by
      by_contra h
      push_neg at h
      have : Uu d < Vv s := by
        unfold Uu Vv
        exact pow_lt_pow_right₀ (by norm_num) h
      linarith only [this, hVU]
    refine ⟨s+a, by omega, ?_⟩
    have hmin : min (gapA a s δ d (s+a) c)
          (min (gapD a s δ d (s+a) c) (gapE a s δ d (s+a) c))
        ≤ min (gapD a s δ d (s+a) c) (gapA a s δ d (s+a) c) := by
      exact le_min (le_trans (min_le_right _ _) (min_le_left _ _)) (min_le_left _ _)
    refine le_trans hmin ?_
    rw [gapD_r a s δ d (by omega) c, gapA_r a s δ d (by omega) c]
    set Sd : ℝ := -2 * WW a s δ d + 2 * Uu d * qq a - qq a + ww a s δ * ppow a
      + (ww a s δ - 1) / Vv s with hSddef
    set Sa : ℝ := -2 * (1 - qq a) * Uu d - qq a + ppow a with hSadef
    set Id : ℝ := -2 * qq a + 2 * ww a s δ * ppow a
      + (2 * ww a s δ - 4 * ww a s δ + 4 * qq a - 2) / Vv s with hIddef
    set Ia : ℝ := 2 * (ppow a - qq a) - 4 * (1 - qq a) / Vv s with hIadef
    have hWWnn : 0 ≤ WW a s δ d := mul_nonneg hU.le hw.le
    have hSd : 0 < Sd := by
      rw [hSddef]
      have h1 : qq a * Uu d ≤ -2 * WW a s δ d + 2 * Uu d * qq a := by
        unfold WW
        nlinarith only [hwle, hU, hq,
          mul_le_mul_of_nonneg_left hwle hU.le]
      have h2 : -(qq a / 100) ≤ (ww a s δ - 1) / Vv s := by
        rw [le_div_iff₀ hV]
        nlinarith only [hw, hVq, hq]
      have h3 : qq a * Vv s ≤ qq a * Uu d :=
        mul_le_mul_of_nonneg_left hVU hq.le
      nlinarith only [h1, h2, h3, hVq, hw, hppos, hq2,
        mul_pos hw hppos]
    have hSa : Sa < 0 := by
      rw [hSadef]
      have h1 : Uu d ≤ 2 * (1 - qq a) * Uu d := by
        nlinarith only [hq2, hU]
      have h2 : 100 * ppow a ≤ Vv s := p_mul_100_le_V ha hs
      nlinarith only [h1, h2, hVU, hq, hppos]
    refine le_trans (min_le_pair hSd hSa) ?_
    -- Deficit identity and bound.
    have hden : 0 < Vv s * (2 * Uu d * Vv s - Vv s * ppow a - 1) := by
      apply mul_pos hV
      have h2 : 100 * ppow a ≤ Vv s := p_mul_100_le_V ha hs
      nlinarith only [hVU, hV400, h2, hppos, hV,
        mul_le_mul_of_nonneg_right hVU hV.le]
    have hident : Cval a - (Sd * Ia - Sa * Id) / (Sd - Sa)
        = (-Cval a * ppow a * Vv s^2 + Cval a * Vv s
            + 4 * (1 - qq a) * Uu d * Vv s - 4 * (1 - qq a))
          / (Vv s * (2 * Uu d * Vv s - Vv s * ppow a - 1)) := by
      have hdiff : (0:ℝ) < Sd - Sa := by linarith only [hSd, hSa]
      have hden' : Vv s * (2 * Uu d * Vv s - Vv s * ppow a - 1) ≠ 0 :=
        hden.ne'
      have he : Cval a - (Sd * Ia - Sa * Id) / (Sd - Sa)
          = (Cval a * (Sd - Sa) - (Sd * Ia - Sa * Id)) / (Sd - Sa) := by
        field_simp [hdiff.ne']
      rw [he, div_eq_div_iff hdiff.ne' hden', hSddef, hSadef, hIddef, hIadef]
      unfold WW Cval
      field_simp [hV.ne']
      ring
    have hdef : 3 * (1 - qq a) / (2 * Vv s)
        ≤ Cval a - (Sd * Ia - Sa * Id) / (Sd - Sa) := by
      rw [hident, div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * Vv s) hden]
      have hβ : Cval a * ppow a * Vv s^2 ≤ (1 - qq a) * Uu d * Vv s := by
        have h1q : (0:ℝ) < 1 - qq a := by linarith only [hq2]
        have h := mul_le_mul_of_nonneg_right hβU
          (mul_nonneg h1q.le hV.le)
        have e1 : Cval a * ppow a / (1 - qq a) * Vv s * ((1 - qq a) * Vv s)
            = Cval a * ppow a * Vv s^2 := by
          field_simp
        have e2 : Uu d * ((1 - qq a) * Vv s) = (1 - qq a) * Uu d * Vv s := by ring
        rw [e1, e2] at h
        exact h
      have hβV := mul_le_mul_of_nonneg_right hβ hV.le
      have hCV : qq a * Vv s^2 ≤ Cval a * Vv s^2 :=
        mul_le_mul_of_nonneg_right hCq (by positivity)
      have hqV : 100 * qq a ≤ qq a * Vv s := by
        nlinarith only [hVq, hq2, hq]
      nlinarith only [hβ, hβV, hCV, hqV, hV400, hVq, hCq, hq, hq2, hp, hV,
        mul_pos hq hV, mul_pos hq (mul_pos hV hV),
        mul_le_mul_of_nonneg_right hCq (mul_nonneg hV.le hV.le),
        mul_nonneg (show (0:ℝ) ≤ 1 - qq a by linarith only [hq2])
          (mul_nonneg (mul_nonneg hV.le hV.le) hppos.le),
        mul_nonneg (show (0:ℝ) ≤ 1 - qq a by linarith only [hq2]) hV.le]
    linarith only [hdef]
  · -- Small U: partner i = s, weighted combo (1-q) D + q A.
    push_neg at hreg
    have hUlt : Uu d < 2 * ppow a * Vv s := by
      by_cases h1 : Uu d < Vv s
      · nlinarith only [h1, hp, hV, mul_pos hppos hV]
      · push_neg at h1
        have h2 : Uu d < Cval a * ppow a / (1 - qq a) * Vv s := by
          by_contra hcon
          push_neg at hcon
          exact (not_lt.mpr h1) (hreg hcon)
        have hβle : Cval a * ppow a / (1 - qq a) ≤ 2 * ppow a := by
          rw [div_le_iff₀ (by linarith only [hq2] : (0:ℝ) < 1 - qq a)]
          have hC := C_le (a := a)
          nlinarith only [hC, hppos, hq2,
            mul_le_mul_of_nonneg_right hC hppos.le]
        nlinarith only [h2, hβle, hV, hppos,
          mul_le_mul_of_nonneg_right hβle hV.le]
    have hWWle : WW a s δ d ≤ qq a / 50 := WW_le_of_lt ha hs hδ hUlt
    refine ⟨s, by omega, ?_⟩
    have hcombo : min (gapA a s δ d s c)
          (min (gapD a s δ d s c) (gapE a s δ d s c))
        ≤ (1 - qq a) * gapD a s δ d s c + qq a * gapA a s δ d s c := by
      have hmD : min (gapA a s δ d s c)
            (min (gapD a s δ d s c) (gapE a s δ d s c)) ≤ gapD a s δ d s c :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hmA : min (gapA a s δ d s c)
            (min (gapD a s δ d s c) (gapE a s δ d s c)) ≤ gapA a s δ d s c :=
        min_le_left _ _
      nlinarith only [hmD, hmA, hq, hq2,
        mul_le_mul_of_nonneg_left hmD (show (0:ℝ) ≤ 1 - qq a by linarith only [hq2]),
        mul_le_mul_of_nonneg_left hmA hq.le]
    refine le_trans hcombo ?_
    rw [gapD_self, gapA_self, yi_self]
    have hYle : ww a s δ / qq a ≤ 1/10000 := by
      rw [← yi_self]
      exact yi_self_le ha hs hδ
    have hcombo_le : (1 - qq a) * ((-2 * WW a s δ d + 2 * Uu d * qq a - qq a
            + ww a s δ + (ww a s δ / qq a - 1) / Vv s) * c
          + (-2 * qq a + 2 * ww a s δ
            + (2 * (ww a s δ / qq a) - 4 * ww a s δ + 4 * qq a - 2) / Vv s))
        + qq a * (((ww a s δ / qq a) * Uu d - WW a s δ d + 2 * Uu d * qq a
            - 2 * Uu d - qq a + 1) * c
          + (2 - 2 * qq a + 2 * (1 - qq a) * (ww a s δ / qq a) * Uu d
            - 4 * (1 - qq a) / Vv s))
        ≤ Cval a / 2 := by
      have heq : (1 - qq a) * ((-2 * WW a s δ d + 2 * Uu d * qq a - qq a
              + ww a s δ + (ww a s δ / qq a - 1) / Vv s) * c
            + (-2 * qq a + 2 * ww a s δ
              + (2 * (ww a s δ / qq a) - 4 * ww a s δ + 4 * qq a - 2) / Vv s))
          + qq a * (((ww a s δ / qq a) * Uu d - WW a s δ d + 2 * Uu d * qq a
              - 2 * Uu d - qq a + 1) * c
            + (2 - 2 * qq a + 2 * (1 - qq a) * (ww a s δ / qq a) * Uu d
              - 4 * (1 - qq a) / Vv s))
          = (-(1 - qq a) * WW a s δ d + (1 - qq a) * ww a s δ
              + (-(1 - qq a) - ww a s δ + ww a s δ / qq a) / Vv s) * c
            + (2 * WW a s δ d - 2 * qq a * WW a s δ d + 2 * ww a s δ
              - 2 * qq a * ww a s δ
              + (2 * qq a - 2 - 6 * ww a s δ + 4 * qq a * ww a s δ) / Vv s
              + 2 * ((ww a s δ / qq a) / Vv s)) := by
        unfold WW
        field_simp
        ring
      rw [heq]
      have hWWnn : 0 ≤ WW a s δ d := mul_nonneg hU.le hw.le
      have hslope : (-(1 - qq a) * WW a s δ d + (1 - qq a) * ww a s δ
            + (-(1 - qq a) - ww a s δ + ww a s δ / qq a) / Vv s) * c
          ≤ 2 * ww a s δ + 2 * ((ww a s δ / qq a) / Vv s) := by
        have h1 : -(1 - qq a) * WW a s δ d + (1 - qq a) * ww a s δ
              + (-(1 - qq a) - ww a s δ + ww a s δ / qq a) / Vv s
            ≤ ww a s δ + (ww a s δ / qq a) / Vv s := by
          have hdiv : (-(1 - qq a) - ww a s δ + ww a s δ / qq a) / Vv s
              ≤ (ww a s δ / qq a) / Vv s := by
            apply div_le_div_of_nonneg_right _ hV.le
            nlinarith only [hq2, hw]
          nlinarith only [hdiv, hWWnn, hq2, hw, hq,
            mul_nonneg (show (0:ℝ) ≤ 1 - qq a by linarith only [hq2]) hWWnn,
            mul_nonneg hq.le hw.le]
        calc (-(1 - qq a) * WW a s δ d + (1 - qq a) * ww a s δ
              + (-(1 - qq a) - ww a s δ + ww a s δ / qq a) / Vv s) * c
            ≤ (ww a s δ + (ww a s δ / qq a) / Vv s) * c :=
              mul_le_mul_of_nonneg_right h1 hc0
          _ ≤ 2 * ww a s δ + 2 * ((ww a s δ / qq a) / Vv s) := by
              have hnn : (0:ℝ) ≤ ww a s δ + (ww a s δ / qq a) / Vv s := by
                positivity
              have hmul := mul_le_mul_of_nonneg_right hc2 hnn
              have e2 : (ww a s δ + (ww a s δ / qq a) / Vv s) * 2
                  = 2 * ww a s δ + 2 * ((ww a s δ / qq a) / Vv s) := by ring
              linarith only [hmul, e2]
      have hint : 2 * WW a s δ d - 2 * qq a * WW a s δ d + 2 * ww a s δ
            - 2 * qq a * ww a s δ
            + (2 * qq a - 2 - 6 * ww a s δ + 4 * qq a * ww a s δ) / Vv s
             + 2 * ((ww a s δ / qq a) / Vv s)
          ≤ 2 * WW a s δ d + 2 * ww a s δ + 2 * ((ww a s δ / qq a) / Vv s) := by
        have hdiv : (2 * qq a - 2 - 6 * ww a s δ + 4 * qq a * ww a s δ) / Vv s ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ hV.le
          nlinarith only [hq2, hw, hq,
            mul_le_mul_of_nonneg_right hq2 hw.le]
        nlinarith only [hdiv, hWWnn, hw, hq,
          mul_nonneg hq.le hWWnn, mul_nonneg hq.le hw.le]
      have hYV : (ww a s δ / qq a) / Vv s ≤ qq a / 1000000 := by
        calc (ww a s δ / qq a) / Vv s = (ww a s δ / qq a) * (1 / Vv s) := by ring
          _ ≤ (1/10000) * (qq a / 100) :=
              mul_le_mul hYle hinvV (by positivity) (by norm_num)
          _ = qq a / 1000000 := by ring
      have hsum : 2 * WW a s δ d + 4 * ww a s δ
            + 4 * ((ww a s δ / qq a) / Vv s) ≤ Cval a / 2 := by
        nlinarith only [hWWle, hwle, hYV, hCq, hq, hq2]
      linarith only [hslope, hint, hsum]
    refine le_trans hcombo_le ?_
    have h1 : 3 * (1 - qq a) / (2 * Vv s) ≤ Cval a / 2 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Vv s)]
      nlinarith only [hVq, hCq, hq2, hV,
        mul_le_mul_of_nonneg_right hCq hV.le]
    linarith only [h1]


theorem WW_family_ge {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) :
    10 * ppow a ≤ WW a s 2 (2*s+3*a+6) := by
  have heq : WW a s 2 (2*s+3*a+6)
      = ppow a * (9/8 : ℝ)^(s+a) * (729/256) := by
    unfold WW Uu ww ppow
    simp only [div_pow]
    field_simp
    simp only [show (8:ℝ) = 2^3 by norm_num, show (9:ℝ) = 3^2 by norm_num,
      show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    ring
  rw [heq]
  have h1 : (6:ℝ) ≤ (9/8 : ℝ)^(s+a) := by
    calc (6:ℝ) ≤ (9/8)^16 := by norm_num
      _ ≤ (9/8)^(s+a) := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith only [h1, ppow_pos a,
    mul_le_mul_of_nonneg_left h1 (ppow_pos a).le]

theorem YU_family_ge {a s i : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s)
    (hi : i ≤ s+a-1) :
    10 * ppow a ≤ Yi 2 i * Uu (2*s+3*a+6) := by
  have hY : (1/2 : ℝ)^(s+a+1) ≤ Yi 2 i := by
    unfold Yi
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have heq : (1/2 : ℝ)^(s+a+1) * Uu (2*s+3*a+6)
      = ppow a * (9/8 : ℝ)^(s+a) * (729/128) := by
    unfold Uu ppow
    simp only [div_pow]
    field_simp
    simp only [show (8:ℝ) = 2^3 by norm_num, show (9:ℝ) = 3^2 by norm_num,
      show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    ring
  have h1 : (6:ℝ) ≤ (9/8 : ℝ)^(s+a) := by
    calc (6:ℝ) ≤ (9/8)^16 := by norm_num
      _ ≤ (9/8)^(s+a) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc 10 * ppow a ≤ ppow a * (9/8 : ℝ)^(s+a) * (729/128) := by
        nlinarith only [h1, ppow_pos a,
          mul_le_mul_of_nonneg_left h1 (ppow_pos a).le]
    _ = (1/2 : ℝ)^(s+a+1) * Uu (2*s+3*a+6) := heq.symm
    _ ≤ Yi 2 i * Uu (2*s+3*a+6) :=
        mul_le_mul_of_nonneg_right hY (Uu_pos _).le

theorem p_div_U_family_le {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) :
    ppow a / Uu (2*s+3*a+6) ≤ (1/100) * (1 / Vv s) := by
  have heq : ppow a / Uu (2*s+3*a+6)
      = (2/3 : ℝ)^(s+2*a+6) * (1 / Vv s) := by
    unfold ppow Uu Vv
    simp only [div_pow]
    field_simp
    ring
  rw [heq]
  have h1 : (2/3 : ℝ)^(s+2*a+6) ≤ 1/100 := by
    calc (2/3 : ℝ)^(s+2*a+6) ≤ (2/3)^23 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1/100 := by norm_num
  have h2 : (0:ℝ) ≤ 1 / Vv s := (one_div_pos.mpr (Vv_pos s)).le
  nlinarith only [h1, h2, mul_le_mul_of_nonneg_right h1 h2]

theorem wp_family_le {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) :
    ww a s 2 * ppow a ≤ (1/100) * (1 / Vv s) := by
  have heq : ww a s 2 * ppow a
      = (3/4 : ℝ)^(s+a) / 4 * (1 / Vv s) := by
    unfold ww ppow Vv
    simp only [div_pow]
    field_simp
    simp only [show (8:ℝ) = 2^3 by norm_num, show (9:ℝ) = 3^2 by norm_num,
      show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    ring
  rw [heq]
  have h1 : (3/4 : ℝ)^(s+a) / 4 ≤ 1/100 := by
    have h2 : (3/4 : ℝ)^(s+a) ≤ (3/4)^16 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (3/4 : ℝ)^16 ≤ 1/25 := by norm_num
    linarith only [h2, h3]
  have h2 : (0:ℝ) ≤ 1 / Vv s := (one_div_pos.mpr (Vv_pos s)).le
  nlinarith only [h1, h2, mul_le_mul_of_nonneg_right h1 h2]

set_option maxHeartbeats 6400000 in
theorem lower_family {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s)
    {i : ℕ} (hi : i ≤ s+a) :
    Cval a - 5 * (1 - qq a) / (2 * Vv s)
      ≤ gapA a s 2 (2*s+3*a+6) i
          (ppow a / Uu (2*s+3*a+6) - 1 / (Uu (2*s+3*a+6) * Vv s)) ∧
    Cval a - 5 * (1 - qq a) / (2 * Vv s)
      ≤ gapD a s 2 (2*s+3*a+6) i
          (ppow a / Uu (2*s+3*a+6) - 1 / (Uu (2*s+3*a+6) * Vv s)) ∧
    Cval a - 5 * (1 - qq a) / (2 * Vv s)
      ≤ gapE a s 2 (2*s+3*a+6) i
          (ppow a / Uu (2*s+3*a+6) - 1 / (Uu (2*s+3*a+6) * Vv s)) := by
  set d : ℕ := 2*s+3*a+6 with hddef
  set U : ℝ := Uu d with hUdef
  set V : ℝ := Vv s with hVdef
  set q : ℝ := qq a with hqdef
  set p : ℝ := ppow a with hpdef
  set w : ℝ := ww a s 2 with hwdef
  set W : ℝ := WW a s 2 d with hWdef
  set c1 : ℝ := p / U - 1 / (U * V) with hc1def
  have hq : 0 < q := qq_pos a
  have hq2 : q ≤ 1/2 := qq_le_half ha
  have hp : 3/2 ≤ p := ppow_ge ha
  have hppos : 0 < p := ppow_pos a
  have hV : 0 < V := Vv_pos s
  have hU : 0 < U := Uu_pos d
  have hw : 0 < w := ww_pos a s 2
  have hwle : w ≤ q / 10000 := ww_le ha hs (by norm_num : 2 ≤ 2)
  have hV400 : 400 ≤ V := V_ge_400 ha hs
  have hCq : q ≤ Cval a := C_ge_qq ha
  have hWnn : 0 ≤ W := mul_nonneg hU.le hw.le
  have hCeq : Cval a = 2 * q * p - 2 * q := by
    unfold Cval
    ring
  have hCle : Cval a ≤ 1 := by
    by_cases ha2 : a ≤ 2
    · interval_cases a <;> norm_num [Cval, qq, ppow]
    · have hqp : q * p ≤ 27/64 := by
        have h1 : q * p = (3/4 : ℝ)^a := qp_eq a
        rw [h1]
        calc (3/4 : ℝ)^a ≤ (3/4)^3 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 27/64 := by norm_num
      nlinarith only [hCeq, hqp, hq]
  have hWU : W = U * w := rfl
  have hW10 : 10 * p ≤ W := WW_family_ge ha hs
  have hpU : p / U ≤ (1/100) * (1 / V) := p_div_U_family_le ha hs
  have hwp : w * p ≤ (1/100) * (1 / V) := wp_family_le ha hs
  have hc1U : c1 * U = p - 1 / V := by
    rw [hc1def]
    field_simp [hU.ne']
  have hc1eq : c1 = (p - 1 / V) / U := by
    rw [hc1def]
    field_simp [hU.ne', hV.ne']
  have hc1pos : 0 < c1 := by
    have h1 : (1:ℝ) / V ≤ 1/400 := by
      rw [div_le_div_iff₀ hV (by norm_num : (0:ℝ) < 400)]
      nlinarith only [hV400]
    have h2 : 0 < p - 1 / V := by nlinarith only [hp, h1]
    have h3 : c1 * U = p - 1 / V := hc1U
    nlinarith only [h2, h3, hU]
  have hc1le : c1 ≤ p / U := by
    rw [hc1def]
    have : (0:ℝ) ≤ 1 / (U * V) := one_div_nonneg.mpr (mul_nonneg hU.le hV.le)
    linarith only [this]
  have hXi_eq : Xi a s i = (1/2 : ℝ)^(s+a-i) := xi_eq a s i hi
  have hXi_pos : 0 < Xi a s i := by rw [hXi_eq]; positivity
  have hXi_le1 : Xi a s i ≤ 1 := by
    rw [hXi_eq]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hYi_pos : 0 < Yi 2 i := by unfold Yi; positivity
  have hYi_le : Yi 2 i ≤ 1/4 := by
    unfold Yi
    calc (1/2 : ℝ)^(i+2) ≤ (1/2)^2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1/4 := by norm_num
  have hpp_nn : 0 ≤ pp s i := by unfold pp Vv; positivity
  have hpp_le : pp s i ≤ p := by
    unfold pp
    rw [div_le_iff₀ hV]
    calc (3/2 : ℝ)^i ≤ (3/2)^(s+a) :=
          pow_le_pow_right₀ (by norm_num) hi
      _ = p * V := by
          rw [hpdef, hVdef]
          unfold ppow Vv
          rw [← pow_add]
          congr 1
          omega
  have hgapA : gapA a s 2 d i c1 =
      (Yi 2 i * U - W + 2 * U * q - 2 * U - q + pp s i) * c1
        + (2 * pp s i - 2 * q + 2 * (1 - Xi a s i) * Yi 2 i * U
          - 4 * (1 - q) / V) := by
    unfold gapA
    rw [gap_acde a s 2 d i hi (by omega) c1]
  have hgapD : gapD a s 2 d i c1 =
      (-2 * W + 2 * U * q - q + w * pp s i + (Yi 2 i - 1) / V) * c1
        + (-2 * q + 2 * w * pp s i
          + (2 * Yi 2 i - 4 * w + 4 * q - 2) / V) := by
    unfold gapD
    rw [gap_deac a s 2 d i hi (by omega) c1]
  have hgapE : gapE a s 2 d i c1 =
      (-W + 2 * U * q - q + Yi 2 i * U / (3/2 : ℝ)^i
        - 2 * U / (3/2 : ℝ)^i + 1 / V) * c1
        + (2 * W + 2 * Yi 2 i * U / (3/2 : ℝ)^i
          - 4 * W / (3/2 : ℝ)^i - 2 * q + 4 * q / V - 2 / V) := by
    unfold gapE
    rw [gap_eacd a s 2 d i hi (by omega) c1]
  have htarget_le : Cval a - 5 * (1 - q) / (2 * V) ≤ 1 := by
    have h1 : (0:ℝ) ≤ 5 * (1 - q) / (2 * V) :=
      div_nonneg (mul_nonneg (by norm_num) (by linarith only [hq2]))
        (mul_nonneg (by norm_num) hV.le)
    linarith only [hCle, h1]
  -- DEAC.
  have hD : Cval a - 5 * (1 - q) / (2 * V) ≤ gapD a s 2 d i c1 := by
    rw [hgapD]
    have hslope : 2 * U * (q - w) - q - 1 / V
        ≤ -2 * W + 2 * U * q - q + w * pp s i + (Yi 2 i - 1) / V := by
      rw [hWU]
      have h1 : (0:ℝ) ≤ w * pp s i := mul_nonneg hw.le hpp_nn
      have h2 : (-1 : ℝ) / V ≤ (Yi 2 i - 1) / V := by
        apply div_le_div_of_nonneg_right _ hV.le
        linarith only [hYi_pos.le]
      have e : -2 * (U * w) + 2 * U * q = 2 * U * (q - w) := by ring
      have e2 : -2 * (U * w) + 2 * U * q - q + w * pp s i + (Yi 2 i - 1) / V
          = (2 * U * (q - w) - q - 1 / V) + w * pp s i
            + ((Yi 2 i - 1) / V + 1 / V) := by ring
      rw [e2]
      have h2' : -(1 / V) ≤ (Yi 2 i - 1) / V := by
        have h := h2
        rwa [neg_div] at h
      linarith only [h1, h2']
    have hprod : (2 * U * (q - w) - q - 1 / V) * c1
        ≤ (-2 * W + 2 * U * q - q + w * pp s i + (Yi 2 i - 1) / V) * c1 :=
      mul_le_mul_of_nonneg_right hslope hc1pos.le
    have hprod2 : 2 * q * p - 2 * w * p - (2 * q) * (1 / V) - (1/50) * (1 / V)
        ≤ (2 * U * (q - w) - q - 1 / V) * c1 := by
      have e : (2 * U * (q - w) - q - 1 / V) * c1
          = 2 * (q - w) * (p - 1 / V) - (q + 1 / V) * c1 := by
        have h := hc1U
        linear_combination 2 * (q - w) * h
      rw [e]
      have h1 : (q + 1 / V) * c1 ≤ (1/50) * (1 / V) := by
        calc (q + 1 / V) * c1 ≤ (q + 1 / V) * (p / U) :=
              mul_le_mul_of_nonneg_left hc1le
                (add_nonneg hq.le (one_div_pos.mpr hV).le)
          _ ≤ (3/2) * ((1/100) * (1 / V)) := by
              apply mul_le_mul _ hpU (div_nonneg hppos.le hU.le) (by norm_num)
              have h1V : (1:ℝ) / V ≤ 1 := by
                rw [div_le_one hV]
                linarith only [hV400]
              linarith only [hq2, h1V]
          _ ≤ (1/50) * (1 / V) := by
              have h2 : (0:ℝ) ≤ 1 / V := (one_div_pos.mpr hV).le
              nlinarith only [h2]
      nlinarith only [h1, hw, hq, hV,
        mul_nonneg hw.le (show (0:ℝ) ≤ 1 / V from (one_div_pos.mpr hV).le),
        mul_nonneg hw.le (show (0:ℝ) ≤ 1 / V from (one_div_pos.mpr hV).le)]
    have hconst : -2 * q + (4 * q - 2 - 4 * w) * (1 / V)
        ≤ -2 * q + 2 * w * pp s i
          + (2 * Yi 2 i - 4 * w + 4 * q - 2) / V := by
      have h1 : (0:ℝ) ≤ 2 * w * pp s i :=
        mul_nonneg (mul_nonneg (by norm_num) hw.le) hpp_nn
      have h2 : (4 * q - 2 - 4 * w) * (1 / V)
          ≤ (2 * Yi 2 i - 4 * w + 4 * q - 2) / V := by
        rw [show (2 * Yi 2 i - 4 * w + 4 * q - 2) / V
            = (2 * Yi 2 i - 4 * w + 4 * q - 2) * (1 / V) by ring]
        apply mul_le_mul_of_nonneg_right _ (one_div_pos.mpr hV).le
        linarith only [hYi_pos.le]
      linarith only [h1, h2]
    rw [hCeq, show 5 * (1 - q) / (2 * V) = (5/2) * (1 - q) * (1 / V) by ring]
    have h1V : (0:ℝ) < 1 / V := one_div_pos.mpr hV
    have hwV : 4 * w / V ≤ (1/100) * (1 / V) := by
      have h1 : w ≤ 1/400 := by
        nlinarith only [hwle, hq2]
      calc 4 * w / V = (4 * w) * (1 / V) := by ring
        _ ≤ (1/100) * (1 / V) :=
            mul_le_mul_of_nonneg_right (by linarith only [h1]) h1V.le
    have hqV : q * (1 / V) ≤ (1/2) * (1 / V) :=
      mul_le_mul_of_nonneg_right hq2 h1V.le
    have hwV2 : 4 * w * (1 / V) ≤ (1/100) * (1 / V) := by
      have h1 : w ≤ 1/400 := by nlinarith only [hwle, hq2]
      exact mul_le_mul_of_nonneg_right (by linarith only [h1]) h1V.le
    have hsum : 2 * q * p - 2 * q - (5/2) * (1 - q) * (1 / V)
        ≤ (2 * q * p - 2 * w * p - (2 * q) * (1 / V) - (1/50) * (1 / V))
          + (-2 * q + (4 * q - 2 - 4 * w) * (1 / V)) := by
      nlinarith only [hwp, hqV, hwV2, h1V]
    linarith only [hprod, hprod2, hconst, hsum]
  -- ACDE.
  have hA : Cval a - 5 * (1 - q) / (2 * V) ≤ gapA a s 2 d i c1 := by
    by_cases hir : i = s + a
    · subst hir
      have hgap : gapA a s 2 d (s+a) c1
          = (-2 * (1 - q) * U - q + p) * c1
            + (2 * (p - q) - 4 * (1 - q) / V) :=
        gapA_r a s 2 d (by omega) c1
      rw [hgap]
      have heq : (-2 * (1 - q) * U - q + p) * c1
            + (2 * (p - q) - 4 * (1 - q) / V)
          = Cval a - 2 * (1 - q) / V + (p - q) * (p - 1 / V) / U := by
        rw [hc1eq, hCeq]
        field_simp [hU.ne', hV.ne']
        ring
      rw [heq, show 5 * (1 - q) / (2 * V) = (5/2) * (1 - q) * (1 / V) by ring]
      have h1 : (0:ℝ) ≤ (p - q) * (p - 1 / V) / U := by
        apply div_nonneg _ hU.le
        apply mul_nonneg <;> nlinarith only [hp, hq2, hV400,
          show (1:ℝ) / V ≤ 1/400 by
            rw [div_le_div_iff₀ hV (by norm_num : (0:ℝ) < 400)]
            nlinarith only [hV400]]
      have h2 : (0:ℝ) ≤ (1 - q) / V :=
        div_nonneg (by linarith only [hq2]) hV.le
      have h3 : 2 * (1 - q) / V = 2 * (1 - q) * (1 / V) := by ring
      nlinarith only [h1, h2, h3, hq2, (one_div_pos.mpr hV).le,
        mul_nonneg (show (0:ℝ) ≤ 1 - q by linarith only [hq2])
          (one_div_pos.mpr hV).le]
    · have hi' : i ≤ s+a-1 := by omega
      rw [hgapA]
      have hYU : 10 * p ≤ Yi 2 i * U := YU_family_ge ha hs hi'
      have hXi : Xi a s i ≤ 1/2 := by
        rw [hXi_eq]
        calc (1/2 : ℝ)^(s+a-i) ≤ (1/2)^1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1/2 := by norm_num
      have hslope : -(2 * U + W + q)
          ≤ Yi 2 i * U - W + 2 * U * q - 2 * U - q + pp s i := by
        nlinarith only [hYi_pos.le, hU, hq, hpp_nn,
          mul_nonneg hYi_pos.le hU.le, mul_nonneg hU.le hq.le]
      have hprod : -(2 * p + w * p + q * (p / U))
          ≤ (Yi 2 i * U - W + 2 * U * q - 2 * U - q + pp s i) * c1 := by
        have h1 : (-(2 * U + W + q)) * c1
            ≤ (Yi 2 i * U - W + 2 * U * q - 2 * U - q + pp s i) * c1 :=
          mul_le_mul_of_nonneg_right hslope hc1pos.le
        have h2 : (2 * U + W + q) * c1 ≤ 2 * p + w * p + q * (p / U) := by
          calc (2 * U + W + q) * c1 ≤ (2 * U + W + q) * (p / U) :=
                mul_le_mul_of_nonneg_left hc1le (by nlinarith only [hU, hWnn, hq])
            _ = 2 * p + w * p + q * (p / U) := by
                rw [hWU]
                field_simp [hU.ne']
        nlinarith only [h1, h2]
      have hconst : Yi 2 i * U - 2 * q - 4 / V
          ≤ 2 * pp s i - 2 * q + 2 * (1 - Xi a s i) * Yi 2 i * U
            - 4 * (1 - q) / V := by
        have h1 : Yi 2 i * U ≤ 2 * (1 - Xi a s i) * Yi 2 i * U := by
          have hnn : (0:ℝ) ≤ Yi 2 i * U := mul_nonneg hYi_pos.le hU.le
          nlinarith only [hXi, hnn,
            mul_le_mul_of_nonneg_right hXi hnn]
        have h2 : (0:ℝ) ≤ 2 * pp s i := by linarith only [hpp_nn]
        have h3 : 4 * (1 - q) / V ≤ 4 / V := by
          apply div_le_div_of_nonneg_right _ hV.le
          nlinarith only [hq]
        nlinarith only [h1, h2, h3]
      have hqpU : q * (p / U) ≤ 1 := by
        have h1 : p / U ≤ (1/100) * (1 / V) := hpU
        have h2 : (1:ℝ) / V ≤ 1 := by
          rw [div_le_one hV]
          linarith only [hV400]
        nlinarith only [h1, h2, hq, hq2,
          mul_le_mul_of_nonneg_left h1 hq.le]
      have hwp1 : w * p ≤ 1 := by
        have h2 : (1:ℝ) / V ≤ 1 := by
          rw [div_le_one hV]
          linarith only [hV400]
        nlinarith only [hwp, h2]
      have h4V : 4 / V ≤ 1 := by
        rw [div_le_one hV]
        linarith only [hV400]
      nlinarith only [hprod, hconst, hYU, htarget_le, hp, hqpU, hwp1, h4V, hq2]
  -- EACD.
  have hE : Cval a - 5 * (1 - q) / (2 * V) ≤ gapE a s 2 d i c1 := by
    rw [hgapE]
    set ei : ℝ := (3/2 : ℝ)^i with heidef
    have hei : 1 ≤ ei := by
      rw [heidef]
      exact one_le_pow₀ (by norm_num)
    have heipos : 0 < ei := by positivity
    have hslope : -(W + 2 * U + q)
        ≤ -W + 2 * U * q - q + Yi 2 i * U / ei - 2 * U / ei + 1 / V := by
      have h1 : (0:ℝ) ≤ Yi 2 i * U / ei := div_nonneg (mul_nonneg hYi_pos.le hU.le) heipos.le
      have h2 : 2 * U / ei ≤ 2 * U := by
        calc 2 * U / ei ≤ 2 * U / 1 :=
              div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hU.le) (by norm_num) hei
          _ = 2 * U := by ring
      nlinarith only [h1, h2, hU, hq, mul_nonneg hU.le hq.le,
        show (0:ℝ) ≤ 1 / V from (one_div_pos.mpr hV).le]
    have hprod : -(w * p + 2 * p + q * (p / U))
        ≤ (-W + 2 * U * q - q + Yi 2 i * U / ei - 2 * U / ei + 1 / V) * c1 := by
      have h1 : (-(W + 2 * U + q)) * c1
          ≤ (-W + 2 * U * q - q + Yi 2 i * U / ei - 2 * U / ei + 1 / V) * c1 :=
        mul_le_mul_of_nonneg_right hslope hc1pos.le
      have h2 : (W + 2 * U + q) * c1 ≤ w * p + 2 * p + q * (p / U) := by
        calc (W + 2 * U + q) * c1 ≤ (W + 2 * U + q) * (p / U) :=
              mul_le_mul_of_nonneg_left hc1le (by nlinarith only [hU, hWnn, hq])
          _ = w * p + 2 * p + q * (p / U) := by
              rw [hWU]
              field_simp [hU.ne']
      nlinarith only [h1, h2]
    have hconst : 10 * p - 2 * q - 2 / V
        ≤ 2 * W + 2 * Yi 2 i * U / ei - 4 * W / ei - 2 * q
          + 4 * q / V - 2 / V := by
      have hgroup : 10 * p ≤ 2 * W + 2 * Yi 2 i * U / ei - 4 * W / ei := by
        by_cases hir : i = s + a
        · subst hir
          have hY : Yi 2 (s+a) = w := yi_r a s 2
          have hei2 : 2 ≤ ei := by
            rw [heidef]
            calc (2:ℝ) ≤ (3/2)^2 := by norm_num
              _ ≤ (3/2)^(s+a) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
          rw [hY, hWU]
          have h1 : 2 * w * U / ei - 4 * (U * w) / ei = -2 * (U * w) / ei := by
            field_simp [heipos.ne']
            ring
          have h2 : 2 * (U * w) / ei ≤ U * w := by
            calc 2 * (U * w) / ei ≤ 2 * (U * w) / 2 :=
                  div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (mul_nonneg hU.le hw.le)) (by norm_num) hei2
              _ = U * w := by ring
          have e2 : 2 * w * U / ei = 2 * (U * w) / ei := by ring
          have hW10' : 10 * p ≤ U * w := hWU ▸ hW10
          calc 10 * p ≤ U * w := hW10'
            _ ≤ 2 * (U * w) + 2 * w * U / ei - 4 * (U * w) / ei := by
                have h2' : 2 * ((U * w) / ei) ≤ U * w := by
                  have h := h2
                  rwa [show 2 * (U * w) / ei = 2 * ((U * w) / ei) by ring] at h
                rw [e2, show 2 * (U * w) / ei = 2 * ((U * w) / ei) by ring,
                  show 4 * (U * w) / ei = 4 * ((U * w) / ei) by ring]
                linarith only [h2']
        · have hi' : i ≤ s+a-1 := by omega
          have hYw : 2 * w ≤ Yi 2 i := by
            unfold Yi
            rw [hwdef]
            unfold ww
            calc 2 * (1/2 : ℝ)^(s+a+2) = (1/2)^(s+a+1) := by
                  rw [pow_succ]
                  ring
              _ ≤ (1/2)^(i+2) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have h1 : (0:ℝ) ≤ 2 * Yi 2 i * U / ei - 4 * W / ei := by
            rw [hWU]
            have e : 2 * Yi 2 i * U / ei - 4 * (U * w) / ei
                = 2 * U * (Yi 2 i - 2 * w) / ei := by
              field_simp [heipos.ne']
              ring
            rw [e]
            exact div_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) hU.le)
                (sub_nonneg.mpr hYw)) heipos.le
          linarith only [h1, hW10, hWnn]
      have h4qV : (0:ℝ) ≤ 4 * q / V :=
        div_nonneg (mul_nonneg (by norm_num) hq.le) hV.le
      nlinarith only [hgroup, h4qV]
    have hqpU : q * (p / U) ≤ 1 := by
      have h2 : (1:ℝ) / V ≤ 1 := by
        rw [div_le_one hV]
        linarith only [hV400]
      nlinarith only [hpU, h2, hq, hq2,
        mul_le_mul_of_nonneg_left hpU hq.le]
    have hwp1 : w * p ≤ 1 := by
      have h2 : (1:ℝ) / V ≤ 1 := by
        rw [div_le_one hV]
        linarith only [hV400]
      nlinarith only [hwp, h2]
    have h2V : 2 / V ≤ 1 := by
      rw [div_le_one hV]
      linarith only [hV400]
    nlinarith only [hprod, hconst, htarget_le, hp, hqpU, hwp1, h2V, hq2]
  exact ⟨hA, hD, hE⟩


theorem peak_le_of_forall {a s δ d : ℕ} {B : ℝ}
    (h : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → ∃ i ≤ min (s+a) (s+d),
      min (gapA a s δ d i c) (min (gapD a s δ d i c) (gapE a s δ d i c)) ≤ B) :
    peakScaled a s δ d ≤ B := by
  unfold peakScaled
  apply csSup_le
  · exact ⟨_, 0, ⟨le_refl 0, by norm_num⟩, rfl⟩
  · rintro x ⟨c, hc, rfl⟩
    obtain ⟨i, hi, hbound⟩ := h c hc.1 hc.2
    have hle := Finset.inf'_le
      (fun i => min (gapA a s δ d i c)
        (min (gapD a s δ d i c) (gapE a s δ d i c)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact le_trans hle hbound

theorem sandwich {a s : ℕ} (ha : 1 ≤ a) (hs : 3*a+12 ≤ s) :
    (∀ δ ≥ 2, ∀ d : ℕ,
      peakScaled a s δ d ≤ Cval a - 3 * (1 - qq a) / (2 * Vv s)) ∧
    Cval a - 5 * (1 - qq a) / (2 * Vv s)
      ≤ peakScaled a s 2 (2*s+3*a+6) := by
  constructor
  · intro δ hδ d
    exact peak_le_of_forall (fun c hc0 hc2 => upper_pointwise ha hs hδ hc0 hc2)
  · -- Lower: exhibit c1, all partner gaps above bound; peak set bounded above by upper.
    set c1 : ℝ := ppow a / Uu (2*s+3*a+6)
      - 1 / (Uu (2*s+3*a+6) * Vv s) with hc1def
    have hc1_mem : c1 ∈ Set.Icc (0:ℝ) 2 := by
      have hU := Uu_pos (2*s+3*a+6)
      have hV := Vv_pos s
      have hp := ppow_ge ha
      have hV400 := V_ge_400 ha hs
      have hc1U : c1 * Uu (2*s+3*a+6) = ppow a - 1 / Vv s := by
        rw [hc1def]
        field_simp
      constructor
      · have h1 : (1:ℝ) / Vv s ≤ 1/400 := by
          rw [div_le_div_iff₀ hV (by norm_num : (0:ℝ) < 400)]
          nlinarith only [hV400]
        nlinarith only [hc1U, hp, h1, hU]
      · have h1 : c1 ≤ ppow a / Uu (2*s+3*a+6) := by
          rw [hc1def]
          have : (0:ℝ) ≤ 1 / (Uu (2*s+3*a+6) * Vv s) := by positivity
          linarith only [this]
        have h2 : ppow a / Uu (2*s+3*a+6) ≤ 2 := by
          rw [div_le_iff₀ hU]
          have h3 : ppow a ≤ Uu (2*s+3*a+6) := by
            unfold ppow Uu
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith only [h3, hU]
        linarith only [h1, h2]
    unfold peakScaled
    refine le_trans ?_ (le_csSup ?_ ⟨c1, hc1_mem, rfl⟩)
    · apply Finset.le_inf'
      intro i hi
      have hi' : i ≤ s + a :=
        le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (min_le_left _ _)
      obtain ⟨hA, hD, hE⟩ := lower_family ha hs hi'
      exact le_min hA (le_min hD hE)
    · refine ⟨Cval a - 3 * (1 - qq a) / (2 * Vv s), ?_⟩
      rintro x ⟨c, hc, rfl⟩
      obtain ⟨i, hi, hbound⟩ :=
        upper_pointwise ha hs (le_refl 2) (d := 2*s+3*a+6) hc.1 hc.2
      have hle := Finset.inf'_le
        (fun i => min (gapA a s 2 (2*s+3*a+6) i c)
          (min (gapD a s 2 (2*s+3*a+6) i c) (gapE a s 2 (2*s+3*a+6) i c)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      exact le_trans hle hbound


end

end PeakExcessGeneralA
