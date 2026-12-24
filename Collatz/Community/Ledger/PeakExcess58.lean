import Mathlib

namespace PeakExcess58

noncomputable section

/-- One block map `v ↦ P*v + (1-P)*f`. -/
def blockVal (P f v : ℝ) : ℝ := P * v + (1 - P) * f

/-- Four blocks applied in order, starting from `0`. -/
def beta4 (P1 f1 P2 f2 P3 f3 P4 f4 : ℝ) : ℝ :=
  blockVal P4 f4 (blockVal P3 f3 (blockVal P2 f2 (blockVal P1 f1 0)))

/-- CDEA at partner index `s`, with `a = r-s = 2`, `d = t+2`, `r = s+2`, `k = s+d`. -/
def cdea (s δ d : ℕ) (c : ℝ) : ℝ :=
  beta4 ((1/2 : ℝ)^(s+δ)) c ((3/2 : ℝ)^d) (-c) ((3/2 : ℝ)^s) 2 (1/4) (-2)

def acde (s δ d i : ℕ) (c : ℝ) : ℝ :=
  beta4 ((1/2 : ℝ)^(s+2-i)) (-2) ((1/2 : ℝ)^(i+δ)) c
    ((3/2 : ℝ)^(s+d-i)) (-c) ((3/2 : ℝ)^i) 2

def deac (s δ d i : ℕ) (c : ℝ) : ℝ :=
  beta4 ((3/2 : ℝ)^(s+d-i)) (-c) ((3/2 : ℝ)^i) 2
    ((1/2 : ℝ)^(s+2-i)) (-2) ((1/2 : ℝ)^(i+δ)) c

def eacd (s δ d i : ℕ) (c : ℝ) : ℝ :=
  beta4 ((3/2 : ℝ)^i) 2 ((1/2 : ℝ)^(s+2-i)) (-2)
    ((1/2 : ℝ)^(i+δ)) c ((3/2 : ℝ)^(s+d-i)) (-c)

/-- `V = (3/2)^s`. -/
def Vv (s : ℕ) : ℝ := (3/2 : ℝ)^s
/-- `U = (3/2)^d`, `d = t+2`. -/
def Uu (d : ℕ) : ℝ := (3/2 : ℝ)^d
/-- `w = 2^(-s-2-δ)`. -/
def ww (s δ : ℕ) : ℝ := (1/2 : ℝ)^(s+2+δ)
/-- `W = U * w`. -/
def WW (s δ d : ℕ) : ℝ := Uu d * ww s δ
/-- `Xi = 2^(i-s-2)`. -/
def Xi (s i : ℕ) : ℝ := (1/2 : ℝ)^s / (4 * (1/2 : ℝ)^i)
/-- `Yi = 2^(-i-δ)`. -/
def Yi (δ i : ℕ) : ℝ := (1/2 : ℝ)^(i+δ)
/-- `p_i = (3/2)^(i-s)`. -/
def pp (s i : ℕ) : ℝ := (3/2 : ℝ)^i / Vv s

theorem pow_half_pos (n : ℕ) : (0:ℝ) < (1/2)^n := by positivity
theorem pow_32_pos (n : ℕ) : (0:ℝ) < (3/2 : ℝ)^n := by positivity

theorem xi_eq (s i : ℕ) (hi : i ≤ s + 2) :
    Xi s i = (1/2 : ℝ)^(s+2-i) := by
  unfold Xi
  rw [div_eq_iff (by positivity : (4 * (1/2:ℝ)^i) ≠ 0)]
  have h : (1/2 : ℝ)^(s+2-i) * (1/2)^i = (1/2)^s / 4 := by
    rw [← pow_add]
    have : s + 2 - i + i = s + 2 := by omega
    rw [this, pow_add]
    ring
  linarith [h]

theorem dpow_eq (s d i : ℕ) (hi : i ≤ s + d) :
    (3/2 : ℝ)^(s+d-i) = Vv s * Uu d / (3/2 : ℝ)^i := by
  unfold Vv Uu
  rw [eq_div_iff (by positivity : ((3/2:ℝ)^i) ≠ 0), ← pow_add, ← pow_add]
  congr 1
  omega

/-- Scaled ACDE gap affine formula (n-3ba0dd1118). -/
theorem gap_acde (s δ d i : ℕ) (hi1 : i ≤ s + 2) (hi2 : i ≤ s + d) (c : ℝ) :
    (cdea s δ d c - acde s δ d i c) / Vv s =
      (-(6 * Uu d + 1)/4 - WW s δ d + Yi δ i * Uu d + pp s i) * c
        + (2 * pp s i - 1/2 + 2 * (1 - Xi s i) * Yi δ i * Uu d - 3 / Vv s) := by
  unfold cdea acde beta4 blockVal WW ww Yi pp
  rw [← xi_eq s i hi1, dpow_eq s d i hi2]
  have h1 : (1/2 : ℝ)^(s+δ) = (1/2)^s * (1/2)^δ := pow_add _ _ _
  have h2 : (1/2 : ℝ)^(i+δ) = (1/2)^i * (1/2)^δ := pow_add _ _ _
  have h3 : (1/2 : ℝ)^(s+2+δ) = (1/2)^s * (1/2)^δ / 4 := by
    rw [pow_add, pow_add]; ring
  rw [h1, h2, h3]
  unfold Xi Vv Uu
  field_simp
  ring

/-- Scaled DEAC gap affine formula (n-3ba0dd1118). -/
theorem gap_deac (s δ d i : ℕ) (hi1 : i ≤ s + 2) (hi2 : i ≤ s + d) (c : ℝ) :
    (cdea s δ d c - deac s δ d i c) / Vv s =
      ((2 * Uu d - 1)/4 - 2 * WW s δ d + Xi s i * Yi δ i * pp s i
        - (1 - Yi δ i) / Vv s) * c
        + (-1/2 - 1 / Vv s + 2 * Xi s i * Yi δ i * pp s i
          + (2 * Yi δ i - 4 * Xi s i * Yi δ i) / Vv s) := by
  unfold cdea deac beta4 blockVal WW ww Yi pp
  rw [← xi_eq s i hi1, dpow_eq s d i hi2]
  have h1 : (1/2 : ℝ)^(s+δ) = (1/2)^s * (1/2)^δ := pow_add _ _ _
  have h2 : (1/2 : ℝ)^(i+δ) = (1/2)^i * (1/2)^δ := pow_add _ _ _
  have h3 : (1/2 : ℝ)^(s+2+δ) = (1/2)^s * (1/2)^δ / 4 := by
    rw [pow_add, pow_add]; ring
  rw [h1, h2, h3]
  unfold Xi Vv Uu
  field_simp
  ring

/-- Scaled EACD gap affine formula (n-3ba0dd1118). -/
theorem gap_eacd (s δ d i : ℕ) (hi1 : i ≤ s + 2) (hi2 : i ≤ s + d) (c : ℝ) :
    (cdea s δ d c - eacd s δ d i c) / Vv s =
      ((2 * Uu d - 1 - 4 * WW s δ d)/4
        - (2 - Yi δ i) * Uu d / (3/2 : ℝ)^i + 1 / Vv s) * c
        + (-1/2 - 1 / Vv s - 2 * WW s δ d / (3/2 : ℝ)^i + 2 * WW s δ d
          + 2 * (1 - Xi s i) * Yi δ i * Uu d / (3/2 : ℝ)^i) := by
  unfold cdea eacd beta4 blockVal WW ww Yi
  rw [← xi_eq s i hi1, dpow_eq s d i hi2]
  have h1 : (1/2 : ℝ)^(s+δ) = (1/2)^s * (1/2)^δ := pow_add _ _ _
  have h2 : (1/2 : ℝ)^(i+δ) = (1/2)^i * (1/2)^δ := pow_add _ _ _
  have h3 : (1/2 : ℝ)^(s+2+δ) = (1/2)^s * (1/2)^δ / 4 := by
    rw [pow_add, pow_add]; ring
  rw [h1, h2, h3]
  unfold Xi Vv Uu
  field_simp
  ring

/-- Scaled gaps. -/
def gapA (s δ d i : ℕ) (c : ℝ) : ℝ := (cdea s δ d c - acde s δ d i c) / Vv s
def gapD (s δ d i : ℕ) (c : ℝ) : ℝ := (cdea s δ d c - deac s δ d i c) / Vv s
def gapE (s δ d i : ℕ) (c : ℝ) : ℝ := (cdea s δ d c - eacd s δ d i c) / Vv s

/-- `E_peak / V`: max over `c ∈ [0,2]` of min over admissible partners/orders.
    Finite min via `Finset.inf'` (avoids `ciInf_le` BddBelow isDefEq timeout). -/
def peakScaled (s δ d : ℕ) : ℝ :=
  sSup {x | ∃ c ∈ Set.Icc (0:ℝ) 2,
    x = (Finset.range (min (s+2) (s+d) + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun i => min (gapA s δ d i c)
        (min (gapD s δ d i c) (gapE s δ d i c)))}

theorem xi_self (s : ℕ) : Xi s s = 1/4 := by
  unfold Xi; field_simp
theorem xi_succ2 (s : ℕ) : Xi s (s+2) = 1 := by
  unfold Xi; rw [pow_add]; field_simp; norm_num
theorem yi_self (s δ : ℕ) : Yi δ s = 4 * ww s δ := by
  unfold Yi ww; rw [show s + 2 + δ = (s + δ) + 2 by ring, pow_add]; ring
theorem yi_succ2 (s δ : ℕ) : Yi δ (s+2) = ww s δ := rfl
theorem pp_self (s : ℕ) : pp s s = 1 := by
  unfold pp Vv; field_simp
theorem pp_succ2 (s : ℕ) : pp s (s+2) = 9/4 := by
  unfold pp Vv; rw [pow_add]; field_simp; ring

/-- Gap formulas at partner `i = s`, simplified. -/
theorem gapD_self (s δ d : ℕ) (c : ℝ) :
    gapD s δ d s c =
      (Uu d / 2 - 1/4 - 2 * WW s δ d + ww s δ - (1 - 4 * ww s δ) / Vv s) * c
        + (-1/2 - 1 / Vv s + 2 * ww s δ + 4 * ww s δ / Vv s) := by
  unfold gapD
  rw [gap_deac s δ d s (by omega) (by omega) c, xi_self, yi_self, pp_self]
  unfold WW
  field_simp
  ring

theorem gapA_self (s δ d : ℕ) (c : ℝ) :
    gapA s δ d s c =
      (-3 * Uu d / 2 + 3/4 + 3 * WW s δ d) * c
        + (3/2 + 6 * WW s δ d - 3 / Vv s) := by
  unfold gapA
  rw [gap_acde s δ d s (by omega) (by omega) c, xi_self, yi_self, pp_self]
  unfold WW
  field_simp
  ring

/-- Gap formulas at partner `i = s+2` (admissible when `2 ≤ d`), simplified. -/
theorem gapD_succ2 (s δ d : ℕ) (hd : 2 ≤ d) (c : ℝ) :
    gapD s δ d (s+2) c =
      (Uu d / 2 - 1/4 - 2 * WW s δ d + 9 * ww s δ / 4
        - (1 - ww s δ) / Vv s) * c
        + (-1/2 - 1 / Vv s + 9 * ww s δ / 2 - 2 * ww s δ / Vv s) := by
  unfold gapD
  rw [gap_deac s δ d (s+2) (by omega) (by omega) c, xi_succ2, yi_succ2, pp_succ2]
  field_simp
  ring

theorem gapA_succ2 (s δ d : ℕ) (hd : 2 ≤ d) (c : ℝ) :
    gapA s δ d (s+2) c =
      (-3 * Uu d / 2 + 2) * c + (4 - 3 / Vv s) := by
  unfold gapA
  rw [gap_acde s δ d (s+2) (by omega) (by omega) c, xi_succ2, yi_succ2, pp_succ2]
  unfold WW
  field_simp
  ring

theorem ww_le (s δ : ℕ) (hδ : 2 ≤ δ) : ww s δ ≤ (1/16) * (1/2 : ℝ)^s := by
  unfold ww
  have h : (1/2 : ℝ)^(s+2+δ) ≤ (1/2)^(s+4) := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    omega
  calc (1/2 : ℝ)^(s+2+δ) ≤ (1/2)^(s+4) := h
    _ = (1/16) * (1/2)^s := by rw [pow_add]; norm_num; ring

theorem ww_pos (s δ : ℕ) : 0 < ww s δ := by unfold ww; positivity
theorem Vv_pos (s : ℕ) : 0 < Vv s := by unfold Vv; positivity
theorem Uu_pos (d : ℕ) : 0 < Uu d := by unfold Uu; positivity
theorem WW_nonneg (s δ d : ℕ) : 0 ≤ WW s δ d :=
  mul_nonneg (Uu_pos d).le (ww_pos s δ).le
theorem inv_Vv_le_one (s : ℕ) : 1 / Vv s ≤ 1 := by
  unfold Vv
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)
theorem Uu_ge_one (d : ℕ) : 1 ≤ Uu d := by
  unfold Uu; exact one_le_pow₀ (by norm_num)

theorem min_le_combo (x y : ℝ) : min x y ≤ (3 * x + y) / 4 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

set_option maxHeartbeats 6400000 in
/-- Upper bound, pointwise form: some admissible partner gap is `≤ 5/8 + eps`. -/
theorem upper_pointwise {eps : ℝ} (heps : 0 < eps) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ δ ≥ 2, ∀ d : ℕ, ∀ c : ℝ, 0 ≤ c → c ≤ 2 →
      ∃ i ≤ min (s+2) (s+d),
        min (gapA s δ d i c) (min (gapD s δ d i c) (gapE s δ d i c)) ≤ 5/8 + eps := by
  set K : ℝ := max (9/4) (9 / eps) with hKdef
  have hK1 : (9:ℝ)/4 ≤ K := le_max_left _ _
  have hK2 : 9 / eps ≤ K := le_max_right _ _
  have hKpos : 0 < K := by linarith
  have hKinv : 1 / K ≤ eps / 9 := by
    rw [div_le_iff₀ hKpos]
    have : (9:ℝ) / eps * eps ≤ K * eps :=
      mul_le_mul_of_nonneg_right hK2 heps.le
    rw [div_mul_cancel₀ _ heps.ne'] at this
    linarith
  set η : ℝ := min (eps / 10) (eps / (20 * (K + 1))) with hηdef
  have hη : 0 < η := by
    apply lt_min (by linarith)
    exact div_pos heps (by positivity)
  have hev : ∀ᶠ s : ℕ in Filter.atTop, (1/2 : ℝ)^s < η :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds hη)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S, hS⟩ := hev
  refine ⟨S, fun s hs δ hδ d c hc0 hc2 => ?_⟩
  have hw : ww s δ ≤ η / 16 := by
    have h1 := ww_le s δ hδ
    have h2 := hS s hs
    linarith [h1, h2]
  have hwpos := ww_pos s δ
  have hV := Vv_pos s
  have hU := Uu_pos d
  have hWnn := WW_nonneg s δ d
  have hWinv : 1 / Vv s ≤ 1 := inv_Vv_le_one s
  by_cases hUK : Uu d ≤ K
  · -- Bounded U: partner i = s, fixed-weight combination.
    refine ⟨s, by omega, ?_⟩
    have hcombo : min (gapA s δ d s c) (min (gapD s δ d s c) (gapE s δ d s c))
        ≤ (3 * gapD s δ d s c + gapA s δ d s c) / 4 := by
      refine le_trans ?_ (min_le_combo _ _)
      exact le_min (le_trans (min_le_right _ _) (min_le_left _ _)) (min_le_left _ _)
    refine le_trans hcombo ?_
    rw [gapD_self, gapA_self]
    have hWle : WW s δ d ≤ K * ww s δ := by
      unfold WW
      exact mul_le_mul_of_nonneg_right hUK hwpos.le
    have hw2 : ww s δ ≤ eps / (320 * (K + 1)) := by
      have hη2 : η ≤ eps / (20 * (K + 1)) := min_le_right _ _
      have : η / 16 ≤ eps / (320 * (K + 1)) := by
        calc η / 16 ≤ (eps / (20 * (K + 1))) / 16 := by linarith [hη2]
          _ = eps / (320 * (K + 1)) := by field_simp; ring
      linarith [hw, this]
    have hV1 : (1:ℝ) ≤ Vv s := by
      unfold Vv; exact one_le_pow₀ (by norm_num)
    have hwK : ww s δ * (K + 1) ≤ eps / 320 := by
      have h := mul_le_mul_of_nonneg_right hw2 (show (0:ℝ) ≤ 320 * (K + 1) by positivity)
      rw [div_mul_cancel₀ _ (by positivity : (320 * (K + 1) : ℝ) ≠ 0)] at h
      nlinarith [h, hwpos.le, hKpos.le]
    have hw_small : ww s δ ≤ eps / 320 := by nlinarith [hwK, hwpos.le, hKpos.le]
    have hdiv1 : -4 * ww s δ ≤ (1 - 4 * ww s δ) / Vv s := by
      rw [le_div_iff₀ hV]
      nlinarith [hwpos.le, hV1]
    have hdiv2 : ww s δ / Vv s ≤ ww s δ := by
      rw [div_le_iff₀ hV]
      nlinarith [hwpos.le, hV1]
    have hdiv3 : (0:ℝ) ≤ 1 / Vv s := by positivity
    have hcombo_eq : (3 * ((Uu d / 2 - 1/4 - 2 * WW s δ d + ww s δ
          - (1 - 4 * ww s δ) / Vv s) * c
          + (-1/2 - 1 / Vv s + 2 * ww s δ + 4 * ww s δ / Vv s))
        + ((-3 * Uu d / 2 + 3/4 + 3 * WW s δ d) * c
          + (3/2 + 6 * WW s δ d - 3 / Vv s))) / 4
        = ((-3 * WW s δ d + 3 * ww s δ - 3 * (1 - 4 * ww s δ) / Vv s) * c
          + (6 * WW s δ d + 6 * ww s δ - 6 / Vv s + 12 * ww s δ / Vv s)) / 4 := by
      field_simp; ring
    rw [hcombo_eq]
    have hslope : (-3 * WW s δ d + 3 * ww s δ - 3 * (1 - 4 * ww s δ) / Vv s) * c
        ≤ 30 * ww s δ := by
      have h1 : -3 * WW s δ d + 3 * ww s δ - 3 * (1 - 4 * ww s δ) / Vv s
          ≤ 15 * ww s δ := by
        have hdiv1' : 3 * (1 - 4 * ww s δ) / Vv s = 3 * ((1 - 4 * ww s δ) / Vv s) := by ring
        linarith only [hWnn, hdiv1, hdiv1']
      calc (-3 * WW s δ d + 3 * ww s δ - 3 * (1 - 4 * ww s δ) / Vv s) * c
          ≤ 15 * ww s δ * c := mul_le_mul_of_nonneg_right h1 hc0
        _ ≤ 30 * ww s δ := by nlinarith [hwpos.le, hc2]
    have hint : 6 * WW s δ d + 6 * ww s δ - 6 / Vv s + 12 * ww s δ / Vv s
        ≤ 6 * K * ww s δ + 18 * ww s δ := by
      have hdiv2' : 12 * ww s δ / Vv s = 12 * (ww s δ / Vv s) := by ring
      have h6W : 6 * WW s δ d ≤ 6 * K * ww s δ := by linarith only [hWle]
      have h12 : 12 * ww s δ / Vv s ≤ 12 * ww s δ := by
        rw [hdiv2']; linarith only [hdiv2]
      have h6V : 6 / Vv s = 6 * (1 / Vv s) := by ring
      linarith only [h6W, h12, hdiv3, h6V]
    have : ((-3 * WW s δ d + 3 * ww s δ - 3 * (1 - 4 * ww s δ) / Vv s) * c
          + (6 * WW s δ d + 6 * ww s δ - 6 / Vv s + 12 * ww s δ / Vv s)) / 4
        ≤ (6 * K * ww s δ + 48 * ww s δ) / 4 := by linarith only [hslope, hint]
    refine le_trans this ?_
    have hKw : K * ww s δ ≤ eps / 320 := by
      nlinarith only [hwK, hwpos.le]
    linarith only [hKw, hw_small, heps]
  · -- Large U: partner i = s+2.
    push_neg at hUK
    have hd : 2 ≤ d := by
      by_contra h
      push_neg at h
      interval_cases d
      · unfold Uu at hUK; simp at hUK; linarith
      · unfold Uu at hUK; norm_num at hUK; linarith
    refine ⟨s + 2, by omega, ?_⟩
    by_cases hc : c ≤ 9 / (4 * Uu d)
    · have hcombo : min (gapA s δ d (s+2) c)
            (min (gapD s δ d (s+2) c) (gapE s δ d (s+2) c))
          ≤ (3 * gapD s δ d (s+2) c + gapA s δ d (s+2) c) / 4 := by
        refine le_trans ?_ (min_le_combo _ _)
        exact le_min (le_trans (min_le_right _ _) (min_le_left _ _)) (min_le_left _ _)
      refine le_trans hcombo ?_
      rw [gapD_succ2 s δ d hd, gapA_succ2 s δ d hd]
      have hV1 : (1:ℝ) ≤ Vv s := by
        unfold Vv; exact one_le_pow₀ (by norm_num)
      have hw_small : ww s δ ≤ eps / 160 := by
        have hη1 : η ≤ eps / 10 := min_le_left _ _
        linarith [hw, hη1]
      have hcombo_eq : (3 * ((Uu d / 2 - 1/4 - 2 * WW s δ d + 9 * ww s δ / 4
            - (1 - ww s δ) / Vv s) * c
            + (-1/2 - 1 / Vv s + 9 * ww s δ / 2 - 2 * ww s δ / Vv s))
          + ((-3 * Uu d / 2 + 2) * c + (4 - 3 / Vv s))) / 4
          = ((5/4 - 6 * WW s δ d + 27 * ww s δ / 4 - 3 * (1 - ww s δ) / Vv s) / 4) * c
            + (5/8 + 27 * ww s δ / 8 - 3 / (2 * Vv s) - 3 * ww s δ / (2 * Vv s)) := by
        field_simp; ring
      rw [hcombo_eq]
      have hslope_le : (5/4 - 6 * WW s δ d + 27 * ww s δ / 4
            - 3 * (1 - ww s δ) / Vv s) / 4 ≤ 5/16 + 27 * ww s δ / 16 := by
        have hdiv : -ww s δ ≤ (1 - ww s δ) / Vv s := by
          rw [le_div_iff₀ hV]; nlinarith [hwpos.le, hV1]
        have hdiv' : 3 * (1 - ww s δ) / Vv s = 3 * ((1 - ww s δ) / Vv s) := by ring
        have h3div : -3 * ((1 - ww s δ) / Vv s) ≤ 3 * ww s δ := by linarith [hdiv]
        have hnum : 5/4 - 6 * WW s δ d + 27 * ww s δ / 4
            - 3 * (1 - ww s δ) / Vv s ≤ 5/4 + 27 * ww s δ / 4 + 3 * ww s δ := by
          linarith only [hWnn, h3div, hdiv']
        have hw1 : ww s δ ≤ 1 := by
          have h := ww_le s δ hδ
          have h2 : (1/2 : ℝ)^s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith [h, h2, hwpos.le]
        have hdivnn : (0:ℝ) ≤ (1 - ww s δ) / Vv s :=
          div_nonneg (by linarith [hw1]) hV.le
        have hnum2 : 5/4 - 6 * WW s δ d + 27 * ww s δ / 4
            - 3 * (1 - ww s δ) / Vv s ≤ 5/4 + 27 * ww s δ / 4 := by
          linarith only [hWnn, hdivnn, hdiv']
        calc (5/4 - 6 * WW s δ d + 27 * ww s δ / 4
              - 3 * (1 - ww s δ) / Vv s) / 4
            ≤ (5/4 + 27 * ww s δ / 4) / 4 := by linarith only [hnum2]
          _ = 5/16 + 27 * ww s δ / 16 := by ring
      have hcK : c ≤ 9 / (4 * K) := by
        refine le_trans hc ?_
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith [hUK, hKpos]
      have hslope_c : ((5/4 - 6 * WW s δ d + 27 * ww s δ / 4
            - 3 * (1 - ww s δ) / Vv s) / 4) * c
          ≤ (5/16 + 27 * ww s δ / 16) * (9 / (4 * K)) := by
        refine le_trans (mul_le_mul_of_nonneg_right hslope_le hc0) ?_
        apply mul_le_mul_of_nonneg_left hcK
        positivity
      have hint_le : 5/8 + 27 * ww s δ / 8 - 3 / (2 * Vv s)
            - 3 * ww s δ / (2 * Vv s) ≤ 5/8 + 27 * ww s δ / 8 := by
        have h1 : (0:ℝ) ≤ 3 / (2 * Vv s) := by positivity
        have h2 : (0:ℝ) ≤ 3 * ww s δ / (2 * Vv s) := by positivity
        linarith
      have hterm : (5/16 + 27 * ww s δ / 16) * (9 / (4 * K)) ≤ eps / 2 := by
        have h1 : (5/16 + 27 * ww s δ / 16) * (9 / (4 * K))
            = 45 / (64 * K) + 243 * ww s δ / (64 * K) := by
          field_simp; ring
        rw [h1]
        have h2 : 45 / (64 * K) ≤ 45 * eps / 576 := by
          rw [div_le_iff₀ (by positivity : (0:ℝ) < 64 * K)]
          have h := hKinv
          rw [div_le_iff₀ hKpos] at h
          nlinarith [h, heps]
        have h3 : 243 * ww s δ / (64 * K) ≤ eps / 4 := by
          rw [div_le_iff₀ (by positivity : (0:ℝ) < 64 * K)]
          have hKw : (0:ℝ) ≤ eps * K := mul_nonneg heps.le hKpos.le
          nlinarith [hw_small, hK1, heps, hwpos.le, hKw,
            mul_le_mul_of_nonneg_left hK1 heps.le]
        linarith [h2, h3, heps]
      linarith only [hslope_c, hint_le, hterm, hw_small, heps]
    · push_neg at hc
      have hle : min (gapA s δ d (s+2) c)
            (min (gapD s δ d (s+2) c) (gapE s δ d (s+2) c))
          ≤ gapA s δ d (s+2) c := min_le_left _ _
      refine le_trans hle ?_
      rw [gapA_succ2 s δ d hd]
      have hslope_neg : -3 * Uu d / 2 + 2 < 0 := by linarith [hUK, hK1]
      have h1 : (-3 * Uu d / 2 + 2) * c ≤ (-3 * Uu d / 2 + 2) * (9 / (4 * Uu d)) :=
        mul_le_mul_of_nonpos_left hc.le hslope_neg.le
      have h2 : (-3 * Uu d / 2 + 2) * (9 / (4 * Uu d)) = -27/8 + 9 / (2 * Uu d) := by
        field_simp; ring
      have h3 : 9 / (2 * Uu d) ≤ eps / 2 := by
        have h4 : 9 / (2 * Uu d) ≤ 9 / (2 * K) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith [hUK, hKpos]
        have h5 : 9 / (2 * K) ≤ eps / 2 := by
          rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * K)]
          have h := hKinv
          rw [div_le_iff₀ hKpos] at h
          nlinarith [h, heps]
        linarith [h4, h5]
      have h6 : (0:ℝ) ≤ 3 / Vv s := by positivity
      linarith only [h1, h2, h3, h6, heps]

set_option maxHeartbeats 6400000 in
/-- Lower bound family: `δ = 2`, `d = 2s+2` (i.e. `t = 2s`), `c0 = 9/(4U)`. -/
theorem lower_pointwise {eps : ℝ} (heps : 0 < eps) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ i ≤ s + 2,
      5/8 - eps ≤ gapA s 2 (2*s+2) i (9 / (4 * Uu (2*s+2))) ∧
      5/8 - eps ≤ gapD s 2 (2*s+2) i (9 / (4 * Uu (2*s+2))) ∧
      5/8 - eps ≤ gapE s 2 (2*s+2) i (9 / (4 * Uu (2*s+2))) := by
  have hev1 : ∀ᶠ s : ℕ in Filter.atTop, (1/2 : ℝ)^s < eps / 100 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ s : ℕ in Filter.atTop, (2/3 : ℝ)^s < eps / 100 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ s : ℕ in Filter.atTop, (3/4 : ℝ)^s < eps / 100 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by linarith))
  have hev4 : ∀ᶠ s : ℕ in Filter.atTop, (8:ℝ) < (9/8 : ℝ)^s :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 9/8)).eventually_gt_atTop 8
  have hev := hev1.and (hev2.and (hev3.and hev4))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S, hS⟩ := hev
  refine ⟨S, fun s hs i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hS s hs
  -- Abbreviations and basic facts.
  set U : ℝ := Uu (2*s+2) with hUdef
  set V : ℝ := Vv s with hVdef
  set w : ℝ := ww s 2 with hwdef
  set W : ℝ := WW s 2 (2*s+2) with hWdef
  set c0 : ℝ := 9 / (4 * U) with hc0def
  have hUpos : 0 < U := Uu_pos _
  have hVpos : 0 < V := Vv_pos s
  have hwpos : 0 < w := ww_pos s 2
  have hWnn : 0 ≤ W := WW_nonneg s 2 _
  have hWU : W = U * w := rfl
  have hw_expr : w = (1/16) * (1/2 : ℝ)^s := by
    rw [hwdef]; unfold ww; rw [show s + 2 + 2 = s + 4 by ring, pow_add]; norm_num; ring
  have hw_small : w < eps / 1600 := by rw [hw_expr]; linarith [h1, heps]
  have hVinv : 1 / V = (2/3 : ℝ)^s := by
    rw [hVdef]; unfold Vv; rw [one_div, ← inv_pow]; norm_num
  have hVinv_small : 1 / V < eps / 100 := by rw [hVinv]; exact h2
  have hUexpr : U = (9/4) * (9/4 : ℝ)^s := by
    rw [hUdef]; unfold Uu; rw [show 2*s+2 = 2*s + 2 by ring, pow_add, pow_mul]; norm_num; ring
  have hUge : (9:ℝ)/4 ≤ U := by
    rw [hUexpr]
    have : (1:ℝ) ≤ (9/4 : ℝ)^s := one_le_pow₀ (by norm_num)
    nlinarith
  have hUV : V ≤ U := by
    rw [hVdef, hUdef]; unfold Vv Uu
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hUinv_small : 1 / U < eps / 100 := by
    have h : 1 / U ≤ 1 / V := by
      apply one_div_le_one_div_of_le hVpos hUV
    linarith [h, hVinv_small]
  have hWexpr : W = (9/64) * (9/8 : ℝ)^s := by
    rw [hWU, hUexpr, hw_expr]
    have h : (9/4 : ℝ)^s * (1/2)^s = (9/8)^s := by
      rw [← mul_pow]; norm_num
    calc (9/4) * (9/4 : ℝ)^s * ((1/16) * (1/2)^s)
        = (9/64) * ((9/4)^s * (1/2)^s) := by ring
      _ = (9/64) * (9/8)^s := by rw [h]
  have hWge : (1:ℝ) ≤ W := by rw [hWexpr]; nlinarith [h4]
  have hU18 : 18 * (2:ℝ)^s ≤ U := by
    rw [hUexpr]
    have h : (9/4 : ℝ)^s = (2:ℝ)^s * (9/8)^s := by
      rw [← mul_pow]; norm_num
    rw [h]
    have h2s : (0:ℝ) < (2:ℝ)^s := by positivity
    nlinarith [h4, h2s]
  have hc0pos : 0 < c0 := by positivity
  have hc0U : c0 * U = 9/4 := by
    rw [hc0def]; field_simp
  have hc0W : c0 * W = 9 * w / 4 := by
    rw [hWU]; have := hc0U; nlinarith [this]
  have hc0le1 : c0 ≤ 1 := by
    rw [hc0def, div_le_one (by positivity)]; linarith [hUge]
  -- Partner quantities.
  have hXi_eq : Xi s i = (1/2 : ℝ)^(s+2-i) := xi_eq s i hi
  have hXi_pos : 0 < Xi s i := by rw [hXi_eq]; positivity
  have hXi_le1 : Xi s i ≤ 1 := by
    rw [hXi_eq]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hYi_eq : Yi 2 i = (1/2 : ℝ)^(i+2) := rfl
  have hYi_pos : 0 < Yi 2 i := by rw [hYi_eq]; positivity
  have hYi_le : Yi 2 i ≤ 1/4 := by
    rw [hYi_eq, pow_add]
    have : (1/2 : ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [this, pow_half_pos i]
  have hXiYi : Xi s i * Yi 2 i = w := by
    rw [hXi_eq, hYi_eq, ← pow_add, hw_expr]
    have h : s + 2 - i + (i + 2) = s + 4 := by omega
    rw [h, pow_add]; norm_num; ring
  have hpp_nn : 0 ≤ pp s i := by unfold pp Vv; positivity
  have hpp_le : pp s i ≤ 9/4 := by
    unfold pp Vv
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (3/2)^s)]
    calc (3/2 : ℝ)^i ≤ (3/2)^(s+2) :=
          pow_le_pow_right₀ (by norm_num) hi
      _ = 9/4 * (3/2)^s := by rw [pow_add]; norm_num; ring
  -- Gap formulas.
  have hgapA : gapA s 2 (2*s+2) i c0 =
      (-(6 * U + 1)/4 - W + Yi 2 i * U + pp s i) * c0
        + (2 * pp s i - 1/2 + 2 * (1 - Xi s i) * Yi 2 i * U - 3 / V) := by
    unfold gapA
    rw [gap_acde s 2 (2*s+2) i hi (by omega) c0]
  have hgapD : gapD s 2 (2*s+2) i c0 =
      ((2 * U - 1)/4 - 2 * W + Xi s i * Yi 2 i * pp s i - (1 - Yi 2 i) / V) * c0
        + (-1/2 - 1 / V + 2 * Xi s i * Yi 2 i * pp s i
          + (2 * Yi 2 i - 4 * Xi s i * Yi 2 i) / V) := by
    unfold gapD
    rw [gap_deac s 2 (2*s+2) i hi (by omega) c0]
  have hgapE : gapE s 2 (2*s+2) i c0 =
      ((2 * U - 1 - 4 * W)/4 - (2 - Yi 2 i) * U / (3/2 : ℝ)^i + 1 / V) * c0
        + (-1/2 - 1 / V - 2 * W / (3/2 : ℝ)^i + 2 * W
          + 2 * (1 - Xi s i) * Yi 2 i * U / (3/2 : ℝ)^i) := by
    unfold gapE
    rw [gap_eacd s 2 (2*s+2) i hi (by omega) c0]
  -- DEAC lower bound.
  have hD : 5/8 - eps ≤ gapD s 2 (2*s+2) i c0 := by
    rw [hgapD]
    have hterm1 : (0:ℝ) ≤ Xi s i * Yi 2 i * pp s i * c0 := by positivity
    have hterm2 : (0:ℝ) ≤ Xi s i * Yi 2 i * pp s i := by positivity
    have hc0V : c0 / V ≤ 1 / V := by
      apply div_le_div_of_nonneg_right hc0le1 hVpos.le
    have hwV : w / V ≤ w := by
      rw [div_le_iff₀ hVpos]
      have hV1 : (1:ℝ) ≤ V := by rw [hVdef]; unfold Vv; exact one_le_pow₀ (by norm_num)
      nlinarith [hwpos.le, hV1]
    have hc0_small : c0 < eps / 10 := by
      rw [hc0def]
      have h : 9 / (4 * U) = (9/4) * (1 / U) := by field_simp
      rw [h]; nlinarith [hUinv_small, heps]
    have hc0_eq16 : c0 / 4 = 9 / (16 * U) := by
      rw [hc0def]; field_simp; ring
    have hslope_eq : ((2 * U - 1) / 4 - 2 * W + Xi s i * Yi 2 i * pp s i
          - (1 - Yi 2 i) / V) * c0
        = 9/8 - 9 / (16 * U) - 9 * w / 2 + Xi s i * Yi 2 i * pp s i * c0
          - (1 - Yi 2 i) * (c0 / V) := by
      have e : ((2 * U - 1) / 4 - 2 * W + Xi s i * Yi 2 i * pp s i
            - (1 - Yi 2 i) / V) * c0
          = (c0 * U) / 2 - c0 / 4 - 2 * (c0 * W)
            + Xi s i * Yi 2 i * pp s i * c0 - (1 - Yi 2 i) * (c0 / V) := by ring
      rw [e, hc0U, hc0W, hc0_eq16]; ring
    rw [hslope_eq]
    have hYi_c0V : (1 - Yi 2 i) * (c0 / V) ≤ 1 / V := by
      have hnn : (0:ℝ) ≤ c0 / V := by positivity
      calc (1 - Yi 2 i) * (c0 / V) ≤ 1 * (c0 / V) :=
            mul_le_mul_of_nonneg_right (by linarith only [hYi_pos.le]) hnn
        _ = c0 / V := one_mul _
        _ ≤ 1 / V := hc0V
    have h9U : (9:ℝ) / (16 * U) ≤ eps / 100 := by
      rw [show (9:ℝ) / (16 * U) = (9/16) * (1 / U) by field_simp]
      nlinarith only [hUinv_small, heps]
    have hwpp : (0:ℝ) ≤ 2 * w * pp s i :=
      mul_nonneg (mul_nonneg (by norm_num) hwpos.le) hpp_nn
    have hdivterm : -4 * w ≤ (2 * Yi 2 i - 4 * Xi s i * Yi 2 i) / V := by
      have e : 2 * Yi 2 i - 4 * Xi s i * Yi 2 i = 2 * Yi 2 i - 4 * w := by
        rw [show 4 * Xi s i * Yi 2 i = 4 * (Xi s i * Yi 2 i) by ring, hXiYi]
      have e2 : (2 * Yi 2 i - 4 * w) / V = 2 * (Yi 2 i / V) - 4 * (w / V) := by ring
      rw [e, e2]
      have hnn : (0:ℝ) ≤ Yi 2 i / V := by positivity
      linarith only [hwV, hnn]
    have hXiYi2 : Xi s i * Yi 2 i * pp s i = w * pp s i := by
      rw [show Xi s i * Yi 2 i * pp s i = (Xi s i * Yi 2 i) * pp s i by ring, hXiYi]
    rw [show 2 * Xi s i * Yi 2 i * pp s i = 2 * (Xi s i * Yi 2 i * pp s i) by ring,
      hXiYi2]
    have hterm1' : (0:ℝ) ≤ w * pp s i * c0 :=
      mul_nonneg (mul_nonneg hwpos.le hpp_nn) hc0pos.le
    have h3V : 3 / V = 3 * (1 / V) := by ring
    linarith only [hterm1', hYi_c0V, h9U, hwpp, hdivterm, hw_small,
      hVinv_small, heps, h3V]
  -- ACDE lower bound.
  have hA : 5/8 - eps ≤ gapA s 2 (2*s+2) i c0 := by
    have hdrop : (0:ℝ) ≤ (Yi 2 i * U + pp s i) * c0 := by positivity
    have hbase : gapA s 2 (2*s+2) i c0 ≥
        -27/8 - 9/(16 * U) - 9 * w / 4 - 1/2 - 3 / V
          + 2 * pp s i + 2 * (1 - Xi s i) * Yi 2 i * U := by
      rw [hgapA]
      have hc0_eq16 : c0 / 4 = 9 / (16 * U) := by
        rw [hc0def]; field_simp; ring
      have hslope_eq : (-(6 * U + 1) / 4 - W + Yi 2 i * U + pp s i) * c0
          = -27/8 - 9 / (16 * U) - 9 * w / 4 + (Yi 2 i * U + pp s i) * c0 := by
        have e : (-(6 * U + 1) / 4 - W + Yi 2 i * U + pp s i) * c0
            = -(3/2) * (c0 * U) - c0 / 4 - c0 * W
              + (Yi 2 i * U + pp s i) * c0 := by ring
        rw [e, hc0U, hc0W, hc0_eq16]; ring
      rw [hslope_eq]
      linarith only [hdrop]
    refine le_trans ?_ hbase
    rcases eq_or_lt_of_le hi with rfl | hi'
    · -- i = s+2
      rw [xi_succ2, pp_succ2]
      have : (9:ℝ)/(16 * U) ≤ eps / 100 := by
        rw [show (9:ℝ)/(16 * U) = (9/16) * (1 / U) by field_simp]
        nlinarith [hUinv_small, heps]
      have h3V : 3 / V = 3 * (1 / V) := by ring
      have hzero : 2 * (1 - (1:ℝ)) * Yi 2 (s+2) * U = 0 := by ring
      linarith only [this, hw_small, hVinv_small, heps, h3V, hzero]
    · rcases eq_or_lt_of_le (show i ≤ s + 1 by omega) with rfl | hi''
      · -- i = s+1
        have hXi : Xi s (s+1) = 1/2 := by
          rw [xi_eq s (s+1) (by omega)]
          norm_num
        have hpp : pp s (s+1) = 3/2 := by
          unfold pp Vv; rw [pow_succ]; field_simp
        have hYiU : Yi 2 (s+1) * U = 2 * W := by
          rw [hWU, hYi_eq, hwdef]
          unfold ww
          rw [show s + 2 + 2 = (s + 1 + 2) + 1 by ring, pow_succ]
          ring
        have hterm_eq : 2 * (1 - 1/2) * Yi 2 (s+1) * U = 2 * W := by
          have e : 2 * (1 - 1/2) * Yi 2 (s+1) * U = Yi 2 (s+1) * U := by ring
          rw [e, hYiU]
        rw [hXi, hpp, hterm_eq]
        have h9 : (9:ℝ)/(16 * U) ≤ eps / 100 := by
          rw [show (9:ℝ)/(16 * U) = (9/16) * (1 / U) by field_simp]
          nlinarith [hUinv_small, heps]
        have h3V : 3 / V = 3 * (1 / V) := by ring
        linarith only [h9, hw_small, hVinv_small, hWge, heps, h3V]
      · -- i ≤ s
        have his : i ≤ s := by omega
        have hXi : Xi s i ≤ 1/4 := by
          rw [hXi_eq]
          calc (1/2 : ℝ)^(s+2-i) ≤ (1/2)^2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1/4 := by norm_num
        have hYiU : 4 * W ≤ Yi 2 i * U := by
          rw [hWU, hYi_eq, hwdef]
          unfold ww
          have h : (1/2 : ℝ)^(s+2+2) * 4 ≤ (1/2)^(i+2) := by
            rw [show s + 2 + 2 = (i + 2) + (s + 2 - i) by omega, pow_add]
            have h2 : (1/2 : ℝ)^(s+2-i) ≤ 1/4 := by
              calc (1/2 : ℝ)^(s+2-i) ≤ (1/2)^2 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                _ = 1/4 := by norm_num
            nlinarith [h2, pow_half_pos (i+2)]
          nlinarith [h, hUpos.le]
        have h9 : (9:ℝ)/(16 * U) ≤ eps / 100 := by
          rw [show (9:ℝ)/(16 * U) = (9/16) * (1 / U) by field_simp]
          nlinarith [hUinv_small, heps]
        have hterm : 6 * W ≤ 2 * (1 - Xi s i) * Yi 2 i * U := by
          nlinarith [hXi, hYiU, hWge, hXi_pos.le,
            mul_nonneg (show (0:ℝ) ≤ Yi 2 i * U by positivity) (show (0:ℝ) ≤ 1 - Xi s i by linarith [hXi_le1])]
        have h3V : 3 / V = 3 * (1 / V) := by ring
        linarith only [h9, hw_small, hVinv_small, hWge, hterm, hpp_nn, heps, h3V]
  -- EACD lower bound.
  have hE : 5/8 - eps ≤ gapE s 2 (2*s+2) i c0 := by
    set q : ℝ := (3/2 : ℝ)^i with hqdef
    have hqpos : 0 < q := by positivity
    have hYiUq : Yi 2 i * U / q = U / (4 * (3:ℝ)^i) := by
      rw [hYi_eq, hqdef]
      field_simp
      rw [pow_add]
      have h : (1/2 : ℝ)^i * (3:ℝ)^i = (3/2)^i := by
        rw [← mul_pow]; norm_num
      nlinarith [h]
    have hbase : gapE s 2 (2*s+2) i c0 ≥
        5/8 - 9/(16 * U) - 9 * w / 4 - 1 / V
          - (9 / (2 * q) + 2 * W / q - (1 - Xi s i) * U / (2 * (3:ℝ)^i)) := by
      rw [hgapE]
      have h1 : (2 - Yi 2 i) * U / q * c0 ≤ 9 / (2 * q) := by
        have h2 : (2 - Yi 2 i) * U / q * c0 = 9 * (2 - Yi 2 i) / (4 * q) := by
          have e : (2 - Yi 2 i) * U / q * c0 = (2 - Yi 2 i) * (c0 * U) / q := by ring
          rw [e, hc0U]; ring
        rw [h2, div_le_iff₀ (by positivity : (0:ℝ) < 4 * q)]
        have hq2 : 9 / (2 * q) * (4 * q) = 18 := by
          field_simp [hqpos.ne']
          norm_num
        rw [hq2]
        linarith only [hYi_pos.le]
      have h3 : (0:ℝ) ≤ c0 / V := by positivity
      have h4 : 2 * (1 - Xi s i) * Yi 2 i * U / q
          = (1 - Xi s i) * U / (2 * (3:ℝ)^i) := by
        have e : 2 * (1 - Xi s i) * Yi 2 i * U / q
            = 2 * (1 - Xi s i) * (Yi 2 i * U / q) := by ring
        rw [e, hYiUq]; ring
      have hc0_eq16 : c0 / 4 = 9 / (16 * U) := by
        rw [hc0def]; field_simp; ring
      have hslope_eq : ((2 * U - 1 - 4 * W) / 4 - (2 - Yi 2 i) * U / q + 1 / V) * c0
          = 9/8 - 9 / (16 * U) - 9 * w / 4 - (2 - Yi 2 i) * U / q * c0 + c0 / V := by
        have e : ((2 * U - 1 - 4 * W) / 4 - (2 - Yi 2 i) * U / q + 1 / V) * c0
            = (c0 * U) / 2 - c0 / 4 - c0 * W - (2 - Yi 2 i) * U / q * c0
              + c0 / V := by ring
        rw [e, hc0U, hc0W, hc0_eq16]; ring
      rw [hslope_eq]
      linarith only [h1, h3, h4, hWnn]
    refine le_trans ?_ hbase
    have h9 : (9:ℝ)/(16 * U) ≤ eps / 100 := by
      rw [show (9:ℝ)/(16 * U) = (9/16) * (1 / U) by field_simp]
      nlinarith [hUinv_small, heps]
    suffices hB : 9 / (2 * q) + 2 * W / q - (1 - Xi s i) * U / (2 * (3:ℝ)^i)
        ≤ eps / 2 by
      nlinarith [h9, hw_small, hVinv_small, hB, heps]
    by_cases his : i ≤ s
    · -- i ≤ s: B ≤ 0.
      have hXi : Xi s i ≤ 1/4 := by
        rw [hXi_eq]
        calc (1/2 : ℝ)^(s+2-i) ≤ (1/2)^2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1/4 := by norm_num
      have hq_eq : q = (3:ℝ)^i / (2:ℝ)^i := by
        rw [hqdef, div_pow]
      have hW_eq : W = U / (16 * (2:ℝ)^s) := by
        rw [hWU, hw_expr]
        field_simp
        rw [← mul_pow]; norm_num
      have h3i : (0:ℝ) < (3:ℝ)^i := by positivity
      have h2i : (0:ℝ) < (2:ℝ)^i := by positivity
      have h2s : (0:ℝ) < (2:ℝ)^s := by positivity
      have hB0 : 9 / (2 * q) + 2 * W / q - (1 - Xi s i) * U / (2 * (3:ℝ)^i) ≤ 0 := by
        rw [hq_eq, hW_eq]
        field_simp [h3i.ne', h2i.ne', h2s.ne', hUpos.ne']
        -- Goal (cleared): 2^i*(144*2^s+4U) ≤ 16*2^s*U*(1-Xi).
        have h2ile : (2:ℝ)^i ≤ (2:ℝ)^s :=
          pow_le_pow_right₀ (by norm_num) his
        have hA : 18 * (2:ℝ)^s * (2:ℝ)^i ≤ U * (2:ℝ)^i :=
          mul_le_mul_of_nonneg_right hU18 h2i.le
        have hB : U * (2:ℝ)^i ≤ U * (2:ℝ)^s :=
          mul_le_mul_of_nonneg_left h2ile hUpos.le
        have hC : 16 * (2:ℝ)^s * U * Xi s i ≤ 4 * (2:ℝ)^s * U := by
          have hpos : (0:ℝ) ≤ 16 * (2:ℝ)^s * U := by positivity
          calc 16 * (2:ℝ)^s * U * Xi s i
              ≤ 16 * (2:ℝ)^s * U * (1/4) :=
                mul_le_mul_of_nonneg_left hXi hpos
            _ = 4 * (2:ℝ)^s * U := by ring
        nlinarith only [hA, hB, hC]
      linarith [hB0, heps]
    · -- i = s+1 or s+2: B small.
      push_neg at his
      have hq_ge : (3/2 : ℝ)^(s+1) ≤ q := by
        rw [hqdef]
        apply pow_le_pow_right₀ (by norm_num)
        omega
      have hterm1 : 9 / (2 * q) ≤ 3 * (2/3 : ℝ)^s := by
        have h : 9 / (2 * q) ≤ 9 / (2 * (3/2 : ℝ)^(s+1)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith [hq_ge]
        refine le_trans h (le_of_eq ?_)
        rw [pow_succ]
        field_simp
        have hprod : (3/2 : ℝ)^s * (2/3)^s = 1 := by
          rw [← mul_pow]; norm_num
        nlinarith [hprod]
      have hterm2 : 2 * W / q ≤ (3/4) * (3/4 : ℝ)^s := by
        have h : 2 * W / q ≤ 2 * W / (3/2 : ℝ)^(s+1) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith [hq_ge]
        refine le_trans h ?_
        have heq : 2 * W / (3/2 : ℝ)^(s+1) = (3/16) * (3/4 : ℝ)^s := by
          rw [hWexpr, pow_succ]
          have h2 : (9/8 : ℝ)^s = (3/4)^s * (3/2)^s := by
            rw [← mul_pow]; norm_num
          rw [h2]
          field_simp
          ring
        rw [heq]
        have hnn : (0:ℝ) ≤ (3/4 : ℝ)^s := by positivity
        linarith only [hnn]
      have hpos_term : (0:ℝ) ≤ (1 - Xi s i) * U / (2 * (3:ℝ)^i) := by
        apply div_nonneg _ (by positivity)
        exact mul_nonneg (by linarith [hXi_le1]) hUpos.le
      linarith only [hterm1, hterm2, hpos_term, h2, h3, heps]
  exact ⟨hA, hD, hE⟩

theorem peakScaled_le_of_forall {s δ d : ℕ} {B : ℝ}
    (h : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → ∃ i ≤ min (s+2) (s+d),
      min (gapA s δ d i c) (min (gapD s δ d i c) (gapE s δ d i c)) ≤ B) :
    peakScaled s δ d ≤ B := by
  unfold peakScaled
  apply csSup_le
  · exact ⟨_, 0, ⟨le_refl 0, by norm_num⟩, rfl⟩
  · rintro x ⟨c, hc, rfl⟩
    obtain ⟨i, hi, hbound⟩ := h c hc.1 hc.2
    have hle := Finset.inf'_le
      (fun i => min (gapA s δ d i c)
        (min (gapD s δ d i c) (gapE s δ d i c)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact le_trans hle hbound

theorem le_peakScaled_of_forall {s : ℕ} {B Ubound : ℝ}
    (hlow : ∀ i ≤ s + 2,
      B ≤ gapA s 2 (2*s+2) i (9 / (4 * Uu (2*s+2))) ∧
      B ≤ gapD s 2 (2*s+2) i (9 / (4 * Uu (2*s+2))) ∧
      B ≤ gapE s 2 (2*s+2) i (9 / (4 * Uu (2*s+2))))
    (hupp : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → ∃ i ≤ min (s+2) (s + (2*s+2)),
      min (gapA s 2 (2*s+2) i c)
        (min (gapD s 2 (2*s+2) i c) (gapE s 2 (2*s+2) i c)) ≤ Ubound) :
    B ≤ peakScaled s 2 (2*s+2) := by
  unfold peakScaled
  have hc0_mem : 9 / (4 * Uu (2*s+2)) ∈ Set.Icc (0:ℝ) 2 := by
    constructor
    · exact div_nonneg (by norm_num)
        (mul_nonneg (by norm_num) (Uu_pos _).le)
    · have hUge : (9:ℝ)/4 ≤ Uu (2*s+2) := by
        unfold Uu
        calc (9:ℝ)/4 = (3/2)^2 := by norm_num
          _ ≤ (3/2)^(2*s+2) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * Uu (2*s+2))]
      nlinarith only [hUge]
  refine le_trans ?_ (le_csSup ?_ ⟨9 / (4 * Uu (2*s+2)), hc0_mem, rfl⟩)
  · apply Finset.le_inf'
    intro i hi
    have hi' : i ≤ s + 2 :=
      le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (min_le_left _ _)
    obtain ⟨hA, hD, hE⟩ := hlow i hi'
    exact le_min hA (le_min hD hE)
  · refine ⟨Ubound, ?_⟩
    rintro x ⟨c, hc, rfl⟩
    obtain ⟨i, hi, hbound⟩ := hupp c hc.1 hc.2
    have hle := Finset.inf'_le
      (fun i => min (gapA s 2 (2*s+2) i c)
        (min (gapD s 2 (2*s+2) i c) (gapE s 2 (2*s+2) i c)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact le_trans hle hbound

/-- Eps form of the 5/8 peak-excess limit (af986). -/
theorem peak_eps {eps : ℝ} (heps : 0 < eps) :
    ∃ S : ℕ, ∀ s ≥ S,
      (∀ δ ≥ 2, ∀ d : ℕ, peakScaled s δ d ≤ 5/8 + eps) ∧
      5/8 - eps ≤ peakScaled s 2 (2*s+2) := by
  obtain ⟨S1, hS1⟩ := upper_pointwise heps
  obtain ⟨S2, hS2⟩ := upper_pointwise (show (0:ℝ) < 1 by norm_num)
  obtain ⟨S3, hS3⟩ := lower_pointwise heps
  refine ⟨max (max S1 S2) S3, fun s hs => ?_⟩
  have hs1 : s ≥ S1 := le_trans (le_max_of_le_left (le_max_left _ _)) hs
  have hs2 : s ≥ S2 := le_trans (le_max_of_le_left (le_max_right _ _)) hs
  have hs3 : s ≥ S3 := le_trans (le_max_right _ _) hs
  constructor
  · intro δ hδ d
    exact peakScaled_le_of_forall (hS1 s hs1 δ hδ d)
  · exact le_peakScaled_of_forall (hS3 s hs3)
      (hS2 s hs2 2 (le_refl 2) (2*s+2))

end
end PeakExcess58
