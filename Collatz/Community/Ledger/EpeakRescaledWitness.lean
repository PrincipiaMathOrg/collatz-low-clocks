import Mathlib
import Collatz.Community.Ledger.PeakExcessGeneralA

namespace EpeakRescaledWitness

open PeakExcessGeneralA

noncomputable section

/-- Rescaled `E_peak` witness at `c_t = 9/(4Uc)`, `Uc = (3/2)^(t+2)`,
generalising the landed `EpeakSharpWitness` (`t = 2s`) case.
Gap lines are the landed `PeakExcessGeneralA` gaps with `a = 2`, `d = t+2`. -/
def V (s : ℕ) : ℝ := Vv s
def Uc (t : ℕ) : ℝ := Uu (t + 2)
def Yc (s δ : ℕ) : ℝ := (1 / 2 : ℝ) ^ (s + δ)
def Kval (s δ t : ℕ) : ℝ := Yc s δ * Uc t
def ct (t : ℕ) : ℝ := 9 / (4 * Uc t)
def target (s t : ℕ) : ℝ := 5 / 8 - 3 / V s + 9 / (2 * Uc t)
def c1 (s t : ℕ) : ℝ := (1 - 4 / (9 * V s)) * ct t

theorem V_pos (s : ℕ) : 0 < V s := by unfold V Vv; positivity
theorem Uc_pos (t : ℕ) : 0 < Uc t := by unfold Uc Uu; positivity
theorem Yc_pos (s δ : ℕ) : 0 < Yc s δ := by unfold Yc; positivity
theorem K_pos (s δ t : ℕ) : 0 < Kval s δ t :=
  mul_pos (Yc_pos s δ) (Uc_pos t)

theorem V_ge (s : ℕ) (hs : 16 ≤ s) : 100 ≤ V s := by
  unfold V Vv
  calc (100 : ℝ) ≤ (3 / 2 : ℝ) ^ 16 := by norm_num
    _ ≤ (3 / 2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs

theorem YcV_eq (s δ : ℕ) : Yc s δ * V s = (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ δ := by
  unfold Yc V Vv
  rw [pow_add, show (1 / 2 : ℝ) ^ s * (1 / 2) ^ δ * (3 / 2) ^ s
      = ((1 / 2) ^ s * (3 / 2) ^ s) * (1 / 2) ^ δ by ring, ← mul_pow]
  norm_num

theorem YcV_le (s δ : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ) :
    Yc s δ * V s ≤ 3 / 1000 := by
  rw [YcV_eq]
  have h1 : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have h2 : (1 / 2 : ℝ) ^ δ ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ δ ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ
      _ = 1 / 4 := by norm_num
  calc (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ δ
      ≤ (3 / 4 : ℝ) ^ 16 * (1 / 4) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ 3 / 1000 := by norm_num

theorem Yc_le (s δ : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ) :
    Yc s δ ≤ 3 / (1000 * V s) := by
  have h := YcV_le s δ hs hδ
  rw [le_div_iff₀ (by have := V_pos s; positivity : (0:ℝ) < 1000 * V s)]
  linarith [h]

theorem Yc_small (s δ : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ) :
    Yc s δ ≤ 1 / 100000 := by
  unfold Yc
  calc (1 / 2 : ℝ) ^ (s + δ) ≤ (1 / 2 : ℝ) ^ 18 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ 1 / 100000 := by norm_num

theorem invUc_le (s δ t : ℕ) (hK : 3 ≤ Kval s δ t) :
    1 / Uc t ≤ Yc s δ / 3 := by
  rw [div_le_div_iff₀ (Uc_pos t) (by norm_num : (0:ℝ) < 3)]
  unfold Kval at hK
  nlinarith [hK, Uc_pos t, Yc_pos s δ]

theorem K_ne_three (s δ t : ℕ) : Kval s δ t ≠ 3 := by
  intro hK
  have h1 : (3 : ℝ) * 2 ^ (s + δ + t + 2) = 3 ^ (t + 2) := by
    have hUc : Uc t = 3 ^ (t + 2) / 2 ^ (t + 2) := by
      unfold Uc Uu; rw [div_pow]
    have hYc : Yc s δ = 1 / 2 ^ (s + δ) := by
      unfold Yc; rw [div_pow, one_pow]
    unfold Kval at hK
    rw [hYc, hUc] at hK
    have hpos : (0 : ℝ) < 2 ^ (s + δ) * 2 ^ (t + 2) := by positivity
    field_simp at hK
    have h2 : (2 : ℝ) ^ (s + δ) * 2 ^ (t + 2) = 2 ^ (s + δ + t + 2) := by
      rw [← pow_add]; congr 1
    linarith [hK, h2]
  have hnat : 3 * 2 ^ (s + δ + t + 2) = 3 ^ (t + 2) := by
    exact_mod_cast h1
  have hmod := congrArg (· % 2) hnat
  simp [Nat.mul_mod, Nat.pow_mod] at hmod

theorem qq_two : qq 2 = 1 / 4 := by unfold qq; norm_num

theorem WW_eq (s δ t : ℕ) : WW 2 s δ (t + 2) = Kval s δ t / 4 := by
  unfold WW ww Kval Yc Uc
  rw [pow_add]
  ring

theorem ww_eq (s δ : ℕ) : ww 2 s δ = Yc s δ / 4 := by
  unfold ww Yc
  rw [show s + 2 + δ = (s + δ) + 2 by ring, pow_add]
  ring

theorem Yi_eq (s δ i : ℕ) (hi : i ≤ s + 2) :
    Yi δ i = Yc s δ * 2 ^ (s + 2 - i) / 4 := by
  apply mul_right_cancel₀ (b := (2 : ℝ) ^ (i + δ)) (by positivity)
  have hL : Yi δ i * 2 ^ (i + δ) = 1 := by
    unfold Yi; rw [← mul_pow]; norm_num
  have hR : Yc s δ * 2 ^ (s + 2 - i) / 4 * 2 ^ (i + δ) = 1 := by
    unfold Yc
    rw [div_mul_eq_mul_div, mul_assoc, ← pow_add,
      show s + 2 - i + (i + δ) = (s + δ) + 2 by omega, pow_add]
    field_simp
    rw [show (1 / 2 : ℝ) ^ s * (1 / 2) ^ δ * 2 ^ (s + δ + 2) = ((1 / 2) ^ (s + δ) * 2 ^ (s + δ)) * 4 by rw [pow_add, pow_add]; ring, show (1 / 2 : ℝ) ^ (s + δ) * 2 ^ (s + δ) = 1 by rw [← mul_pow]; norm_num]; norm_num
  rw [hL, hR]

theorem YiUc_eq (s δ t i : ℕ) (hi : i ≤ s + 2) :
    Yi δ i * Uu (t + 2) = Kval s δ t * 2 ^ (s + 2 - i) / 4 := by
  rw [Yi_eq s δ i hi]; unfold Kval Uc; ring

theorem pp_eq (s i : ℕ) (hi : i ≤ s + 2) :
    pp s i = 9 / 4 * (2 / 3 : ℝ) ^ (s + 2 - i) := by
  apply mul_right_cancel₀ (b := (3 / 2 : ℝ) ^ (s + 2 - i)) (by positivity)
  have hL : pp s i * (3 / 2 : ℝ) ^ (s + 2 - i) = 9 / 4 := by
    unfold pp Vv
    rw [div_mul_eq_mul_div, ← pow_add, show i + (s + 2 - i) = s + 2 by omega,
      pow_add]
    field_simp
    norm_num
  have hR : 9 / 4 * (2 / 3 : ℝ) ^ (s + 2 - i) * (3 / 2 : ℝ) ^ (s + 2 - i) = 9 / 4 := by
    rw [show 9 / 4 * (2 / 3 : ℝ) ^ (s + 2 - i) * (3 / 2) ^ (s + 2 - i)
        = 9 / 4 * ((2 / 3) ^ (s + 2 - i) * (3 / 2) ^ (s + 2 - i)) by ring,
      ← mul_pow]
    norm_num
  rw [hL, hR]

theorem excessA (s δ t i : ℕ) (hi : i ≤ s + 2) :
    gapA 2 s δ (t + 2) i (ct t) - target s t =
      Kval s δ t * (2 ^ (s + 2 - i) / 2 - 1 / 2)
        + 9 / 2 * ((2 / 3 : ℝ) ^ (s + 2 - i) - 1)
        + (Kval s δ t * (2 ^ (s + 2 - i) / 4 - 1 / 4)
          + 9 / 4 * ((2 / 3 : ℝ) ^ (s + 2 - i) - 1)) * (9 / (4 * Uc t)) := by
  unfold gapA
  rw [gap_acde 2 s δ (t + 2) i hi (by omega)]
  have hYi : Yi δ i * Uu (t + 2) = Kval s δ t * 2 ^ (s + 2 - i) / 4 :=
    YiUc_eq s δ t i hi
  rw [qq_two, WW_eq, hYi, pp_eq s i hi]
  have hXiYi : Xi 2 s i * (Yi δ i * Uu (t + 2)) = Kval s δ t / 4 := by
    rw [hYi]
    unfold Xi
    rw [qq_two]
    field_simp
    have hpow : (1 / 2 : ℝ) ^ s * 2 ^ (s + 2 - i) = 4 * (1 / 2 : ℝ) ^ i := by
      apply mul_right_cancel₀ (b := (1 / 2 : ℝ) ^ (s + 2 - i)) (by positivity)
      rw [show (1 / 2 : ℝ) ^ s * 2 ^ (s + 2 - i) * (1 / 2) ^ (s + 2 - i)
            = (1 / 2) ^ s * (2 ^ (s + 2 - i) * (1 / 2) ^ (s + 2 - i)) by ring,
        ← mul_pow]
      norm_num
      rw [show 4 * (1 / 2 : ℝ) ^ i * (1 / 2) ^ (s + 2 - i)
            = 4 * ((1 / 2) ^ i * (1 / 2) ^ (s + 2 - i)) by ring,
        ← pow_add, show i + (s + 2 - i) = s + 2 by omega, pow_add]
      ring
    linear_combination Kval s δ t * hpow
  rw [show 2 * (1 - Xi 2 s i) * Yi δ i * Uu (t + 2)
        = 2 * (Kval s δ t * 2 ^ (s + 2 - i) / 4) - 2 * (Kval s δ t / 4) by
      linear_combination 2 * hYi - 2 * hXiYi]
  have hUu : Uu (t + 2) = Uc t := rfl
  rw [hUu, show Vv s = V s from rfl]
  unfold ct target
  have hV : V s ≠ 0 := ne_of_gt (V_pos s)
  have hU : Uc t ≠ 0 := ne_of_gt (Uc_pos t)
  field_simp
  ring

theorem excessD (s δ t i : ℕ) (hi : i ≤ s + 2) :
    gapD 2 s δ (t + 2) i (ct t) - target s t =
      2 / V s - 9 * Yc s δ / 8 - 81 / (16 * Uc t) - 9 / (4 * Uc t * V s)
        - Yc s δ / V s + 2 * Yi δ i / V s
        + (3 / 2 : ℝ) ^ i * Yc s δ / (2 * V s)
        + 9 * Yi δ i / (4 * Uc t * V s)
        + 9 * (3 / 2 : ℝ) ^ i * Yc s δ / (16 * Uc t * V s) := by
  unfold gapD
  rw [gap_deac 2 s δ (t + 2) i hi (by omega)]
  rw [qq_two, WW_eq, ww_eq]
  have hUu : Uu (t + 2) = Uc t := rfl
  rw [hUu, show Vv s = V s from rfl]
  unfold ct target pp Kval
  rw [show Vv s = V s from rfl]
  have hV : V s ≠ 0 := ne_of_gt (V_pos s)
  have hU : Uc t ≠ 0 := ne_of_gt (Uc_pos t)
  field_simp
  ring

theorem excessE (s δ t i : ℕ) (hi : i ≤ s + 2) :
    gapE 2 s δ (t + 2) i (ct t) - target s t =
      2 / V s + Kval s δ t / 2 - 81 / (16 * Uc t) - 9 * Kval s δ t / (16 * Uc t)
        + 9 / (4 * Uc t * V s)
        - (9 / 2 + Kval s δ t) * (2 / 3 : ℝ) ^ i
        + Kval s δ t * (2 ^ (s + 2 - i) / 2 * (2 / 3 : ℝ) ^ i)
        + 9 * Kval s δ t / (16 * Uc t) * (2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i) := by
  unfold gapE
  rw [gap_eacd 2 s δ (t + 2) i hi (by omega)]
  rw [qq_two, WW_eq]
  have hq : ((3 / 2 : ℝ) ^ i)⁻¹ = (2 / 3 : ℝ) ^ i := by
    rw [← inv_pow]; norm_num
  have hYi : Yi δ i * Uu (t + 2) / (3 / 2 : ℝ) ^ i
      = Kval s δ t * 2 ^ (s + 2 - i) / 4 * (2 / 3 : ℝ) ^ i := by
    rw [show Yi δ i * Uu (t + 2) = Kval s δ t * 2 ^ (s + 2 - i) / 4 from
      YiUc_eq s δ t i hi, div_eq_mul_inv, hq]
  have hU : Uu (t + 2) / (3 / 2 : ℝ) ^ i = Uc t * (2 / 3 : ℝ) ^ i := by
    rw [div_eq_mul_inv, hq]; rfl
  have hWW : Kval s δ t / 4 / (3 / 2 : ℝ) ^ i
      = Kval s δ t / 4 * (2 / 3 : ℝ) ^ i := by
    rw [div_eq_mul_inv, hq]
  rw [hYi, show 2 * Yi δ i * Uu (t + 2) / (3 / 2 : ℝ) ^ i
        = 2 * (Kval s δ t * 2 ^ (s + 2 - i) / 4 * (2 / 3 : ℝ) ^ i) by
      calc 2 * Yi δ i * Uu (t + 2) / (3 / 2 : ℝ) ^ i
          = 2 * (Yi δ i * Uu (t + 2) / (3 / 2 : ℝ) ^ i) := by ring
        _ = 2 * (Kval s δ t * 2 ^ (s + 2 - i) / 4 * (2 / 3 : ℝ) ^ i) := by
            rw [hYi],
    show 2 * Uu (t + 2) / (3 / 2 : ℝ) ^ i = 2 * Uc t * (2 / 3 : ℝ) ^ i by
      calc 2 * Uu (t + 2) / (3 / 2 : ℝ) ^ i
          = 2 * (Uu (t + 2) / (3 / 2 : ℝ) ^ i) := by ring
        _ = 2 * Uc t * (2 / 3 : ℝ) ^ i := by rw [hU]; ring,
    show 4 * (Kval s δ t / 4) / (3 / 2 : ℝ) ^ i
        = Kval s δ t * (2 / 3 : ℝ) ^ i by
      calc 4 * (Kval s δ t / 4) / (3 / 2 : ℝ) ^ i
          = 4 * (Kval s δ t / 4 / (3 / 2 : ℝ) ^ i) := by ring
        _ = Kval s δ t * (2 / 3 : ℝ) ^ i := by rw [hWW]; ring,
    show Vv s = V s from rfl,
    show Uu (t + 2) = Uc t from rfl]
  unfold ct target
  have hV : V s ≠ 0 := ne_of_gt (V_pos s)
  have hU' : Uc t ≠ 0 := ne_of_gt (Uc_pos t)
  field_simp
  ring

theorem acde_top (s δ t : ℕ) :
    gapA 2 s δ (t + 2) (s + 2) (ct t) = target s t := by
  have h := excessA s δ t (s + 2) le_rfl
  simp at h
  linarith

theorem acde_next (s δ t : ℕ) :
    gapA 2 s δ (t + 2) (s + 1) (ct t)
      = target s t + (Kval s δ t - 3) * (1 / 2 + 9 / (16 * Uc t)) := by
  have h := excessA s δ t (s + 1) (by omega)
  rw [show s + 2 - (s + 1) = 1 by omega] at h
  norm_num at h ⊢
  have hU : Uc t ≠ 0 := ne_of_gt (Uc_pos t)
  have heq : (Kval s δ t * (1 / 4) + -(3 / 4)) * (9 / (4 * Uc t))
      = (Kval s δ t - 3) * (9 / (16 * Uc t)) := by
    field_simp; ring
  linarith [h, heq]

/-- Bracket in `excessA` is nonnegative for `j ≥ 2`, `K ≥ 3`. -/
theorem bracket_nonneg (s δ t i : ℕ) (hi : i ≤ s + 2)
    (hj : 2 ≤ s + 2 - i) (hK : 3 ≤ Kval s δ t) :
    0 ≤ Kval s δ t * (2 ^ (s + 2 - i) / 4 - 1 / 4)
      + 9 / 4 * ((2 / 3 : ℝ) ^ (s + 2 - i) - 1) := by
  set j := s + 2 - i with hjdef
  have hpow : (4 : ℝ) ≤ 2 ^ j := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h1 : (9 : ℝ) / 4 ≤ Kval s δ t * (2 ^ j / 4 - 1 / 4) := by
    calc (9 : ℝ) / 4 = 3 * (3 / 4) := by norm_num
      _ ≤ Kval s δ t * (2 ^ j / 4 - 1 / 4) :=
          mul_le_mul hK (by linarith) (by norm_num) (by linarith)
  have hq1 : (2 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq0 : 0 ≤ (2 / 3 : ℝ) ^ j := by positivity
  linarith [h1, hq1, hq0]

theorem excessA_nonneg (s δ t i : ℕ) (hi : i ≤ s + 2)
    (hK : 3 ≤ Kval s δ t) :
    0 ≤ gapA 2 s δ (t + 2) i (ct t) - target s t := by
  rw [excessA s δ t i hi]
  set j := s + 2 - i with hjdef
  have hq : 0 < (2 / 3 : ℝ) ^ j := by positivity
  by_cases hj0 : j = 0
  · rw [hj0]; norm_num
  by_cases hj1 : j = 1
  · rw [hj1]
    have hU := Uc_pos t
    have heq : Kval s δ t * ((2:ℝ) ^ 1 / 2 - 1 / 2)
        + 9 / 2 * ((2 / 3 : ℝ) ^ 1 - 1)
        + (Kval s δ t * ((2:ℝ) ^ 1 / 4 - 1 / 4)
          + 9 / 4 * ((2 / 3 : ℝ) ^ 1 - 1)) * (9 / (4 * Uc t))
        = (Kval s δ t - 3) * (1 / 2 + 9 / (16 * Uc t)) := by
      field_simp; ring
    rw [heq]
    have hpos : (0:ℝ) < 1 / 2 + 9 / (16 * Uc t) := by
      have := Uc_pos t; positivity
    exact mul_nonneg (by linarith [hK]) (le_of_lt hpos)
  · have hj2 : 2 ≤ j := by omega
    have hpow : (4 : ℝ) ≤ 2 ^ j := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj2
    have hmain : 9 / 2 * (2 / 3 : ℝ) ^ j
        ≤ Kval s δ t * (2 ^ j / 2 - 1 / 2)
          + 9 / 2 * ((2 / 3 : ℝ) ^ j - 1) := by
      have h1 : 3 * (2 ^ j / 2 - 1 / 2)
          ≤ Kval s δ t * (2 ^ j / 2 - 1 / 2) :=
        mul_le_mul_of_nonneg_right hK (by linarith)
      linarith
    have hb := bracket_nonneg s δ t i hi hj2 hK
    have hdiv : 0 ≤ (Kval s δ t * (2 ^ j / 4 - 1 / 4)
        + 9 / 4 * ((2 / 3 : ℝ) ^ j - 1)) * (9 / (4 * Uc t)) :=
      mul_nonneg hb (by have := Uc_pos t; positivity)
    linarith [hmain, hdiv, hq]

theorem acde_gt (s δ t i : ℕ) (hi : i ≤ s + 2) (hne : i ≠ s + 2)
    (hK : 3 ≤ Kval s δ t) :
    target s t < gapA 2 s δ (t + 2) i (ct t) := by
  by_cases hj1 : i = s + 1
  · rw [hj1, acde_next]
    have hK3 : 3 < Kval s δ t :=
      lt_of_le_of_ne hK (Ne.symm (K_ne_three s δ t))
    have hpos : (0:ℝ) < 1 / 2 + 9 / (16 * Uc t) := by
      have := Uc_pos t; positivity
    nlinarith [hK3, hpos]
  · have hj2 : 2 ≤ s + 2 - i := by omega
    have hnn := excessA_nonneg s δ t i hi hK
    -- strict: main term at least (9/2)(2/3)^j > 0 in the j ≥ 2 case
    have hexcess := excessA s δ t i hi
    set j := s + 2 - i with hjdef
    have hq : 0 < (2 / 3 : ℝ) ^ j := by positivity
    have hpow : (4 : ℝ) ≤ 2 ^ j := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj2
    have hmain : 9 / 2 * (2 / 3 : ℝ) ^ j
        ≤ Kval s δ t * (2 ^ j / 2 - 1 / 2)
          + 9 / 2 * ((2 / 3 : ℝ) ^ j - 1) := by
      have h1 : 3 * (2 ^ j / 2 - 1 / 2)
          ≤ Kval s δ t * (2 ^ j / 2 - 1 / 2) :=
        mul_le_mul_of_nonneg_right hK (by linarith)
      linarith
    have hb := bracket_nonneg s δ t i hi hj2 hK
    have hdiv : 0 ≤ (Kval s δ t * (2 ^ j / 4 - 1 / 4)
        + 9 / 4 * ((2 / 3 : ℝ) ^ j - 1)) * (9 / (4 * Uc t)) :=
      mul_nonneg hb (by have := Uc_pos t; positivity)
    linarith [hmain, hdiv, hq, hexcess]

theorem deac_gt (s δ t i : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hi : i ≤ s + 2) (hK : 3 ≤ Kval s δ t) :
    199 / (100 * V s) < gapD 2 s δ (t + 2) i (ct t) - target s t := by
  rw [excessD s δ t i hi]
  have hV100 := V_ge s hs
  have hV := V_pos s
  have hYc := Yc_le s δ hs hδ
  have hYsmall := Yc_small s δ hs hδ
  have hinv := invUc_le s δ t hK
  have hYi0 : 0 ≤ Yi δ i := by unfold Yi; positivity
  have hpos1 : 0 ≤ 2 * Yi δ i / V s := by positivity
  have hpos2 : 0 ≤ (3 / 2 : ℝ) ^ i * Yc s δ / (2 * V s) := by
    have := Yc_pos s δ; positivity
  have hpos3 : 0 ≤ 9 * Yi δ i / (4 * Uc t * V s) := by
    have := Uc_pos t; positivity
  have hpos4 : 0 ≤ 9 * (3 / 2 : ℝ) ^ i * Yc s δ / (16 * Uc t * V s) := by
    have := Uc_pos t; have := Yc_pos s δ; positivity
  -- negative terms, each bounded in units of 1/V
  have e1 : 9 * Yc s δ / 8 ≤ 27 / (8000 * V s) := by
    have h := hYc
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000 * V s)] at h
    rw [div_le_div_iff₀ (by norm_num) (by positivity : (0:ℝ) < 8000 * V s)]
    nlinarith [h, hV]
  have e2 : 81 / (16 * Uc t) ≤ 81 / (16000 * V s) := by
    have h1 : 81 / (16 * Uc t) = 81 / 16 * (1 / Uc t) := by ring
    rw [h1]
    calc 81 / 16 * (1 / Uc t) ≤ 81 / 16 * (Yc s δ / 3) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 27 * Yc s δ / 16 := by ring
      _ ≤ 81 / (16000 * V s) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity : (0:ℝ) < 16000 * V s)]
          have h := hYc
          rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000 * V s)] at h
          nlinarith [h, hV]
  have e3 : 9 / (4 * Uc t * V s) ≤ 9 / (400000 * V s) := by
    have h1 : 9 / (4 * Uc t * V s) = 9 / (4 * V s) * (1 / Uc t) := by ring
    rw [h1]
    calc 9 / (4 * V s) * (1 / Uc t) ≤ 9 / (4 * V s) * (Yc s δ / 3) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 3 * Yc s δ / (4 * V s) := by ring
      _ ≤ 9 / (400000 * V s) := by
          rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 4 * V s)
            (by positivity : (0:ℝ) < 400000 * V s)]
          nlinarith [hYsmall, hV, hV100]
  have e4 : Yc s δ / V s ≤ 3 / (100000 * V s) := by
    rw [div_le_div_iff₀ hV (by positivity : (0:ℝ) < 100000 * V s)]
    nlinarith [hYsmall, hV]
  have hsum : 27 / (8000 * V s) + 81 / (16000 * V s) + 9 / (400000 * V s)
      + 3 / (100000 * V s) < 1 / (100 * V s) := by
    have heq : 27 / (8000 * V s) + 81 / (16000 * V s) + 9 / (400000 * V s)
        + 3 / (100000 * V s)
        = (27 / 8000 + 81 / 16000 + 9 / 400000 + 3 / 100000) / V s := by
      field_simp
    rw [heq, show (1:ℝ) / (100 * V s) = (1 / 100) / V s by field_simp]
    apply div_lt_div_of_pos_right _ hV
    norm_num
  have h2V : 2 / V s = 199 / (100 * V s) + 1 / (100 * V s) := by
    field_simp; ring
  linarith [e1, e2, e3, e4, hpos1, hpos2, hpos3, hpos4, hsum, h2V]

theorem eacd_gt (s δ t i : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hi : i ≤ s + 2) (hK : 3 ≤ Kval s δ t) :
    149 / 100 < gapE 2 s δ (t + 2) i (ct t) - target s t := by
  rw [excessE s δ t i hi]
  set j := s + 2 - i with hjdef
  set q : ℝ := (2 / 3 : ℝ) ^ i with hqdef
  have hV100 := V_ge s hs
  have hV := V_pos s
  have hq0 : 0 < q := by positivity
  have hYcV := YcV_le s δ hs hδ
  have hYsmall := Yc_small s δ hs hδ
  have hinv := invUc_le s δ t hK
  have hpos1 : 0 < 2 / V s := by positivity
  have hpos2 : 0 < 9 / (4 * Uc t * V s) := by
    have := Uc_pos t; positivity
  have hpos3 : 0 ≤ 9 * Kval s δ t / (16 * Uc t)
      * (2 ^ j * (2 / 3 : ℝ) ^ i) := by
    have := Uc_pos t; have := K_pos s δ t; positivity
  have neg1 : 81 / (16 * Uc t) ≤ 1 / 10000 := by
    have h1 : 81 / (16 * Uc t) = 81 / 16 * (1 / Uc t) := by ring
    rw [h1]
    calc 81 / 16 * (1 / Uc t) ≤ 81 / 16 * (Yc s δ / 3) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 27 * Yc s δ / 16 := by ring
      _ ≤ 1 / 10000 := by linarith [hYsmall]
  have neg2 : 9 * Kval s δ t / (16 * Uc t) ≤ 1 / 10000 := by
    have h1 : Kval s δ t / Uc t = Yc s δ := by
      unfold Kval
      have hU' : Uc t ≠ 0 := ne_of_gt (Uc_pos t)
      field_simp
    have h2 : 9 * Kval s δ t / (16 * Uc t) = 9 / 16 * (Kval s δ t / Uc t) := by
      ring
    rw [h2, h1]; linarith [hYsmall]
  have hbrack : 1491 / 1000
      < Kval s δ t / 2 - (9 / 2 + Kval s δ t) * q
        + Kval s δ t * (2 ^ j / 2 * q) := by
    by_cases hj3 : 3 ≤ j
    · have hpow : (8 : ℝ) ≤ 2 ^ j := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj3
      have h1 : (9 / 2 + Kval s δ t) * q
          ≤ Kval s δ t * (2 ^ j / 2 * q) := by
        have h2 : 9 / 2 + Kval s δ t ≤ Kval s δ t * (2 ^ j / 2) := by
          nlinarith [hK, hpow]
        calc (9 / 2 + Kval s δ t) * q
            ≤ (Kval s δ t * (2 ^ j / 2)) * q :=
              mul_le_mul_of_nonneg_right h2 (le_of_lt hq0)
          _ = Kval s δ t * (2 ^ j / 2 * q) := by ring
      linarith [hK, h1]
    · interval_cases j
      · have hi' : i = s + 2 := by omega
        have hqle : q ≤ 1 / 1000 := by
          rw [hqdef, hi']
          calc (2 / 3 : ℝ) ^ (s + 2) ≤ (2 / 3 : ℝ) ^ 18 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ ≤ 1 / 1000 := by norm_num
        norm_num
        nlinarith [hqle, hq0, hK]
      · have hi' : s + 1 ≤ i := by omega
        have hqle : q ≤ 1 / 900 := by
          rw [hqdef]
          calc (2 / 3 : ℝ) ^ i ≤ (2 / 3 : ℝ) ^ 17 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ ≤ 1 / 900 := by norm_num
        norm_num
        nlinarith [hqle, hq0, hK]
      · have hi' : s ≤ i := by omega
        have hqle : q ≤ 1 / 600 := by
          rw [hqdef]
          calc (2 / 3 : ℝ) ^ i ≤ (2 / 3 : ℝ) ^ 16 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ ≤ 1 / 600 := by norm_num
        norm_num
        nlinarith [hqle, hq0, hK]
  linarith [hbrack, neg1, neg2, hpos1, hpos2, hpos3, hK]

theorem sharp_witness (s δ t : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hK : 3 ≤ Kval s δ t) :
    (∀ i ≤ s + 2, target s t ≤ gapA 2 s δ (t + 2) i (ct t)
      ∧ target s t < gapD 2 s δ (t + 2) i (ct t)
      ∧ target s t < gapE 2 s δ (t + 2) i (ct t))
    ∧ (∀ i ≤ s + 2, gapA 2 s δ (t + 2) i (ct t) = target s t ↔ i = s + 2)
    ∧ (Finset.range (s + 3)).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun i => min (gapA 2 s δ (t + 2) i (ct t))
          (min (gapD 2 s δ (t + 2) i (ct t))
            (gapE 2 s δ (t + 2) i (ct t)))) = target s t := by
  refine ⟨fun i hi => ⟨?_, ?_, ?_⟩, fun i hi => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · by_cases hne : i = s + 2
    · rw [hne, acde_top]
    · exact le_of_lt (acde_gt s δ t i hi hne hK)
  · have hd := deac_gt s δ t i hs hδ hi hK
    have hpos : (0:ℝ) < 199 / (100 * V s) := by
      have := V_pos s; positivity
    linarith
  · have he := eacd_gt s δ t i hs hδ hi hK
    linarith
  · by_contra hne
    have := acde_gt s δ t i hi hne hK
    linarith
  · rw [h, acde_top]
  · apply le_antisymm
    · calc (Finset.range (s + 3)).inf' _ _
          ≤ min (gapA 2 s δ (t + 2) (s + 2) (ct t))
              (min (gapD 2 s δ (t + 2) (s + 2) (ct t))
                (gapE 2 s δ (t + 2) (s + 2) (ct t))) :=
            Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
        _ = target s t := by
            rw [acde_top]
            have hd := deac_gt s δ t (s + 2) hs hδ le_rfl hK
            have he := eacd_gt s δ t (s + 2) hs hδ le_rfl hK
            have hpos : (0:ℝ) < 199 / (100 * V s) := by
              have := V_pos s; positivity
            have hmin : target s t
                < min (gapD 2 s δ (t + 2) (s + 2) (ct t))
                    (gapE 2 s δ (t + 2) (s + 2) (ct t)) :=
              lt_min (by linarith) (by linarith)
            simp [min_eq_left (le_of_lt hmin)]
    · apply Finset.le_inf'
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : i ≤ s + 2 := by omega
      by_cases hne : i = s + 2
      · rw [hne, acde_top]
        have hd := deac_gt s δ t (s + 2) hs hδ le_rfl hK
        have he := eacd_gt s δ t (s + 2) hs hδ le_rfl hK
        have hpos : (0:ℝ) < 199 / (100 * V s) := by
          have := V_pos s; positivity
        have hmin : target s t
            < min (gapD 2 s δ (t + 2) (s + 2) (ct t))
                (gapE 2 s δ (t + 2) (s + 2) (ct t)) :=
          lt_min (by linarith) (by linarith)
        simp [min_eq_left (le_of_lt hmin)]
      · have ha := acde_gt s δ t i hi' hne hK
        have hd := deac_gt s δ t i hs hδ hi' hK
        have he := eacd_gt s δ t i hs hδ hi' hK
        have hpos : (0:ℝ) < 199 / (100 * V s) := by
          have := V_pos s; positivity
        exact le_min (le_of_lt ha) (le_min (by linarith) (by linarith))

theorem below_threshold (s δ t : ℕ) (hK : Kval s δ t < 3) :
    gapA 2 s δ (t + 2) (s + 1) (ct t)
      = target s t - (3 - Kval s δ t) * (1 / 2 + 9 / (16 * Uc t))
    ∧ gapA 2 s δ (t + 2) (s + 1) (ct t) < target s t := by
  rw [acde_next]
  constructor
  · ring
  · have hpos : (0:ℝ) < 1 / 2 + 9 / (16 * Uc t) := by
      have := Uc_pos t; positivity
    nlinarith [hK, hpos]

/-- Gap lines are affine in `c`; slopes in closed form. -/
def slopeA (s δ t i : ℕ) : ℝ :=
  Kval s δ t * 2 ^ (s + 2 - i) / 4 - Kval s δ t / 4 - 3 * Uc t / 2 - 1 / 4
    + pp s i
def slopeD (s δ t i : ℕ) : ℝ :=
  -Kval s δ t / 2 + Uc t / 2 - 1 / 4 + ww 2 s δ * pp s i
    + (Yi δ i - 1) / V s
def slopeE (s δ t i : ℕ) : ℝ :=
  -Kval s δ t / 4 + Uc t / 2 - 1 / 4
    + Kval s δ t * 2 ^ (s + 2 - i) / 4 * (2 / 3 : ℝ) ^ i
    - 2 * Uc t * (2 / 3 : ℝ) ^ i + 1 / V s

theorem gapA_affine (s δ t i : ℕ) (hi : i ≤ s + 2) (c : ℝ) :
    gapA 2 s δ (t + 2) i c
      = gapA 2 s δ (t + 2) i (ct t) + (c - ct t) * slopeA s δ t i := by
  unfold gapA slopeA
  rw [gap_acde 2 s δ (t + 2) i hi (by omega) c,
    gap_acde 2 s δ (t + 2) i hi (by omega) (ct t),
    qq_two, WW_eq, YiUc_eq s δ t i hi]
  have hUu : Uu (t + 2) = Uc t := rfl
  rw [hUu]
  ring

theorem gapD_affine (s δ t i : ℕ) (hi : i ≤ s + 2) (c : ℝ) :
    gapD 2 s δ (t + 2) i c
      = gapD 2 s δ (t + 2) i (ct t) + (c - ct t) * slopeD s δ t i := by
  unfold gapD slopeD
  rw [gap_deac 2 s δ (t + 2) i hi (by omega) c,
    gap_deac 2 s δ (t + 2) i hi (by omega) (ct t),
    qq_two, WW_eq]
  have hUu : Uu (t + 2) = Uc t := rfl
  rw [hUu, show Vv s = V s from rfl]
  ring

theorem gapE_affine (s δ t i : ℕ) (hi : i ≤ s + 2) (c : ℝ) :
    gapE 2 s δ (t + 2) i c
      = gapE 2 s δ (t + 2) i (ct t) + (c - ct t) * slopeE s δ t i := by
  unfold gapE slopeE
  rw [gap_eacd 2 s δ (t + 2) i hi (by omega) c,
    gap_eacd 2 s δ (t + 2) i hi (by omega) (ct t),
    qq_two, WW_eq]
  have hq : ((3 / 2 : ℝ) ^ i)⁻¹ = (2 / 3 : ℝ) ^ i := by
    rw [← inv_pow]; norm_num
  have hYi : Yi δ i * Uu (t + 2) / (3 / 2 : ℝ) ^ i
      = Kval s δ t * 2 ^ (s + 2 - i) / 4 * (2 / 3 : ℝ) ^ i := by
    rw [show Yi δ i * Uu (t + 2) = Kval s δ t * 2 ^ (s + 2 - i) / 4 from
      YiUc_eq s δ t i hi, div_eq_mul_inv, hq]
  have hU : Uu (t + 2) / (3 / 2 : ℝ) ^ i = Uc t * (2 / 3 : ℝ) ^ i := by
    rw [div_eq_mul_inv, hq]; rfl
  have hWW : Kval s δ t / 4 / (3 / 2 : ℝ) ^ i
      = Kval s δ t / 4 * (2 / 3 : ℝ) ^ i := by
    rw [div_eq_mul_inv, hq]
  rw [hYi, show 2 * Yi δ i * Uu (t + 2) / (3 / 2 : ℝ) ^ i
        = 2 * (Kval s δ t * 2 ^ (s + 2 - i) / 4 * (2 / 3 : ℝ) ^ i) by
      calc 2 * Yi δ i * Uu (t + 2) / (3 / 2 : ℝ) ^ i
          = 2 * (Yi δ i * Uu (t + 2) / (3 / 2 : ℝ) ^ i) := by ring
        _ = 2 * (Kval s δ t * 2 ^ (s + 2 - i) / 4 * (2 / 3 : ℝ) ^ i) := by
            rw [hYi],
    show 2 * Uu (t + 2) / (3 / 2 : ℝ) ^ i = 2 * Uc t * (2 / 3 : ℝ) ^ i by
      calc 2 * Uu (t + 2) / (3 / 2 : ℝ) ^ i
          = 2 * (Uu (t + 2) / (3 / 2 : ℝ) ^ i) := by ring
        _ = 2 * Uc t * (2 / 3 : ℝ) ^ i := by rw [hU]; ring,
    show 4 * (Kval s δ t / 4) / (3 / 2 : ℝ) ^ i
        = Kval s δ t * (2 / 3 : ℝ) ^ i by
      calc 4 * (Kval s δ t / 4) / (3 / 2 : ℝ) ^ i
          = 4 * (Kval s δ t / 4 / (3 / 2 : ℝ) ^ i) := by ring
        _ = Kval s δ t * (2 / 3 : ℝ) ^ i := by rw [hWW]; ring,
    show Vv s = V s from rfl, show Uu (t + 2) = Uc t from rfl]
  ring

theorem c1_sub (s t : ℕ) : c1 s t - ct t = -1 / (V s * Uc t) := by
  unfold c1 ct
  have hV : V s ≠ 0 := ne_of_gt (V_pos s)
  have hU : Uc t ≠ 0 := ne_of_gt (Uc_pos t)
  field_simp
  ring

theorem K_div_Uc (s δ t : ℕ) : Kval s δ t / Uc t = Yc s δ := by
  unfold Kval
  have hU' : Uc t ≠ 0 := ne_of_gt (Uc_pos t)
  field_simp

theorem pp_le (s i : ℕ) (hi : i ≤ s + 2) : pp s i ≤ 9 / 4 := by
  rw [pp_eq s i hi]
  have h : (2 / 3 : ℝ) ^ (s + 2 - i) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  linarith [h]

theorem Yi_le_one (δ i : ℕ) : Yi δ i ≤ 1 := by
  unfold Yi; exact pow_le_one₀ (by norm_num) (by norm_num)

theorem excessA_ge_two (s δ t i : ℕ) (hi : i ≤ s + 2)
    (hj : 2 ≤ s + 2 - i) (hK : 3 ≤ Kval s δ t) :
    2 ≤ gapA 2 s δ (t + 2) i (ct t) - target s t := by
  rw [excessA s δ t i hi]
  set j := s + 2 - i with hjdef
  have hb := bracket_nonneg s δ t i hi hj hK
  have hdiv : 0 ≤ (Kval s δ t * (2 ^ j / 4 - 1 / 4)
      + 9 / 4 * ((2 / 3 : ℝ) ^ j - 1)) * (9 / (4 * Uc t)) :=
    mul_nonneg hb (by have := Uc_pos t; positivity)
  have hq0 : 0 < (2 / 3 : ℝ) ^ j := by positivity
  by_cases hj2 : j = 2
  · rw [hj2] at hdiv ⊢
    norm_num at hdiv ⊢
    linarith [hK, hdiv]
  · have hj3 : 3 ≤ j := by omega
    have hpow : (8 : ℝ) ≤ 2 ^ j := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj3
    have hq1 : (2 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [hK, hpow, hq1, hdiv]

theorem shiftedA (s δ t i : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hi : i ≤ s + 2) (hK : 3 ≤ Kval s δ t) :
    5 / 8 - 151 / (100 * V s) ≤ gapA 2 s δ (t + 2) i (c1 s t) := by
  have hV := V_pos s
  have hV100 := V_ge s hs
  have hU := Uc_pos t
  have hYsmall := Yc_small s δ hs hδ
  have hinv := invUc_le s δ t hK
  rw [gapA_affine s δ t i hi (c1 s t), c1_sub]
  have hexc := excessA_nonneg s δ t i hi hK
  -- slope / (V*Uc) decomposition
  have hslope : slopeA s δ t i / (V s * Uc t)
      = Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s) - 3 / (2 * V s)
        - 1 / (4 * V s * Uc t) + pp s i / (V s * Uc t) := by
    unfold slopeA
    have hK' : Kval s δ t = Yc s δ * Uc t := rfl
    rw [hK']
    field_simp
  have hpp : pp s i / (V s * Uc t) ≤ 1 / (10000 * V s) := by
    have h1 : pp s i / (V s * Uc t) = (pp s i * (1 / Uc t)) / V s := by ring
    rw [h1, div_le_div_iff₀ hV (by positivity : (0:ℝ) < 10000 * V s)]
    have hpp' := pp_le s i hi
    have hpp0 : 0 ≤ pp s i := by
      rw [pp_eq s i hi]; positivity
    have hinv0 : 0 ≤ 1 / Uc t := by positivity
    have hprod : pp s i * (1 / Uc t) ≤ 1 / 10000 := by
      calc pp s i * (1 / Uc t) ≤ 9 / 4 * (Yc s δ / 3) :=
            mul_le_mul hpp' hinv hinv0 (by norm_num)
        _ ≤ 1 / 10000 := by linarith [hYsmall]
    nlinarith [hprod, hV, hV100]
  have htarget : target s t = 5 / 8 - 3 / V s + 9 / (2 * Uc t) := rfl
  have hposU : 0 < 9 / (2 * Uc t) := by positivity
  have hpos1 : 0 < 1 / (4 * V s * Uc t) := by positivity
  by_cases hj : 2 ≤ s + 2 - i
  · have hge2 := excessA_ge_two s δ t i hi hj hK
    have hYterm : Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s) ≤ 1 / V s := by
      have hYi : Yc s δ * 2 ^ (s + 2 - i) / 4 = Yi δ i := by
        rw [Yi_eq s δ i hi]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * V s)]
      have hYi1 := Yi_le_one δ i
      have hY0 := Yc_pos s δ
      have hVinv : 1 / V s * V s = 1 := by field_simp
      nlinarith [hYi, hYi1, hY0, hV, hVinv]
    -- gap = target + excess - slope/(V Uc)
    have heq : gapA 2 s δ (t + 2) i (ct t)
        + (-1 / (V s * Uc t)) * slopeA s δ t i
        = target s t + (gapA 2 s δ (t + 2) i (ct t) - target s t)
          - slopeA s δ t i / (V s * Uc t) := by ring
    rw [heq, hslope, htarget]
    have h1V : (1:ℝ) / V s ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hV (by norm_num)]; linarith [hV100]
    have hcoefV : (151:ℝ) / (100 * V s) = 151 / 100 * (1 / V s)
        ∧ (3:ℝ) / (2 * V s) = 3 / 2 * (1 / V s)
        ∧ (1:ℝ) / (10000 * V s) = 1 / 10000 * (1 / V s) := by
      refine ⟨by ring, by ring, by ring⟩
    have h3V : (3:ℝ) / V s = 2 * (3 / (2 * V s)) := by ring
    linarith [hge2, hYterm, hpp, hposU, hpos1, h1V, hV, htarget, hcoefV.1, hcoefV.2.1, hcoefV.2.2, h3V]
  · have hj01 : s + 2 - i = 0 ∨ s + 2 - i = 1 := by omega
    have hYterm : Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s)
        ≤ 1 / (10000 * V s) := by
      rcases hj01 with h | h <;> rw [h] <;> norm_num
      · positivity
      · calc Yc s δ / (4 * V s) = (Yc s δ / 4) / V s := by ring
          _ ≤ (1 / 400000) / V s :=
              div_le_div_of_nonneg_right (by linarith [hYsmall]) (le_of_lt hV)
          _ ≤ (1 / 10000) / V s :=
              div_le_div_of_nonneg_right (by norm_num) (le_of_lt hV)
          _ = (V s)⁻¹ * (1 / 10000) := by ring
    have heq : gapA 2 s δ (t + 2) i (ct t)
        + (-1 / (V s * Uc t)) * slopeA s δ t i
        = target s t + (gapA 2 s δ (t + 2) i (ct t) - target s t)
          - slopeA s δ t i / (V s * Uc t) := by ring
    rw [heq, hslope, htarget]
    have hcoef : (3:ℝ) / (2 * V s) - 1 / (10000 * V s) - 1 / (10000 * V s)
        ≥ 149 / (100 * V s) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity : (0:ℝ) < 100 * V s)]
      have hVne : V s ≠ 0 := ne_of_gt hV
      field_simp
      nlinarith [hV]
    have hcoefV : (151:ℝ) / (100 * V s) = 151 / 100 * (1 / V s)
        ∧ (3:ℝ) / (2 * V s) = 3 / 2 * (1 / V s) := by
      refine ⟨by ring, by ring⟩
    have h149 : (149:ℝ) / (100 * V s) = 149 / 100 * (1 / V s) := by ring
    have h10000 : (1:ℝ) / (10000 * V s) = 1 / 10000 * (1 / V s) := by ring
    have hslope_le : Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s)
        - 3 / (2 * V s) - 1 / (4 * V s * Uc t) + pp s i / (V s * Uc t)
        ≤ -149 / (100 * V s) := by
      have hneg : (-1 : ℝ) / (4 * V s * Uc t) ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr (le_of_lt hpos1)
      calc Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s)
            - 3 / (2 * V s) - 1 / (4 * V s * Uc t) + pp s i / (V s * Uc t)
          = Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s) + pp s i / (V s * Uc t)
            + (-3 / (2 * V s)) + (-1 / (4 * V s * Uc t)) := by ring
        _ ≤ 1 / (10000 * V s) + 1 / (10000 * V s) + (-3 / (2 * V s)) + 0 :=
            add_le_add (add_le_add (add_le_add hYterm hpp) le_rfl) hneg
        _ = -(3 / (2 * V s) - 1 / (10000 * V s) - 1 / (10000 * V s)) := by ring
        _ ≤ -(149 / (100 * V s)) := neg_le_neg hcoef
        _ = -149 / (100 * V s) := by ring
    have hnonneg : (0:ℝ) ≤ (gapA 2 s δ (t + 2) i (ct t)
          - (5 / 8 - 3 / V s + 9 / (2 * Uc t))) + 9 / (2 * Uc t)
        + (-149 / (100 * V s) - (Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s)
          - 3 / (2 * V s) - 1 / (4 * V s * Uc t) + pp s i / (V s * Uc t))) :=
      add_nonneg (add_nonneg hexc (le_of_lt hposU)) (by linarith only [hslope_le])
    calc (5:ℝ) / 8 - 151 / (100 * V s)
        ≤ 5 / 8 - 151 / (100 * V s) + ((gapA 2 s δ (t + 2) i (ct t)
            - (5 / 8 - 3 / V s + 9 / (2 * Uc t))) + 9 / (2 * Uc t)
          + (-149 / (100 * V s) - (Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s)
            - 3 / (2 * V s) - 1 / (4 * V s * Uc t) + pp s i / (V s * Uc t)))) :=
          le_add_of_nonneg_right hnonneg
      _ = 5 / 8 - 3 / V s + 9 / (2 * Uc t)
            + (gapA 2 s δ (t + 2) i (ct t)
              - (5 / 8 - 3 / V s + 9 / (2 * Uc t)))
            - (Yc s δ * (2 ^ (s + 2 - i) - 1) / (4 * V s)
              - 3 / (2 * V s) - 1 / (4 * V s * Uc t)
              + pp s i / (V s * Uc t)) := by ring

theorem shiftedD (s δ t i : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hi : i ≤ s + 2) (hK : 3 ≤ Kval s δ t) :
    5 / 8 - 151 / (100 * V s) ≤ gapD 2 s δ (t + 2) i (c1 s t) := by
  have hV := V_pos s
  have hU := Uc_pos t
  have hYsmall := Yc_small s δ hs hδ
  rw [gapD_affine s δ t i hi (c1 s t), c1_sub]
  have hexc := deac_gt s δ t i hs hδ hi hK
  have hslope : slopeD s δ t i / (V s * Uc t)
      = -Yc s δ / (2 * V s) + 1 / (2 * V s) - 1 / (4 * V s * Uc t)
        + ww 2 s δ * pp s i / (V s * Uc t)
        + (Yi δ i - 1) / (V s * V s * Uc t) := by
    unfold slopeD
    have hK' : Kval s δ t = Yc s δ * Uc t := rfl
    rw [hK']
    field_simp
  have hwwpp : ww 2 s δ * pp s i / (V s * Uc t) ≤ 1 / (4 * V s * Uc t) := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < V s * Uc t)
      (by positivity : (0:ℝ) < 4 * V s * Uc t)]
    rw [ww_eq]
    have hpp' := pp_le s i hi
    have hpp0 : 0 ≤ pp s i := by rw [pp_eq s i hi]; positivity
    have hprod : Yc s δ / 4 * pp s i ≤ 1 / 4 := by
      calc Yc s δ / 4 * pp s i ≤ 1 / 400000 * (9 / 4) :=
            mul_le_mul (by linarith [hYsmall]) hpp' hpp0 (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    have hprod2 := mul_le_mul_of_nonneg_right hprod
      (le_of_lt (mul_pos hV hU))
    nlinarith [hprod2, hV, hU]
  have hYi_term : (Yi δ i - 1) / (V s * V s * Uc t) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith [Yi_le_one δ i]
    · positivity
  have heq : gapD 2 s δ (t + 2) i (ct t)
      + (-1 / (V s * Uc t)) * slopeD s δ t i
      = target s t + (gapD 2 s δ (t + 2) i (ct t) - target s t)
        - slopeD s δ t i / (V s * Uc t) := by ring
  rw [heq, hslope]
  have htarget : target s t = 5 / 8 - 3 / V s + 9 / (2 * Uc t) := rfl
  rw [htarget]
  have hposU : 0 < 9 / (2 * Uc t) := by positivity
  have hYpos : 0 < Yc s δ / (2 * V s) := by
    have := Yc_pos s δ; positivity
  have hcoefV : (151:ℝ) / (100 * V s) = 151 / 100 * (1 / V s)
        ∧ (199:ℝ) / (100 * V s) = 199 / 100 * (1 / V s)
        ∧ (1:ℝ) / (2 * V s) = 1 / 2 * (1 / V s) := by
      refine ⟨by ring, by ring, by ring⟩
  have h3V : (3:ℝ) / V s = 6 * (1 / (2 * V s)) := by ring
  have h199 : (199:ℝ) / (100 * V s) = 199 / 50 * (1 / (2 * V s)) := by ring
  have hpos1 : 0 < 1 / (4 * V s * Uc t) := by positivity
  have hslope_le : -Yc s δ / (2 * V s) + 1 / (2 * V s)
      - 1 / (4 * V s * Uc t) + ww 2 s δ * pp s i / (V s * Uc t)
      + (Yi δ i - 1) / (V s * V s * Uc t) ≤ 1 / (2 * V s) := by
    have h1 : -Yc s δ / (2 * V s) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (le_of_lt hYpos)
    have h2 : (-1 : ℝ) / (4 * V s * Uc t) + ww 2 s δ * pp s i / (V s * Uc t)
        ≤ 0 := by
      have h3 : ww 2 s δ * pp s i / (V s * Uc t) - 1 / (4 * V s * Uc t) ≤ 0 :=
        sub_nonpos.mpr hwwpp
      calc (-1 : ℝ) / (4 * V s * Uc t) + ww 2 s δ * pp s i / (V s * Uc t)
          = ww 2 s δ * pp s i / (V s * Uc t) - 1 / (4 * V s * Uc t) := by ring
        _ ≤ 0 := h3
    calc -Yc s δ / (2 * V s) + 1 / (2 * V s)
          - 1 / (4 * V s * Uc t) + ww 2 s δ * pp s i / (V s * Uc t)
          + (Yi δ i - 1) / (V s * V s * Uc t)
        = (-Yc s δ / (2 * V s)) + 1 / (2 * V s)
          + ((-1 : ℝ) / (4 * V s * Uc t) + ww 2 s δ * pp s i / (V s * Uc t))
          + (Yi δ i - 1) / (V s * V s * Uc t) := by ring
      _ ≤ 0 + 1 / (2 * V s) + 0 + 0 :=
          add_le_add (add_le_add (add_le_add h1 le_rfl) h2) hYi_term
      _ = 1 / (2 * V s) := by ring
  have hid : (3:ℝ) / V s + 1 / (2 * V s) - 199 / (100 * V s)
      = 151 / (100 * V s) := by ring
  linarith only [hexc, hslope_le, htarget, hposU, hid]

theorem shiftedE (s δ t i : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hi : i ≤ s + 2) (hK : 3 ≤ Kval s δ t) :
    5 / 8 - 151 / (100 * V s) ≤ gapE 2 s δ (t + 2) i (c1 s t) := by
  have hV := V_pos s
  have hV100 := V_ge s hs
  have hU := Uc_pos t
  rw [gapE_affine s δ t i hi (c1 s t), c1_sub]
  have hexc := eacd_gt s δ t i hs hδ hi hK
  have hslope : slopeE s δ t i / (V s * Uc t)
      = -Yc s δ / (4 * V s) + 1 / (2 * V s) - 1 / (4 * V s * Uc t)
        + Yc s δ * 2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i / (4 * V s)
        - 2 * (2 / 3 : ℝ) ^ i / V s + 1 / (V s * V s * Uc t) := by
    unfold slopeE
    have hK' : Kval s δ t = Yc s δ * Uc t := rfl
    rw [hK']
    field_simp
  have hterm : Yc s δ * 2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i / (4 * V s)
      ≤ 1 / V s := by
    have hYi : Yc s δ * 2 ^ (s + 2 - i) / 4 = Yi δ i := by
      rw [Yi_eq s δ i hi]
    have hq1 : (2 / 3 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq0 : 0 ≤ (2 / 3 : ℝ) ^ i := by positivity
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * V s)]
    have hVinv : 1 / V s * V s = 1 := by field_simp
    have hprod : Yi δ i * (2 / 3 : ℝ) ^ i ≤ 1 :=
      mul_le_one₀ (Yi_le_one δ i) hq0 hq1
    nlinarith [hYi, hprod, hV, hVinv, Yc_pos s δ]
  have heq : gapE 2 s δ (t + 2) i (ct t)
      + (-1 / (V s * Uc t)) * slopeE s δ t i
      = target s t + (gapE 2 s δ (t + 2) i (ct t) - target s t)
        - slopeE s δ t i / (V s * Uc t) := by ring
  rw [heq, hslope]
  have htarget : target s t = 5 / 8 - 3 / V s + 9 / (2 * Uc t) := rfl
  rw [htarget]
  have hposU : 0 < 9 / (2 * Uc t) := by positivity
  have h1V : (1:ℝ) / V s ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hV (by norm_num)]; linarith [hV100]
  have hsmall : 1 / (V s * V s * Uc t) ≤ 1 / 1000 := by
    have hUge : (9:ℝ) / 4 ≤ Uc t := by
      unfold Uc Uu
      calc (9:ℝ) / 4 = (3 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (3 / 2 : ℝ) ^ (t + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < V s * V s * Uc t)
      (by norm_num)]
    nlinarith [hV100, hUge, hV]
  have hYpos : 0 < Yc s δ / (4 * V s) := by
    have := Yc_pos s δ; positivity
  have hqpos : 0 ≤ 2 * (2 / 3 : ℝ) ^ i / V s := by positivity
  have hpos1 : 0 < 1 / (4 * V s * Uc t) := by positivity
  have hcoefV : (151:ℝ) / (100 * V s) = 151 / 100 * (1 / V s)
        ∧ (1:ℝ) / (2 * V s) = 1 / 2 * (1 / V s) := by
      refine ⟨by ring, by ring⟩
  have h3V : (3:ℝ) / V s = 6 * (1 / (2 * V s)) := by ring
  have h151 : (151:ℝ) / (100 * V s) = 151 / 50 * (1 / (2 * V s)) := by ring
  have hslope_le : -Yc s δ / (4 * V s) + 1 / (2 * V s)
      - 1 / (4 * V s * Uc t)
      + Yc s δ * 2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i / (4 * V s)
      - 2 * (2 / 3 : ℝ) ^ i / V s + 1 / (V s * V s * Uc t)
      ≤ 1 / (2 * V s) + 1 / V s + 1 / 1000 := by
    have h1 : -Yc s δ / (4 * V s) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (le_of_lt hYpos)
    have h2 : (-1 : ℝ) / (4 * V s * Uc t) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (le_of_lt hpos1)
    have h3 : -(2 * (2 / 3 : ℝ) ^ i / V s) ≤ 0 := neg_nonpos.mpr hqpos
    calc -Yc s δ / (4 * V s) + 1 / (2 * V s)
          - 1 / (4 * V s * Uc t)
          + Yc s δ * 2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i / (4 * V s)
          - 2 * (2 / 3 : ℝ) ^ i / V s + 1 / (V s * V s * Uc t)
        = (-Yc s δ / (4 * V s)) + 1 / (2 * V s)
          + ((-1 : ℝ) / (4 * V s * Uc t))
          + Yc s δ * 2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i / (4 * V s)
          + (-(2 * (2 / 3 : ℝ) ^ i / V s)) + 1 / (V s * V s * Uc t) := by ring
      _ ≤ 0 + 1 / (2 * V s) + 0 + 1 / V s + 0 + 1 / 1000 :=
          add_le_add (add_le_add (add_le_add (add_le_add
            (add_le_add h1 le_rfl) h2) hterm) h3) hsmall
      _ = 1 / (2 * V s) + 1 / V s + 1 / 1000 := by ring
  have hid : (1:ℝ) / (2 * V s) = 1 / 2 * (1 / V s) := by ring
  linarith only [hexc, hslope_le, htarget, hposU, h1V, hid, hcoefV.1, hcoefV.2, h3V, h151]

theorem shifted_lower (s δ t : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hK : 3 ≤ Kval s δ t) :
    ∀ i ≤ s + 2, 5 / 8 - 151 / (100 * V s)
      ≤ min (gapA 2 s δ (t + 2) i (c1 s t))
          (min (gapD 2 s δ (t + 2) i (c1 s t))
            (gapE 2 s δ (t + 2) i (c1 s t))) := by
  intro i hi
  exact le_min (shiftedA s δ t i hs hδ hi hK)
    (le_min (shiftedD s δ t i hs hδ hi hK)
      (shiftedE s δ t i hs hδ hi hK))

theorem excessD_top_le (s δ t : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hK : 3 ≤ Kval s δ t) :
    gapD 2 s δ (t + 2) (s + 2) (ct t) - target s t
      ≤ 2 / V s + 1 / (1000 * V s) := by
  rw [excessD s δ t (s + 2) le_rfl]
  have hV := V_pos s
  have hV100 := V_ge s hs
  have hU := Uc_pos t
  have hYsmall := Yc_small s δ hs hδ
  have hYc := Yc_le s δ hs hδ
  have hinv := invUc_le s δ t hK
  have hYi : Yi δ (s + 2) = Yc s δ / 4 := by
    rw [Yi_eq s δ (s + 2) le_rfl]; simp
  have hpow : (3 / 2 : ℝ) ^ (s + 2) = 9 * V s / 4 := by
    unfold V Vv; rw [pow_add]; norm_num; ring
  rw [hYi, hpow]
  have neg1 : (0:ℝ) ≤ 81 / (16 * Uc t) := by positivity
  have neg2 : (0:ℝ) ≤ 9 / (4 * Uc t * V s) := by positivity
  have neg3 : (0:ℝ) ≤ Yc s δ / V s := by
    have := Yc_pos s δ; positivity
  have p1 : 2 * (Yc s δ / 4) / V s ≤ 1 / (10000 * V s) := by
    rw [div_le_div_iff₀ hV (by positivity : (0:ℝ) < 10000 * V s)]
    nlinarith [hYsmall, hV]
  have p2 : 9 * (Yc s δ / 4) / (4 * Uc t * V s) ≤ 1 / (10000 * V s) := by
    have h1 : 9 * (Yc s δ / 4) / (4 * Uc t * V s)
        = 9 * Yc s δ / 16 * (1 / Uc t) / V s := by ring
    rw [h1, div_le_div_iff₀ hV (by positivity : (0:ℝ) < 10000 * V s)]
    have hprod : Yc s δ * (1 / Uc t) ≤ 1 / 100000000 := by
      calc Yc s δ * (1 / Uc t) ≤ 1 / 100000 * (1 / 300000) :=
            mul_le_mul hYsmall (by linarith [hinv, hYsmall])
              (by positivity) (by norm_num)
        _ ≤ 1 / 100000000 := by norm_num
    nlinarith [hprod, hV, Yc_pos s δ]
  have p3 : 9 * (9 * V s / 4) * Yc s δ / (16 * Uc t * V s)
      ≤ 1 / (10000 * V s) := by
    have h1 : 9 * (9 * V s / 4) * Yc s δ / (16 * Uc t * V s)
        = 81 * Yc s δ / 64 * (1 / Uc t) := by
      field_simp; ring
    rw [h1]
    calc 81 * Yc s δ / 64 * (1 / Uc t)
        ≤ 81 * Yc s δ / 64 * (Yc s δ / 3) :=
          mul_le_mul_of_nonneg_left hinv (by
            have := Yc_pos s δ; positivity)
      _ ≤ 1 / (10000 * V s) := by
          rw [le_div_iff₀ (by positivity : (0:ℝ) < 10000 * V s)]
          have hYV := YcV_le s δ hs hδ
          nlinarith [hYsmall, hYV, hV, Yc_pos s δ]
  -- the (3/2)^(s+2) Yc/(2V) term equals 9 Yc/8, cancelling -9 Yc/8
  have hcancel : 9 * V s / 4 * Yc s δ / (2 * V s) = 9 * Yc s δ / 8 := by
    field_simp; ring
  rw [hcancel]
  have hsum : (1:ℝ) / (10000 * V s) + 1 / (10000 * V s)
      + 1 / (10000 * V s) ≤ 1 / (1000 * V s) := by
    have heq : (1:ℝ) / (10000 * V s) + 1 / (10000 * V s)
        + 1 / (10000 * V s) = (3 / 10000) / V s := by ring
    rw [heq, show (1:ℝ) / (1000 * V s) = (1 / 1000) / V s by ring]
    exact (div_le_div_iff_of_pos_right hV).mpr (by norm_num)
  linarith [neg1, neg2, neg3, p1, p2, p3, hsum]

/-- Pair upper bound: weight `r = 3/4 ∈ (0.749, 0.751)` on the DEAC line
at `i = s+2` against the ACDE top line.  For every `c ≥ 0`,
`min (gapA_top c) (gapD_top c) ≤ 5/8 - 1.49/V`. -/
theorem pair_upper (s δ t : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hK : 3 ≤ Kval s δ t) (c : ℝ) (hc : 0 ≤ c) :
    min (gapA 2 s δ (t + 2) (s + 2) c)
        (gapD 2 s δ (t + 2) (s + 2) c)
      ≤ 5 / 8 - 149 / (100 * V s) := by
  have hV := V_pos s
  have hV100 := V_ge s hs
  have hU := Uc_pos t
  have hYsmall := Yc_small s δ hs hδ
  have hYc := Yc_le s δ hs hδ
  have hinv := invUc_le s δ t hK
  -- combo slope
  set σ : ℝ := (slopeA s δ t (s + 2) + 3 * slopeD s δ t (s + 2)) / 4 with hσdef
  have hσeq : σ = 5 / 16 - 3 * Kval s δ t / 8 + 27 * Yc s δ / 64
      + 3 * (Yc s δ / 4 - 1) / (4 * V s) := by
    rw [hσdef]
    unfold slopeA slopeD
    rw [ww_eq, pp_eq s (s + 2) le_rfl, Yi_eq s δ (s + 2) le_rfl]
    simp
    field_simp
    ring
  have hσle : σ ≤ 0 := by
    rw [hσeq]
    have hterm : 3 * (Yc s δ / 4 - 1) / (4 * V s) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [hYsmall]
      · positivity
    linarith [hK, hYsmall, hterm]
  have hσge : -(3 * Kval s δ t / 8 + 1 / 100) ≤ σ := by
    rw [hσeq]
    have hterm : -(1:ℝ) / 100 ≤ 3 * (Yc s δ / 4 - 1) / (4 * V s) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 4 * V s)]
      nlinarith [hV100, hV, Yc_pos s δ]
    have hYpos : 0 < 27 * Yc s δ / 64 := by
      have := Yc_pos s δ; positivity
    linarith [hterm, hYpos]
  -- combo identity
  have hcombo : (gapA 2 s δ (t + 2) (s + 2) c
        + 3 * gapD 2 s δ (t + 2) (s + 2) c) / 4
      = target s t + 3 * (gapD 2 s δ (t + 2) (s + 2) (ct t) - target s t) / 4
        + σ * (c - ct t) := by
    rw [gapA_affine s δ t (s + 2) le_rfl c,
      gapD_affine s δ t (s + 2) le_rfl c, acde_top, hσdef]
    ring
  have hmin_le : min (gapA 2 s δ (t + 2) (s + 2) c)
        (gapD 2 s δ (t + 2) (s + 2) c)
      ≤ (gapA 2 s δ (t + 2) (s + 2) c
        + 3 * gapD 2 s δ (t + 2) (s + 2) c) / 4 := by
    rcases le_total (gapA 2 s δ (t + 2) (s + 2) c)
        (gapD 2 s δ (t + 2) (s + 2) c) with h | h
    · rw [min_eq_left h]; linarith [h]
    · rw [min_eq_right h]; linarith [h]
  refine le_trans hmin_le ?_
  rw [hcombo]
  have hexc := excessD_top_le s δ t hs hδ hK
  have hctpos : 0 < ct t := by unfold ct; positivity
  have hslope_term : σ * (c - ct t)
      ≤ (3 * Kval s δ t / 8 + 1 / 100) * ct t := by
    have h1 : σ * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hσle hc
    have h2 : -σ ≤ 3 * Kval s δ t / 8 + 1 / 100 := by linarith [hσge]
    have h3 : -σ * ct t ≤ (3 * Kval s δ t / 8 + 1 / 100) * ct t :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt hctpos)
    nlinarith [h1, h3]
  have hslope_bound : (3 * Kval s δ t / 8 + 1 / 100) * ct t
      ≤ 3 / (1000 * V s) := by
    unfold ct
    have h1 : (3 * Kval s δ t / 8 + 1 / 100) * (9 / (4 * Uc t))
        = 27 * Yc s δ / 32 + 9 / (400 * Uc t) := by
      have hK' : Kval s δ t = Yc s δ * Uc t := rfl
      rw [hK']; field_simp; ring
    rw [h1]
    have e1 : 27 * Yc s δ / 32 ≤ 81 / (32000 * V s) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 32000 * V s)]
      have h := hYc
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000 * V s)] at h
      nlinarith [h, hV]
    have e2 : 9 / (400 * Uc t) ≤ 9 / (400000 * V s) := by
      have h2 : 9 / (400 * Uc t) = 9 / 400 * (1 / Uc t) := by ring
      rw [h2]
      calc 9 / 400 * (1 / Uc t) ≤ 9 / 400 * (Yc s δ / 3) :=
            mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 3 * Yc s δ / 400 := by ring
        _ ≤ 9 / (400000 * V s) := by
            rw [le_div_iff₀ (by positivity : (0:ℝ) < 400000 * V s)]
            have h := hYc
            rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000 * V s)] at h
            nlinarith [h, hV]
    have hsum : 81 / (32000 * V s) + 9 / (400000 * V s)
        ≤ 3 / (1000 * V s) := by
      have heq : 81 / (32000 * V s) + 9 / (400000 * V s)
          = (81 / 32000 + 9 / 400000) / V s := by field_simp
      rw [heq, show (3:ℝ) / (1000 * V s) = (3 / 1000) / V s by field_simp]
      apply div_le_div_of_nonneg_right _ (le_of_lt hV)
      norm_num
    linarith [e1, e2, hsum]
  have htarget_bound : target s t ≤ 5 / 8 - 3 / V s + 5 / (1000 * V s) := by
    unfold target
    have e : 9 / (2 * Uc t) ≤ 5 / (1000 * V s) := by
      have h2 : 9 / (2 * Uc t) = 9 / 2 * (1 / Uc t) := by ring
      rw [h2]
      calc 9 / 2 * (1 / Uc t) ≤ 9 / 2 * (Yc s δ / 3) :=
            mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 3 * Yc s δ / 2 := by ring
        _ ≤ 5 / (1000 * V s) := by
            rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000 * V s)]
            have h := hYc
            rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000 * V s)] at h
            nlinarith [h, hV]
    linarith [e]
  -- assemble: -3/V + 5/(1000V) + 3/4*(2/V + 1/(1000V)) + 3/(1000V)
  -- = 5/8 - (149/100)/V - (something positive)/V
  have hcoef : (5:ℝ) / 8 - 3 / V s + 5 / (1000 * V s)
        + 3 * (2 / V s + 1 / (1000 * V s)) / 4 + 3 / (1000 * V s)
      ≤ 5 / 8 - 149 / (100 * V s) := by
    have heq : (5:ℝ) / 8 - 3 / V s + 5 / (1000 * V s)
          + 3 * (2 / V s + 1 / (1000 * V s)) / 4 + 3 / (1000 * V s)
        = 5 / 8 + (-3 + 5 / 1000 + 3 * (2 + 1 / 1000) / 4 + 3 / 1000) / V s := by
      field_simp; ring
    rw [heq, show (5:ℝ) / 8 - 149 / (100 * V s)
        = 5 / 8 + (-149 / 100) / V s by field_simp; ring]
    have hdiv : (-3 + 5 / 1000 + 3 * (2 + 1 / 1000 : ℝ) / 4 + 3 / 1000) / V s
        ≤ (-149 / 100) / V s :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hV)
    linarith [hdiv]
  linarith [hexc, hslope_term, hslope_bound, htarget_bound, hcoef]

theorem peak_upper (s δ t : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hK : 3 ≤ Kval s δ t) :
    peakScaled 2 s δ (t + 2) ≤ 5 / 8 - 149 / (100 * V s) := by
  unfold peakScaled
  apply csSup_le
  · refine ⟨_, 0, ⟨le_rfl, by norm_num⟩, rfl⟩
  · rintro x ⟨c, hc, rfl⟩
    calc (Finset.range (min (s + 2) (s + (t + 2)) + 1)).inf' _ _
        ≤ min (gapA 2 s δ (t + 2) (s + 2) c)
            (min (gapD 2 s δ (t + 2) (s + 2) c)
              (gapE 2 s δ (t + 2) (s + 2) c)) :=
          Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
      _ ≤ min (gapA 2 s δ (t + 2) (s + 2) c)
            (gapD 2 s δ (t + 2) (s + 2) c) :=
          min_le_min_left _ (min_le_left _ _)
      _ ≤ 5 / 8 - 149 / (100 * V s) :=
          pair_upper s δ t hs hδ hK c hc.1

end

end EpeakRescaledWitness
