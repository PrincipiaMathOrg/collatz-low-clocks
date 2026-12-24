import Mathlib
import Collatz.Community.Ledger.PeakExcessGeneralA

namespace EpeakSharpWitness

open PeakExcessGeneralA

noncomputable section

/-- Sharp `E_peak` witness at `c0 = 1/V^2`, `t = 2s` (paper n-ef16d54488,
gap-line closed forms n-8e61f742db).  Gap lines are the landed
`PeakExcessGeneralA` gaps with `a = 2`, `d = 2s+2`. -/
def V (s : ℕ) : ℝ := Vv s
def Uc (s : ℕ) : ℝ := Uu (2 * s + 2)
def Yc (s δ : ℕ) : ℝ := (1 / 2 : ℝ) ^ (s + δ)
def Kval (s δ : ℕ) : ℝ := Yc s δ * Uc s
def c0 (s : ℕ) : ℝ := 1 / (V s) ^ 2
def target (s : ℕ) : ℝ := 5 / 8 - 3 / V s + 2 / (V s) ^ 2

theorem V_pos (s : ℕ) : 0 < V s := by unfold V Vv; positivity
theorem Uc_pos (s : ℕ) : 0 < Uc s := by unfold Uc Uu; positivity
theorem Yc_pos (s δ : ℕ) : 0 < Yc s δ := by unfold Yc; positivity
theorem K_pos (s δ : ℕ) : 0 < Kval s δ :=
  mul_pos (Yc_pos s δ) (Uc_pos s)

theorem V_ge (s : ℕ) (hs : 16 ≤ s) : 100 ≤ V s := by
  unfold V Vv
  calc (100 : ℝ) ≤ (3 / 2 : ℝ) ^ 16 := by norm_num
    _ ≤ (3 / 2 : ℝ) ^ s :=
        pow_le_pow_right₀ (by norm_num) hs

theorem Uc_eq (s : ℕ) : Uc s = 9 / 4 * (V s) ^ 2 := by
  unfold Uc Uu V Vv
  rw [pow_add]
  have h : (3 / 2 : ℝ) ^ (2 * s) = ((3 / 2 : ℝ) ^ s) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  rw [h]; ring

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

theorem K_ne_three (s δ : ℕ) : Kval s δ ≠ 3 := by
  intro hK
  have h1 : (3 : ℝ) * 2 ^ (3 * s + δ + 2) = 3 ^ (2 * s + 2) := by
    have hUc : Uc s = 3 ^ (2 * s + 2) / 2 ^ (2 * s + 2) := by
      unfold Uc Uu; rw [div_pow]
    have hYc : Yc s δ = 1 / 2 ^ (s + δ) := by
      unfold Yc; rw [div_pow, one_pow]
    unfold Kval at hK
    rw [hYc, hUc] at hK
    have hpos : (0 : ℝ) < 2 ^ (s + δ) * 2 ^ (2 * s + 2) := by positivity
    field_simp at hK
    have h2 : (2 : ℝ) ^ (s + δ) * 2 ^ (2 * s + 2) = 2 ^ (3 * s + δ + 2) := by
      rw [← pow_add]; congr 1; ring
    linarith [hK, h2]
  have hnat : 3 * 2 ^ (3 * s + δ + 2) = 3 ^ (2 * s + 2) := by
    exact_mod_cast h1
  have hmod := congrArg (· % 2) hnat
  simp [Nat.mul_mod, Nat.pow_mod] at hmod

theorem qq_two : qq 2 = 1 / 4 := by unfold qq; norm_num

theorem WW_eq (s δ : ℕ) : WW 2 s δ (2 * s + 2) = Kval s δ / 4 := by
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

theorem YiUc_eq (s δ i : ℕ) (hi : i ≤ s + 2) :
    Yi δ i * Uc s = Kval s δ * 2 ^ (s + 2 - i) / 4 := by
  rw [Yi_eq s δ i hi]; unfold Kval; ring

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

theorem inv_pi (i : ℕ) : 1 / (3 / 2 : ℝ) ^ i = (2 / 3 : ℝ) ^ i := by
  rw [div_pow, div_pow]; field_simp

theorem YiUc_div_pi (s δ i : ℕ) (hi : i ≤ s + 2) :
    Yi δ i * Uc s / (3 / 2 : ℝ) ^ i = Kval s δ * 2 ^ s / 3 ^ i := by
  have hprod : 2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i = 4 * 2 ^ s / 3 ^ i := by
    rw [div_pow]
    field_simp
    rw [← pow_add, show s + 2 - i + i = s + 2 by omega, pow_add]
    ring
  calc Yi δ i * Uc s / (3 / 2 : ℝ) ^ i
      = Kval s δ / 4 * (2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i) := by
        rw [YiUc_eq s δ i hi, div_eq_mul_inv,
          show ((3 / 2 : ℝ) ^ i)⁻¹ = (2 / 3 : ℝ) ^ i by
            rw [← inv_pow]; norm_num]
        ring
    _ = Kval s δ * 2 ^ s / 3 ^ i := by rw [hprod]; field_simp

theorem excessA (s δ i : ℕ) (hi : i ≤ s + 2) :
    gapA 2 s δ (2 * s + 2) i (c0 s) - target s =
      Kval s δ * (2 ^ (s + 2 - i) / 2 - 1 / 2)
        + 9 / 2 * ((2 / 3 : ℝ) ^ (s + 2 - i) - 1)
        + (Kval s δ * (2 ^ (s + 2 - i) / 4 - 1 / 4)
          + 9 / 4 * ((2 / 3 : ℝ) ^ (s + 2 - i) - 1)) / (V s) ^ 2 := by
  unfold gapA
  rw [gap_acde 2 s δ (2 * s + 2) i hi (by omega)]
  have hYi : Yi δ i * Uu (2 * s + 2) = Kval s δ * 2 ^ (s + 2 - i) / 4 :=
    YiUc_eq s δ i hi
  rw [qq_two, WW_eq, hYi, pp_eq s i hi]
  have hXiYi : Xi 2 s i * (Yi δ i * Uu (2 * s + 2)) = Kval s δ / 4 := by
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
    linear_combination Kval s δ * hpow
  rw [show 2 * (1 - Xi 2 s i) * Yi δ i * Uu (2 * s + 2)
        = 2 * (Kval s δ * 2 ^ (s + 2 - i) / 4) - 2 * (Kval s δ / 4) by
      linear_combination 2 * hYi - 2 * hXiYi]
  have hUu : Uu (2 * s + 2) = 9 / 4 * (V s) ^ 2 := Uc_eq s
  rw [hUu, show Vv s = V s from rfl]
  unfold c0 target
  have hV : V s ≠ 0 := ne_of_gt (V_pos s)
  field_simp
  ring

theorem excessD (s δ i : ℕ) (hi : i ≤ s + 2) :
    gapD 2 s δ (2 * s + 2) i (c0 s) - target s =
      2 / V s - 9 * Yc s δ / 8 - 9 / (4 * (V s) ^ 2)
        - (1 - Yi δ i) / (V s) ^ 3
        + Yc s δ * (3 / 2 : ℝ) ^ i / (4 * (V s) ^ 3)
        + ((3 / 2 : ℝ) ^ i * Yc s δ / 2 + 2 * Yi δ i - Yc s δ) / V s := by
  unfold gapD
  rw [gap_deac 2 s δ (2 * s + 2) i hi (by omega)]
  rw [qq_two, WW_eq, ww_eq]
  have hUu : Uu (2 * s + 2) = 9 / 4 * (V s) ^ 2 := Uc_eq s
  rw [hUu, show Vv s = V s from rfl]
  unfold c0 target pp Kval
  rw [Uc_eq, show Vv s = V s from rfl]
  have hV : V s ≠ 0 := ne_of_gt (V_pos s)
  field_simp
  ring

theorem excessE (s δ i : ℕ) (hi : i ≤ s + 2) :
    gapE 2 s δ (2 * s + 2) i (c0 s) - target s =
      2 / V s + Kval s δ / 2 - 9 / (4 * (V s) ^ 2) - Kval s δ / (4 * (V s) ^ 2)
        - (9 / 2 + Kval s δ) * (2 / 3 : ℝ) ^ i
        + Kval s δ * (2 ^ (s + 2 - i) / 2 * (2 / 3 : ℝ) ^ i)
        + Kval s δ * 2 ^ s / (3 ^ i * (V s) ^ 2)
        + 1 / (V s) ^ 3 := by
  unfold gapE
  rw [gap_eacd 2 s δ (2 * s + 2) i hi (by omega)]
  rw [qq_two, WW_eq]
  have hYi : Yi δ i * Uu (2 * s + 2) / (3 / 2 : ℝ) ^ i
      = Kval s δ * 2 ^ s / 3 ^ i := YiUc_div_pi s δ i hi
  rw [hYi]
  have hU : Uu (2 * s + 2) / (3 / 2 : ℝ) ^ i = Uc s * (2 / 3 : ℝ) ^ i := by
    unfold Uc; rw [div_eq_mul_inv,
      show ((3 / 2 : ℝ) ^ i)⁻¹ = (2 / 3 : ℝ) ^ i by rw [← inv_pow]; norm_num]
  rw [show 2 * Uu (2 * s + 2) / (3 / 2 : ℝ) ^ i
        = 2 * Uc s * (2 / 3 : ℝ) ^ i by
      calc 2 * Uu (2 * s + 2) / (3 / 2 : ℝ) ^ i
          = 2 * (Uu (2 * s + 2) / (3 / 2 : ℝ) ^ i) := by ring
        _ = 2 * Uc s * (2 / 3 : ℝ) ^ i := by rw [hU]; ring]
  rw [show 2 * Yi δ i * Uu (2 * s + 2) / (3 / 2 : ℝ) ^ i
        = 2 * (Kval s δ * 2 ^ s / 3 ^ i) by
      calc 2 * Yi δ i * Uu (2 * s + 2) / (3 / 2 : ℝ) ^ i
          = 2 * (Yi δ i * Uu (2 * s + 2) / (3 / 2 : ℝ) ^ i) := by ring
        _ = 2 * (Kval s δ * 2 ^ s / 3 ^ i) := by rw [hYi]]
  rw [show 4 * (Kval s δ / 4) / (3 / 2 : ℝ) ^ i
        = Kval s δ * (2 / 3 : ℝ) ^ i by
      rw [div_eq_mul_inv,
        show ((3 / 2 : ℝ) ^ i)⁻¹ = (2 / 3 : ℝ) ^ i by
          rw [← inv_pow]; norm_num]
      ring]
  rw [show Vv s = V s from rfl]
  unfold c0 target
  rw [Uc_eq, show Uu (2 * s + 2) = 9 / 4 * (V s) ^ 2 from Uc_eq s]
  have hprod : 2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i = 4 * 2 ^ s / 3 ^ i := by
    rw [div_pow]
    field_simp
    rw [← pow_add, show s + 2 - i + i = s + 2 by omega, pow_add]
    ring
  rw [show Kval s δ * (2 ^ (s + 2 - i) / 2 * (2 / 3 : ℝ) ^ i)
        = Kval s δ * 2 ^ (s + 1) / 3 ^ i by
      rw [show Kval s δ * (2 ^ (s + 2 - i) / 2 * (2 / 3 : ℝ) ^ i)
            = Kval s δ / 2 * (2 ^ (s + 2 - i) * (2 / 3 : ℝ) ^ i) by ring,
        hprod]
      field_simp
      rw [pow_succ]
      ring]
  have hV : V s ≠ 0 := ne_of_gt (V_pos s)
  field_simp
  ring

theorem acde_top (s δ : ℕ) :
    gapA 2 s δ (2 * s + 2) (s + 2) (c0 s) = target s := by
  have h := excessA s δ (s + 2) le_rfl
  simp at h
  linarith

theorem acde_next (s δ : ℕ) :
    gapA 2 s δ (2 * s + 2) (s + 1) (c0 s)
      = target s + (Kval s δ - 3) * (1 / 2 + 1 / (4 * (V s) ^ 2)) := by
  have h := excessA s δ (s + 1) (by omega)
  rw [show s + 2 - (s + 1) = 1 by omega] at h
  norm_num at h ⊢
  have heq : (Kval s δ * (1 / 4) + -(3 / 4)) / V s ^ 2
      = (Kval s δ - 3) * ((V s ^ 2)⁻¹ * (1 / 4)) := by
    field_simp; ring
  linarith [h, heq]

theorem acde_gt (s δ i : ℕ) (hi : i ≤ s + 2) (hne : i ≠ s + 2)
    (hK : 3 ≤ Kval s δ) :
    target s < gapA 2 s δ (2 * s + 2) i (c0 s) := by
  rw [← sub_pos, excessA s δ i hi]
  set j := s + 2 - i with hj
  have hj1 : 1 ≤ j := by omega
  have hV := V_pos s
  have hq : 0 < (2 / 3 : ℝ) ^ j := by positivity
  by_cases hjj : j = 1
  · rw [hjj]
    have hK3 : 3 < Kval s δ := lt_of_le_of_ne hK (Ne.symm (K_ne_three s δ))
    have heq : Kval s δ * ((2:ℝ) ^ 1 / 2 - 1 / 2)
        + 9 / 2 * ((2 / 3 : ℝ) ^ 1 - 1)
        + (Kval s δ * ((2:ℝ) ^ 1 / 4 - 1 / 4)
          + 9 / 4 * ((2 / 3 : ℝ) ^ 1 - 1)) / (V s) ^ 2
        = (Kval s δ - 3) * (1 / 2 + 1 / (4 * (V s) ^ 2)) := by
      field_simp; ring
    rw [heq]
    have hpos : (0:ℝ) < 1 / 2 + 1 / (4 * (V s) ^ 2) := by
      have := V_pos s; positivity
    positivity
  · have hj2 : 2 ≤ j := by omega
    have hpow : (4 : ℝ) ≤ 2 ^ j := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj2
    have hmain : 9 / 2 * (2 / 3 : ℝ) ^ j
        ≤ Kval s δ * (2 ^ j / 2 - 1 / 2) + 9 / 2 * ((2 / 3 : ℝ) ^ j - 1) := by
      have h1 : 3 * (2 ^ j / 2 - 1 / 2) ≤ Kval s δ * (2 ^ j / 2 - 1 / 2) :=
        mul_le_mul_of_nonneg_right hK (by linarith)
      linarith
    have hbrack : 0 ≤ Kval s δ * (2 ^ j / 4 - 1 / 4)
        + 9 / 4 * ((2 / 3 : ℝ) ^ j - 1) := by
      have h1 : (9 : ℝ) / 4 ≤ Kval s δ * (2 ^ j / 4 - 1 / 4) := by
        calc (9 : ℝ) / 4 = 3 * (3 / 4) := by norm_num
          _ ≤ Kval s δ * (2 ^ j / 4 - 1 / 4) :=
              mul_le_mul hK (by linarith) (by norm_num) (by linarith)
      have hq1 : (2 / 3 : ℝ) ^ j ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hdiv : 0 ≤ (Kval s δ * (2 ^ j / 4 - 1 / 4)
        + 9 / 4 * ((2 / 3 : ℝ) ^ j - 1)) / (V s) ^ 2 :=
      div_nonneg hbrack (by positivity)
    linarith [hmain, hdiv, hq]

theorem deac_gt (s δ i : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ) (hi : i ≤ s + 2) :
    19 / (10 * V s) < gapD 2 s δ (2 * s + 2) i (c0 s) - target s := by
  rw [excessD s δ i hi]
  have hV100 := V_ge s hs
  have hV := V_pos s
  have hYcV := YcV_le s δ hs hδ
  have hYc : Yc s δ ≤ 3 / (1000 * V s) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000 * V s)]
    linarith [hYcV]
  have hYi0 : 0 ≤ Yi δ i := by unfold Yi; positivity
  have hYi1 : Yi δ i ≤ 1 := by
    unfold Yi
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hPi : 0 ≤ (3 / 2 : ℝ) ^ i * Yc s δ :=
    mul_nonneg (by positivity) (le_of_lt (Yc_pos s δ))
  have e1 : 9 * Yc s δ / 8 ≤ 27 / (8000 * V s) := by
    have := hYc; field_simp at this ⊢; linarith [this, hV]
  have e2 : 9 / (4 * (V s) ^ 2) ≤ 9 / (400 * V s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hV100, hV]
  have e3 : (1 - Yi δ i) / (V s) ^ 3 ≤ 1 / (10000 * V s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hV100, hV, hYi0, sq_nonneg (V s - 100)]
  have e4 : Yc s δ / V s ≤ 3 / (100000 * V s) := by
    calc Yc s δ / V s ≤ (3 / (1000 * V s)) / V s :=
          div_le_div_of_nonneg_right hYc (le_of_lt hV)
      _ = 3 / (1000 * (V s) ^ 2) := by field_simp
      _ ≤ 3 / (100000 * V s) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hV100, hV]
  have hnonneg : 0 ≤ Yc s δ * (3 / 2 : ℝ) ^ i / (4 * (V s) ^ 3) :=
    div_nonneg (mul_nonneg (le_of_lt (Yc_pos s δ)) (by positivity))
      (by have := V_pos s; positivity)
  have hterm : -(Yc s δ / V s)
      ≤ ((3 / 2 : ℝ) ^ i * Yc s δ / 2 + 2 * Yi δ i - Yc s δ) / V s := by
    rw [show -(Yc s δ / V s) = (- Yc s δ) / V s by ring,
      div_le_div_iff_of_pos_right hV]
    linarith [hPi, hYi0]
  have hsum : 27 / (8000 * V s) + 9 / (400 * V s) + 1 / (10000 * V s)
      + 3 / (100000 * V s) < 1 / (10 * V s) := by
    have heq : 27 / (8000 * V s) + 9 / (400 * V s) + 1 / (10000 * V s)
        + 3 / (100000 * V s)
        = (27 / 8000 + 9 / 400 + 1 / 10000 + 3 / 100000) / V s := by
      field_simp
    rw [heq, show (1:ℝ) / (10 * V s) = (1 / 10) / V s by field_simp]
    apply div_lt_div_of_pos_right _ hV
    norm_num
  have h2V : 2 / V s = 19 / (10 * V s) + 1 / (10 * V s) := by
    field_simp; ring
  linarith [e1, e2, e3, e4, hnonneg, hterm, hsum, hV, h2V]

theorem eacd_gt (s δ i : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ) (hi : i ≤ s + 2)
    (hK : 3 ≤ Kval s δ) :
    149 / 100 < gapE 2 s δ (2 * s + 2) i (c0 s) - target s := by
  rw [excessE s δ i hi]
  set j := s + 2 - i with hj
  set q : ℝ := (2 / 3 : ℝ) ^ i with hqdef
  have hV100 := V_ge s hs
  have hV := V_pos s
  have hq0 : 0 < q := by positivity
  have hYcV := YcV_le s δ hs hδ
  have hKV : Kval s δ / V s ≤ 27 / 4000 := by
    have h : Kval s δ = 9 / 4 * (Yc s δ * V s) * V s := by
      unfold Kval; rw [Uc_eq]; ring
    rw [h]
    field_simp
    linarith [hYcV, hV]
  have small1 : 9 / (4 * (V s) ^ 2) ≤ 9 / 40000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hV100]
  have small2 : Kval s δ / (4 * (V s) ^ 2) ≤ 27 / 1600000 := by
    have h1 : Kval s δ / (4 * (V s) ^ 2) = (Kval s δ / V s) / (4 * V s) := by
      field_simp
    rw [h1]
    calc (Kval s δ / V s) / (4 * V s) ≤ (27 / 4000) / 400 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hKle : Kval s δ ≤ 27 * V s / 4000 := by
            rw [div_le_iff₀ hV] at hKV; linarith [hKV]
          nlinarith [hKle, hV100, hV, K_pos s δ]
      _ = 27 / 1600000 := by norm_num
  have hpos1 : 0 < 2 / V s := by positivity
  have hpos2 : 0 < Kval s δ * 2 ^ s / (3 ^ i * (V s) ^ 2) := by
    have := K_pos s δ; positivity
  have hpos3 : 0 < 1 / (V s) ^ 3 := by positivity
  -- bound on the q-bracket term, by cases on j
  have hbrack : -(19 / 2000 : ℝ)
      < -(9 / 2 + Kval s δ) * q + Kval s δ * (2 ^ j / 2 * q) := by
    by_cases hj3 : 3 ≤ j
    · have hpow : (8 : ℝ) ≤ 2 ^ j := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj3
      have h1 : (9 / 2 + Kval s δ) * q ≤ Kval s δ * (2 ^ j / 2 * q) := by
        have h2 : 9 / 2 + Kval s δ ≤ Kval s δ * (2 ^ j / 2) := by
          nlinarith [hK, hpow]
        calc (9 / 2 + Kval s δ) * q ≤ (Kval s δ * (2 ^ j / 2)) * q :=
              mul_le_mul_of_nonneg_right h2 (le_of_lt hq0)
          _ = Kval s δ * (2 ^ j / 2 * q) := by ring
      linarith
    · interval_cases j
      · -- j = 0, i = s+2
        have hi' : i = s + 2 := by omega
        have hqle : q ≤ 1 / 1000 := by
          rw [hqdef, hi']
          calc (2 / 3 : ℝ) ^ (s + 2) ≤ (2 / 3 : ℝ) ^ 18 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ ≤ 1 / 1000 := by norm_num
        have hKq : Kval s δ * q = Yc s δ * V s := by
          rw [hqdef, hi']
          unfold Kval
          have h : Uc s * (2 / 3 : ℝ) ^ (s + 2) = V s := by
            unfold Uc Uu V Vv
            rw [show 2 * s + 2 = s + (s + 2) by ring, pow_add, mul_assoc, ← mul_pow]
            norm_num
          calc Yc s δ * Uc s * (2 / 3 : ℝ) ^ (s + 2)
              = Yc s δ * (Uc s * (2 / 3 : ℝ) ^ (s + 2)) := by ring
            _ = Yc s δ * V s := by rw [h]
        norm_num
        nlinarith [hqle, hKq, hYcV, hq0, K_pos s δ]
      · -- j = 1
        have hi' : s + 1 ≤ i := by omega
        have hqle : q ≤ 1 / 900 := by
          rw [hqdef]
          calc (2 / 3 : ℝ) ^ i ≤ (2 / 3 : ℝ) ^ 17 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ ≤ 1 / 900 := by norm_num
        norm_num
        nlinarith [hqle, hq0]
      · -- j = 2
        have hi' : s ≤ i := by omega
        have hqle : q ≤ 1 / 500 := by
          rw [hqdef]
          calc (2 / 3 : ℝ) ^ i ≤ (2 / 3 : ℝ) ^ 16 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ ≤ 1 / 500 := by norm_num
        norm_num
        nlinarith [hqle, hq0, hK]
  linarith [hbrack, small1, small2, hpos1, hpos2, hpos3, hK]

/-- Main statement: `K ≥ 3` gives the sharp minimum at `c0`, attained
uniquely by `ACDE_{s+2}`; `K < 3` already fails at `ACDE_{s+1}`. -/
theorem sharp_witness (s δ : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ)
    (hK : 3 ≤ Kval s δ) :
    (∀ i ≤ s + 2, target s ≤ gapA 2 s δ (2 * s + 2) i (c0 s)
      ∧ target s < gapD 2 s δ (2 * s + 2) i (c0 s)
      ∧ target s < gapE 2 s δ (2 * s + 2) i (c0 s))
    ∧ (∀ i ≤ s + 2, gapA 2 s δ (2 * s + 2) i (c0 s) = target s ↔ i = s + 2)
    ∧ (Finset.range (s + 3)).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun i => min (gapA 2 s δ (2 * s + 2) i (c0 s))
          (min (gapD 2 s δ (2 * s + 2) i (c0 s))
            (gapE 2 s δ (2 * s + 2) i (c0 s)))) = target s := by
  have hV := V_pos s
  refine ⟨fun i hi => ⟨?_, ?_, ?_⟩, fun i hi => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · by_cases hne : i = s + 2
    · rw [hne, acde_top]
    · exact le_of_lt (acde_gt s δ i hi hne hK)
  · have := deac_gt s δ i hs hδ hi
    have : (0:ℝ) < 19 / (10 * V s) := by positivity
    linarith
  · have := eacd_gt s δ i hs hδ hi hK
    linarith
  · by_contra hne
    have := acde_gt s δ i hi hne hK
    linarith
  · rw [h, acde_top]
  · apply le_antisymm
    · calc (Finset.range (s + 3)).inf' _ _
          ≤ min (gapA 2 s δ (2 * s + 2) (s + 2) (c0 s))
              (min (gapD 2 s δ (2 * s + 2) (s + 2) (c0 s))
                (gapE 2 s δ (2 * s + 2) (s + 2) (c0 s))) :=
            Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
        _ = target s := by
            rw [acde_top]
            have hd := deac_gt s δ (s + 2) hs hδ le_rfl
            have he := eacd_gt s δ (s + 2) hs hδ le_rfl hK
            have hpos : (0:ℝ) < 19 / (10 * V s) := by have := V_pos s; positivity
            have hmin : target s < min (gapD 2 s δ (2 * s + 2) (s + 2) (c0 s))
                (gapE 2 s δ (2 * s + 2) (s + 2) (c0 s)) :=
              lt_min (by linarith) (by linarith)
            simp [min_eq_left (le_of_lt hmin)]
    · apply Finset.le_inf'
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : i ≤ s + 2 := by omega
      by_cases hne : i = s + 2
      · rw [hne, acde_top]
        have hd := deac_gt s δ (s + 2) hs hδ le_rfl
        have he := eacd_gt s δ (s + 2) hs hδ le_rfl hK
        have hpos : (0:ℝ) < 19 / (10 * V s) := by have := V_pos s; positivity
        have hmin : target s < min (gapD 2 s δ (2 * s + 2) (s + 2) (c0 s))
                (gapE 2 s δ (2 * s + 2) (s + 2) (c0 s)) :=
              lt_min (by linarith) (by linarith)
        simp [min_eq_left (le_of_lt hmin)]
      · have ha := acde_gt s δ i hi' hne hK
        have hd := deac_gt s δ i hs hδ hi'
        have he := eacd_gt s δ i hs hδ hi' hK
        have hpos : (0:ℝ) < 19 / (10 * V s) := by have := V_pos s; positivity
        exact le_min (le_of_lt ha) (le_min (by linarith) (by linarith))

theorem below_threshold (s δ : ℕ) (hK : Kval s δ < 3) :
    gapA 2 s δ (2 * s + 2) (s + 1) (c0 s)
      = target s - (3 - Kval s δ) * (1 / 2 + 1 / (4 * (V s) ^ 2))
    ∧ gapA 2 s δ (2 * s + 2) (s + 1) (c0 s) < target s := by
  rw [acde_next]
  constructor
  · ring
  · have hpos : (0:ℝ) < 1 / 2 + 1 / (4 * (V s) ^ 2) := by
      have := V_pos s; positivity
    nlinarith [hK, hpos]

end

end EpeakSharpWitness
