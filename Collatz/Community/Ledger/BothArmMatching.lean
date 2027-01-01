import Mathlib
import Collatz.Community.Ledger.BothArmCore
import Collatz.Community.Ledger.BothArmSlopeApplication
import Collatz.Community.Ledger.BothArmCommonBounds

namespace CollatzConjecture.BothArmSlopeApplication

open SparseBallot (shortcutWord shortcutWord_length shortcutWord_count)

set_option maxHeartbeats 400000 in
/-- Straight comparable helper: exact slope matching and `evens_u ≤ 3`. -/
theorem straight_matching {M H j p op ou ol mu ml B Bp Zj c W u au al ap : ℕ}
    (hM : 10 ≤ M) (hH : H ≤ 3) (hW : W = 2 ^ (4 * M + 100))
    (hu : 1 ≤ u) (hc : 1 ≤ c)
    (hB : 27 * B + 2 = 16 * W * u)
    (hZj : (Zj : ℚ) + 1 = (3 / 2) ^ j * 6 * W * u)
    (hBp : 2 ^ p * Bp = 3 ^ op * B + ap)
    (hap : 2 ^ op * ap < 2 ^ p * 3 ^ op)
    (hupper : 2 ^ mu * Zj = 3 ^ ou * (9 * c - 1) + au)
    (hau : 2 ^ ou * au < 2 ^ mu * 3 ^ ou)
    (hlower : 2 ^ ml * Bp = 3 ^ ol * c + al)
    (hal : 2 ^ ol * al < 2 ^ ml * 3 ^ ol)
    (hou_cap : ou ≤ j + M + 6) (hol_cap : ol ≤ op + M + 4)
    (hol_decl : ol ≤ op + H + 2)
    (hou_low : j + 1 ≤ ou) (hop : op ≤ 40) (hevens : p - op ≤ 41)
    (hop_p : op ≤ p) (hou_mu : ou ≤ mu) (hol_ml : ol ≤ ml)
    (hcomp : B ≤ 1769481 * c) (hcB : c < B) :
    ou + op = j + ol + 2 ∧ mu + p = ml + j + 3 ∧ mu - ou ≤ 3 := by
  obtain ⟨hepsu, hepsl, hdelta, hFB, h9c, hepsu0, hepsl0, hdelta0, hFBhalf,
    hFBdev, hBpos, hBppos, hZjpos⟩ :=
    common_bounds hM hW hu hc hB hZj hBp hap hupper hau hlower hal
      (by omega) hc hou_cap hol_cap hop hevens hop_p hcomp hcB
  set epsu : ℚ := (au : ℚ) / (3 ^ ou * (9 * c - 1)) with hepsu_def
  set epsl : ℚ := (al : ℚ) / (3 ^ ol * c) with hepsl_def
  set delta : ℚ := (ap : ℚ) / (3 ^ op * B) with hdelta_def
  set FB : ℚ := ((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j) with hFB_def
  have hc1 : ((9 * c - 1 : ℕ) : ℚ) = 9 * c - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    ring
  have hepsu2 : epsu ≤ etaS M := by
    rw [hepsu_def, ← hc1]
    exact hepsu
  have hepsu02 : 0 ≤ epsu := by
    rw [hepsu_def, ← hc1]
    exact hepsu0
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  have hBQ : (0 : ℚ) < B := by exact_mod_cast hBpos
  have hBpQ : (0 : ℚ) < Bp := by exact_mod_cast hBppos
  have hZjQ : (0 : ℚ) < Zj := by exact_mod_cast hZjpos
  have h9c1 : (0 : ℚ) < 9 * c - 1 := by
    have h1c : (1 : ℚ) ≤ c := by exact_mod_cast hc
    linarith only [h1c]
  -- Slope equations.
  have su_eq : (2 : ℚ) ^ mu / 3 ^ ou = ((9 * c - 1) / Zj) * (1 + epsu) := by
    have hupperQ : (2 : ℚ) ^ mu * Zj = 3 ^ ou * (9 * c - 1) + au := by
      rw [← hc1]
      exact_mod_cast hupper
    rw [hepsu_def]
    exact slope_eq hZjQ h9c1 hupperQ
  have sl_eq : (2 : ℚ) ^ ml / 3 ^ ol = (c / Bp) * (1 + epsl) := by
    have hlowerQ : (2 : ℚ) ^ ml * Bp = 3 ^ ol * c + al := by
      exact_mod_cast hlower
    rw [hepsl_def]
    exact slope_eq hBpQ hcQ hlowerQ
  have Bp_eq : (Bp : ℚ) = (3 ^ op / 2 ^ p) * B * (1 + delta) := by
    have hBpQ' : (2 : ℚ) ^ p * Bp = 3 ^ op * B + ap := by exact_mod_cast hBp
    rw [hdelta_def]
    exact bp_eq hBQ hBpQ'
  have BZj_eq : (B : ℚ) / Zj = (8 / 81) * (2 / 3) ^ j * FB := by
    rw [hFB_def]
    field_simp
  -- Ratio identity.
  set A : ℤ := (mu - ml) - (j - p + 3) with hA_def
  set E' : ℤ := (ou - j - 2) - (ol - op) with hE_def
  have hid : (2 : ℚ) ^ A / (3 : ℚ) ^ E'
      = (1 - 1 / (9 * c)) * FB * (1 + delta) * ((1 + epsu) / (1 + epsl)) := by
    have hsu_sl : ((2 : ℚ) ^ mu / 3 ^ ou) / ((2 : ℚ) ^ ml / 3 ^ ol)
        = (2 : ℚ) ^ ((j : ℤ) - p + 3) * (3 : ℚ) ^ ((op : ℤ) - j - 2)
          * ((1 - 1 / (9 * c)) * FB * (1 + delta)
            * ((1 + epsu) / (1 + epsl))) := by
      rw [su_eq, sl_eq, Bp_eq]
      have hBZj : (B : ℚ) / Zj = (8 / 81) * (2 / 3) ^ j * FB := BZj_eq
      have hpre2 : (2 : ℚ) ^ ((j : ℤ) - p + 3) = 8 * 2 ^ j / 2 ^ p := by
        rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
          zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
        push_cast
        field_simp
        rw [zpow_natCast, zpow_natCast]
        ring
      have hpre3 : (3 : ℚ) ^ ((op : ℤ) - j - 2) = 3 ^ op / (9 * 3 ^ j) := by
        rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0),
          zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0)]
        push_cast
        field_simp
        rw [zpow_natCast, zpow_natCast]
        ring
      rw [hpre2, hpre3]
      field_simp
      have h23 : (2 / 3 : ℚ) ^ j = 2 ^ j / 3 ^ j := div_pow 2 3 j
      have hprod : 81 * (B : ℚ) * 3 ^ j = 8 * Zj * 2 ^ j * FB := by
        have h1 := hBZj
        rw [h23] at h1
        field_simp at h1
        linear_combination h1
      nlinarith only [hprod,
        mul_pos (show (0 : ℚ) < 1 + epsu by linarith only [hepsu02])
          (show (0 : ℚ) < 1 + epsl by linarith only [hepsl0])]
    have hA_id : (2 : ℚ) ^ A / (3 : ℚ) ^ E'
        = (((2 : ℚ) ^ mu / 3 ^ ou) / ((2 : ℚ) ^ ml / 3 ^ ol))
          / ((2 : ℚ) ^ ((j : ℤ) - p + 3) * (3 : ℚ) ^ ((op : ℤ) - j - 2)) := by
      rw [hA_def, hE_def]
      simp only [zpow_sub₀ (show (2 : ℚ) ≠ 0 by norm_num),
        zpow_sub₀ (show (3 : ℚ) ≠ 0 by norm_num), zpow_natCast]
      field_simp
    rw [hA_id, hsu_sl]
    field_simp
  -- Factor closeness.
  have hf1 : |(1 - 1 / (9 * (c : ℚ))) - 1| ≤ etaS M := by
    have heq : (1 - 1 / (9 * (c : ℚ))) - 1 = -(1 / (9 * c)) := by ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    exact h9c
  have hf3 : |(1 + delta) - 1| ≤ etaS M := by
    have heq : (1 + delta) - 1 = delta := by ring
    rw [heq, abs_of_nonneg hdelta0]
    exact hdelta
  have hf4 : |((1 + epsu) / (1 + epsl)) - 1| ≤ etaS M := by
    have heq : (1 + epsu) / (1 + epsl) - 1 = (epsu - epsl) / (1 + epsl) := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos (by linarith only [hepsl0] : (0 : ℚ) < 1 + epsl)]
    rw [div_le_iff₀ (by linarith only [hepsl0] : (0 : ℚ) < 1 + epsl)]
    have hdiff : |epsu - epsl| ≤ etaS M := by
      rw [abs_le]
      constructor <;> linarith only [hepsu2, hepsl, hepsu02, hepsl0, etaS_pos M]
    nlinarith only [hdiff, hepsl0, etaS_pos M]
  have hclose : |(2 : ℚ) ^ A / (3 : ℚ) ^ E' - 1| ≤ 5 * etaS M := by
    rw [hid]
    exact prod_four_close (etaS_le M hM) (le_of_lt (etaS_pos M))
      hf1 hFB hf3 hf4
  have hE'bound : |E'| ≤ (M : ℤ) + 44 := by
    rw [hE_def, abs_le]
    constructor <;> omega
  obtain ⟨hE'0, hA0⟩ := matching_of_close hM hE'bound hclose
  have hmatch1 : ou + op = j + ol + 2 := by
    have h1 : E' = 0 := hE'0
    rw [hE_def] at h1
    omega
  have hmatch2 : mu + p = ml + j + 3 := by
    have h1 : A = 0 := hA0
    rw [hA_def] at h1
    omega
  refine ⟨hmatch1, hmatch2, ?_⟩
  -- Evens bound via rho.
  by_contra hev
  push Not at hev
  have hdiff : (3 : ℤ) ≤ (ml - ol) - (p - op) := by
    have hA1 : A = 0 := hA0
    have hE1 : E' = 0 := hE'0
    rw [hA_def] at hA1
    rw [hE_def] at hE1
    omega
  have hrho : (c : ℚ) / B
      = (2 / 3 : ℚ) ^ ((ol : ℤ) - op) * 2 ^ ((ml - ol) - (p - op) : ℤ)
        * ((1 + delta) / (1 + epsl)) := by
    have h1 : (c : ℚ) / B
        = ((2 : ℚ) ^ ml / 3 ^ ol) * (3 ^ op / 2 ^ p)
          * ((1 + delta) / (1 + epsl)) := by
      rw [sl_eq, Bp_eq]
      field_simp
    rw [h1]
    simp only [zpow_sub₀ (show (2 / 3 : ℚ) ≠ 0 by norm_num),
      zpow_sub₀ (show (2 : ℚ) ≠ 0 by norm_num), zpow_natCast, div_pow]
    field_simp
  have hK : (20 / 21 : ℚ) ≤ (1 + delta) / (1 + epsl) := by
    rw [le_div_iff₀ (by linarith only [hepsl0] : (0 : ℚ) < 1 + epsl)]
    nlinarith only [hdelta0, hepsl, etaS_le M hM]
  have h23E : (32 / 243 : ℚ) ≤ (2 / 3) ^ ((ol : ℤ) - op) := by
    have h1 : (2 / 3 : ℚ) ^ ((ol : ℤ) - op) = 1 / (3 / 2) ^ ((ol : ℤ) - op) := by
      have h23 : (2 / 3 : ℚ) = (3 / 2)⁻¹ := by norm_num
      rw [h23, inv_zpow, ← one_div]
    rw [h1]
    have h2 : (3 / 2 : ℚ) ^ ((ol : ℤ) - op) ≤ (3 / 2) ^ (5 : ℕ) := by
      have h3 : (3 / 2 : ℚ) ^ ((ol : ℤ) - op)
          ≤ (3 / 2) ^ (((5 : ℕ)) : ℤ) := by
        apply zpow_le_zpow_right₀ (by norm_num)
        omega
      rwa [zpow_natCast] at h3
    have h3 : (0 : ℚ) < (3 / 2) ^ ((ol : ℤ) - op) := by positivity
    rw [le_div_iff₀ h3]
    nlinarith only [h2]
  have h2diff : (8 : ℚ) ≤ (2 : ℚ) ^ ((ml - ol) - (p - op) : ℤ) := by
    have h1 : (2 : ℚ) ^ ((3 : ℕ) : ℤ)
        ≤ (2 : ℚ) ^ ((ml - ol) - (p - op) : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rwa [zpow_natCast] at h1
  have hrho_ge : (5120 / 5103 : ℚ) ≤ c / B := by
    rw [hrho]
    have hprod : (32 / 243 : ℚ) * 8 * (20 / 21)
        ≤ (2 / 3) ^ ((ol : ℤ) - op) * 2 ^ ((ml - ol) - (p - op) : ℤ)
          * ((1 + delta) / (1 + epsl)) := by
      apply mul_le_mul _ hK (by norm_num) (by positivity)
      exact mul_le_mul h23E h2diff (by norm_num) (by positivity)
    nlinarith only [hprod]
  have hrho_lt : (c : ℚ) / B < 1 := by
    rw [div_lt_one hBQ]
    exact_mod_cast hcB
  nlinarith only [hrho_ge, hrho_lt]

set_option maxHeartbeats 400000 in
/-- Crossed comparable helper: exact slope matching and `evens_u ≤ 1`. -/
theorem crossed_matching {M H j p op ou ol mu ml B Bp Zj c W u au al ap : ℕ}
    (hM : 10 ≤ M) (hH : H ≤ 3) (hW : W = 2 ^ (4 * M + 100))
    (hu : 1 ≤ u) (hc : 1 ≤ c)
    (hB : 27 * B + 2 = 16 * W * u)
    (hZj : (Zj : ℚ) + 1 = (3 / 2) ^ j * 6 * W * u)
    (hBp : 2 ^ p * Bp = 3 ^ op * B + ap)
    (hap : 2 ^ op * ap < 2 ^ p * 3 ^ op)
    (hupper : 2 ^ mu * Zj = 3 ^ ou * c + au)
    (hau : 2 ^ ou * au < 2 ^ mu * 3 ^ ou)
    (hlower : 2 ^ ml * Bp = 3 ^ ol * (9 * c - 1) + al)
    (hal : 2 ^ ol * al < 2 ^ ml * 3 ^ ol)
    (hou_cap : ou ≤ j + M + 6) (hol_cap : ol ≤ op + M + 4)
    (hol_decl : ol ≤ op + H)
    (hou_low : j + 6 ≤ ou) (hop : op ≤ 40) (hevens : p - op ≤ 41)
    (hop_p : op ≤ p) (hou_mu : ou ≤ mu) (hol_ml : ol ≤ ml)
    (hcomp : B ≤ 1769481 * c) (hcB : c < B) :
    ou + op = j + ol + 6 ∧ mu + p = ml + j + 3 ∧ mu - ou ≤ 1 := by
  obtain ⟨hepsu, hepsl, hdelta, hFB, h9c, hepsu0, hepsl0, hdelta0, hFBhalf,
    hFBdev, hBpos, hBppos, hZjpos⟩ :=
    common_bounds hM hW hu hc hB hZj hBp hap hupper hau hlower hal
      hc (by omega) hou_cap hol_cap hop hevens hop_p hcomp hcB
  set epsu : ℚ := (au : ℚ) / (3 ^ ou * c) with hepsu_def
  set epsl : ℚ := (al : ℚ) / (3 ^ ol * (9 * c - 1)) with hepsl_def
  set delta : ℚ := (ap : ℚ) / (3 ^ op * B) with hdelta_def
  set FB : ℚ := ((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j) with hFB_def
  have hc1 : ((9 * c - 1 : ℕ) : ℚ) = 9 * c - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    ring
  have hepsl2 : epsl ≤ etaS M := by
    rw [hepsl_def, ← hc1]
    exact hepsl
  have hepsl02 : 0 ≤ epsl := by
    rw [hepsl_def, ← hc1]
    exact hepsl0
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  have hBQ : (0 : ℚ) < B := by exact_mod_cast hBpos
  have hBpQ : (0 : ℚ) < Bp := by exact_mod_cast hBppos
  have hZjQ : (0 : ℚ) < Zj := by exact_mod_cast hZjpos
  have h9c1 : (0 : ℚ) < 9 * c - 1 := by
    have h1c : (1 : ℚ) ≤ c := by exact_mod_cast hc
    linarith only [h1c]
  have su_eq : (2 : ℚ) ^ mu / 3 ^ ou = (c / Zj) * (1 + epsu) := by
    have hupperQ : (2 : ℚ) ^ mu * Zj = 3 ^ ou * c + au := by
      exact_mod_cast hupper
    rw [hepsu_def]
    exact slope_eq hZjQ hcQ hupperQ
  have sl_eq : (2 : ℚ) ^ ml / 3 ^ ol = ((9 * c - 1) / Bp) * (1 + epsl) := by
    have hlowerQ : (2 : ℚ) ^ ml * Bp = 3 ^ ol * (9 * c - 1) + al := by
      rw [← hc1]
      exact_mod_cast hlower
    rw [hepsl_def]
    exact slope_eq hBpQ h9c1 hlowerQ
  have Bp_eq : (Bp : ℚ) = (3 ^ op / 2 ^ p) * B * (1 + delta) := by
    have hBpQ' : (2 : ℚ) ^ p * Bp = 3 ^ op * B + ap := by exact_mod_cast hBp
    rw [hdelta_def]
    exact bp_eq hBQ hBpQ'
  have BZj_eq : (B : ℚ) / Zj = (8 / 81) * (2 / 3) ^ j * FB := by
    rw [hFB_def]
    field_simp
  set A : ℤ := (ml - mu) - (p - j - 3) with hA_def
  set E' : ℤ := (ol - op) - (ou - j - 6) with hE_def
  have hid : (2 : ℚ) ^ A / (3 : ℚ) ^ E'
      = (1 - 1 / (9 * c)) * (1 / FB) * (1 / (1 + delta))
        * ((1 + epsl) / (1 + epsu)) := by
    have hsl_su : ((2 : ℚ) ^ ml / 3 ^ ol) / ((2 : ℚ) ^ mu / 3 ^ ou)
        = (2 : ℚ) ^ ((p : ℤ) - j - 3) * (3 : ℚ) ^ ((j : ℤ) + 6 - op)
          * ((1 - 1 / (9 * c)) * (1 / FB) * (1 / (1 + delta))
            * ((1 + epsl) / (1 + epsu))) := by
      rw [su_eq, sl_eq, Bp_eq]
      have hBZj : (B : ℚ) / Zj = (8 / 81) * (2 / 3) ^ j * FB := BZj_eq
      have hpre2 : (2 : ℚ) ^ ((p : ℤ) - j - 3) = 2 ^ p / (8 * 2 ^ j) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
          zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
        push_cast
        field_simp
        rw [zpow_natCast, zpow_natCast]
        ring
      have hpre3 : (3 : ℚ) ^ ((j : ℤ) + 6 - op) = 729 * 3 ^ j / 3 ^ op := by
        rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0),
          zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
        push_cast
        field_simp
        rw [zpow_natCast, zpow_natCast]
        ring
      rw [hpre2, hpre3]
      field_simp
      have h23 : (2 / 3 : ℚ) ^ j = 2 ^ j / 3 ^ j := div_pow 2 3 j
      have hprod : 81 * (B : ℚ) * 3 ^ j = 8 * Zj * 2 ^ j * FB := by
        have h1 := hBZj
        rw [h23] at h1
        field_simp at h1
        linear_combination h1
      nlinarith only [hprod,
        mul_pos (show (0 : ℚ) < 1 + epsl by linarith only [hepsl02])
          (show (0 : ℚ) < 1 + epsu by linarith only [hepsu0])]
    have hA_id : (2 : ℚ) ^ A / (3 : ℚ) ^ E'
        = (((2 : ℚ) ^ ml / 3 ^ ol) / ((2 : ℚ) ^ mu / 3 ^ ou))
          / ((2 : ℚ) ^ ((p : ℤ) - j - 3) * (3 : ℚ) ^ ((j : ℤ) + 6 - op)) := by
      rw [hA_def, hE_def]
      simp only [zpow_sub₀ (show (2 : ℚ) ≠ 0 by norm_num),
        zpow_sub₀ (show (3 : ℚ) ≠ 0 by norm_num), zpow_natCast]
      field_simp
      rw [zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
      norm_num
    rw [hA_id, hsl_su]
    field_simp
  have hf1 : |(1 - 1 / (9 * (c : ℚ))) - 1| ≤ etaS M := by
    have heq : (1 - 1 / (9 * (c : ℚ))) - 1 = -(1 / (9 * c)) := by ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    exact h9c
  have hf2 : |(1 / FB) - 1| ≤ etaS M := by
    have heq : (1 / FB) - 1 = -(FB - 1) / FB := by
      field_simp
      ring
    rw [heq, abs_div, abs_neg, abs_of_pos (by linarith only [hFBhalf] : (0 : ℚ) < FB)]
    rw [div_le_iff₀ (by linarith only [hFBhalf] : (0 : ℚ) < FB)]
    have hW1 : (1 : ℚ) ≤ W := by
      have : 1 ≤ W := by rw [hW]; exact Nat.one_le_two_pow
      exact_mod_cast this
    have h1 : |FB - 1| ≤ 1 / (4 * W) := hFBdev
    have h2 : 1 / (2 * (W : ℚ)) ≤ etaS M := by
      rw [etaS_eq]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hWQ : (W : ℚ) = 2 ^ (4 * M + 100) := by rw [hW]; push_cast; ring
      rw [hWQ]
      have h32 : (1 : ℚ) ≤ (3 / 2) ^ (M + 4) := one_le_pow₀ (by norm_num)
      have hpow : (2 : ℚ) ^ (4 * M + 58) ≤ 2 * 2 ^ (4 * M + 100) := by
        have h1 : (2 : ℚ) ^ (4 * M + 58) ≤ 2 ^ (4 * M + 100) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith only [h1, pow_pos (show (0 : ℚ) < 2 by norm_num) (4 * M + 100)]
      nlinarith only [h32, hpow,
        mul_nonneg (show (0 : ℚ) ≤ (3 / 2) ^ (M + 4) - 1 by linarith only [h32])
          (show (0 : ℚ) ≤ 2 * (2 : ℚ) ^ (4 * M + 100) by positivity)]
    have hFBeta : etaS M / 2 ≤ etaS M * FB :=
      by nlinarith only [hFBhalf, etaS_pos M,
        mul_nonneg (le_of_lt (etaS_pos M))
          (show (0 : ℚ) ≤ FB - 1 / 2 by linarith only [hFBhalf])]
    have h2' : 1 / (4 * (W : ℚ)) ≤ etaS M / 2 := by
      have heq : 1 / (4 * (W : ℚ)) = (1 / (2 * W)) / 2 := by
        field_simp
        ring
      rw [heq]
      linarith only [h2]
    nlinarith only [h1, h2', hFBeta]
  have hf3 : |(1 / (1 + delta)) - 1| ≤ etaS M := by
    have heq : (1 / (1 + delta)) - 1 = -delta / (1 + delta) := by
      field_simp
      ring
    rw [heq, abs_div, abs_neg, abs_of_nonneg hdelta0,
      abs_of_pos (by linarith only [hdelta0] : (0 : ℚ) < 1 + delta)]
    rw [div_le_iff₀ (by linarith only [hdelta0] : (0 : ℚ) < 1 + delta)]
    nlinarith only [hdelta, hdelta0, etaS_pos M]
  have hf4 : |((1 + epsl) / (1 + epsu)) - 1| ≤ etaS M := by
    have heq : (1 + epsl) / (1 + epsu) - 1 = (epsl - epsu) / (1 + epsu) := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos (by linarith only [hepsu0] : (0 : ℚ) < 1 + epsu)]
    rw [div_le_iff₀ (by linarith only [hepsu0] : (0 : ℚ) < 1 + epsu)]
    have hdiff : |epsl - epsu| ≤ etaS M := by
      rw [abs_le]
      constructor <;> linarith only [hepsu, hepsl2, hepsu0, hepsl02, etaS_pos M]
    nlinarith only [hdiff, hepsu0, etaS_pos M]
  have hclose : |(2 : ℚ) ^ A / (3 : ℚ) ^ E' - 1| ≤ 5 * etaS M := by
    rw [hid]
    exact prod_four_close (etaS_le M hM) (le_of_lt (etaS_pos M))
      hf1 hf2 hf3 hf4
  have hE'bound : |E'| ≤ (M : ℤ) + 44 := by
    rw [hE_def, abs_le]
    constructor <;> omega
  obtain ⟨hE'0, hA0⟩ := matching_of_close hM hE'bound hclose
  have hmatch1 : ou + op = j + ol + 6 := by
    have h1 : E' = 0 := hE'0
    rw [hE_def] at h1
    omega
  have hmatch2 : mu + p = ml + j + 3 := by
    have h1 : A = 0 := hA0
    rw [hA_def] at h1
    omega
  refine ⟨hmatch1, hmatch2, ?_⟩
  by_contra hev
  push Not at hev
  have hdiff : (5 : ℤ) ≤ (ml - ol) - (p - op) := by
    have hA1 : A = 0 := hA0
    have hE1 : E' = 0 := hE'0
    rw [hA_def] at hA1
    rw [hE_def] at hE1
    omega
  have hrho : (9 * (c : ℚ) - 1) / B
      = (2 / 3 : ℚ) ^ ((ol : ℤ) - op) * 2 ^ ((ml - ol) - (p - op) : ℤ)
        * ((1 + delta) / (1 + epsl)) := by
    have h1 : (9 * (c : ℚ) - 1) / B
        = ((2 : ℚ) ^ ml / 3 ^ ol) * (3 ^ op / 2 ^ p)
          * ((1 + delta) / (1 + epsl)) := by
      rw [sl_eq, Bp_eq]
      field_simp
    rw [h1]
    simp only [zpow_sub₀ (show (2 / 3 : ℚ) ≠ 0 by norm_num),
      zpow_sub₀ (show (2 : ℚ) ≠ 0 by norm_num), zpow_natCast, div_pow]
    field_simp
  have hK : (20 / 21 : ℚ) ≤ (1 + delta) / (1 + epsl) := by
    rw [le_div_iff₀ (by linarith only [hepsl02] : (0 : ℚ) < 1 + epsl)]
    nlinarith only [hdelta0, hepsl2, etaS_le M hM]
  have h23E : (8 / 27 : ℚ) ≤ (2 / 3) ^ ((ol : ℤ) - op) := by
    have h1 : (2 / 3 : ℚ) ^ ((ol : ℤ) - op) = 1 / (3 / 2) ^ ((ol : ℤ) - op) := by
      have h23 : (2 / 3 : ℚ) = (3 / 2)⁻¹ := by norm_num
      rw [h23, inv_zpow, ← one_div]
    rw [h1]
    have h2 : (3 / 2 : ℚ) ^ ((ol : ℤ) - op) ≤ (3 / 2) ^ (3 : ℕ) := by
      have h3 : (3 / 2 : ℚ) ^ ((ol : ℤ) - op)
          ≤ (3 / 2) ^ (((3 : ℕ)) : ℤ) := by
        apply zpow_le_zpow_right₀ (by norm_num)
        omega
      rwa [zpow_natCast] at h3
    have h3 : (0 : ℚ) < (3 / 2) ^ ((ol : ℤ) - op) := by positivity
    rw [le_div_iff₀ h3]
    nlinarith only [h2]
  have h2diff : (32 : ℚ) ≤ (2 : ℚ) ^ ((ml - ol) - (p - op) : ℤ) := by
    have h1 : (2 : ℚ) ^ ((5 : ℕ) : ℤ)
        ≤ (2 : ℚ) ^ ((ml - ol) - (p - op) : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rwa [zpow_natCast] at h1
  have hrho_ge : (5120 / 567 : ℚ) ≤ (9 * c - 1) / B := by
    rw [hrho]
    have hprod : (8 / 27 : ℚ) * 32 * (20 / 21)
        ≤ (2 / 3) ^ ((ol : ℤ) - op) * 2 ^ ((ml - ol) - (p - op) : ℤ)
          * ((1 + delta) / (1 + epsl)) := by
      apply mul_le_mul _ hK (by norm_num) (by positivity)
      exact mul_le_mul h23E h2diff (by norm_num) (by positivity)
    nlinarith only [hprod]
  have hrho_lt : (9 * (c : ℚ) - 1) / B < 9 := by
    rw [div_lt_iff₀ hBQ]
    have hcB' : (c : ℚ) < B := by exact_mod_cast hcB
    nlinarith only [hcB']
  nlinarith only [hrho_ge, hrho_lt]

end CollatzConjecture.BothArmSlopeApplication
