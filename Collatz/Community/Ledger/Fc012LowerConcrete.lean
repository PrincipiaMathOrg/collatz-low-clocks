import Mathlib
import Collatz.Community.Ledger.Fc012Params

/-! Fc012LowerConcrete stage7 Concrete s-parameter instantiation of the stage6
deficit hypotheses for lean-0f0d6887cae1 item (3). Gap formulas and
E_peak identification are explicit hypotheses, NOT established. -/
namespace Fc012LowerConcrete

open Fc012LowerParams Fc012LowerDeficit

theorem two_c0W_le {s : ℕ} (hs : 4 ≤ s) :
    2 * (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      ≤ 9 / 100 / (3 / 2 : ℝ) ^ s := by
  rw [two_c0W_eq]
  have hV0 : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  rw [le_div_iff₀ hV0]
  have hprod : (1 / 2 : ℝ) ^ s * (3 / 2 : ℝ) ^ s = (3 / 4 : ℝ) ^ s := by
    rw [← mul_pow]; norm_num
  have hle : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have hbound : 9 / 32 * ((1 / 2 : ℝ) ^ s * (3 / 2 : ℝ) ^ s) ≤ 9 / 100 := by
    rw [hprod]; norm_num at hle ⊢; linarith
  have heq : 9 / 32 * (1 / 2 : ℝ) ^ s * (3 / 2 : ℝ) ^ s
      = 9 / 32 * ((1 / 2 : ℝ) ^ s * (3 / 2 : ℝ) ^ s) := by ring
  rw [heq]; exact hbound

theorem c0W_le {s : ℕ} (hs : 4 ≤ s) :
    (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      ≤ 5 / 100 / (3 / 2 : ℝ) ^ s := by
  have h := two_c0W_le hs
  have hV0 : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  have hpos : (0 : ℝ) < 1 / (3 / 2 : ℝ) ^ s := by positivity
  have h' : 2 * ((1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4)))
      ≤ 9 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by
    have e : 9 / 100 / (3 / 2 : ℝ) ^ s
        = 9 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by ring
    rw [e] at h
    have heq : 2 * (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        = 2 * ((1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))) := by ring
    rwa [heq] at h
  have e2 : 5 / 100 / (3 / 2 : ℝ) ^ s
      = 5 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by ring
  rw [e2]
  linarith

theorem c0_div_V_le {s : ℕ} (hs : 6 ≤ s) :
    (1 / ((3 / 2 : ℝ) ^ s) ^ 2) / (3 / 2 : ℝ) ^ s
      ≤ 1 / 100 / (3 / 2 : ℝ) ^ s := by
  have hsq : ((3 / 2 : ℝ) ^ s) ^ 2 = (9 / 4 : ℝ) ^ s := by
    rw [← pow_mul, show s * 2 = 2 * s by omega, pow_mul]; norm_num
  have h : (9 / 4 : ℝ) ^ 6 ≤ (9 / 4 : ℝ) ^ s :=
    pow_le_pow_right₀ (by norm_num) hs
  have hle : 1 / ((3 / 2 : ℝ) ^ s) ^ 2 ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((3 / 2 : ℝ) ^ s) ^ 2), hsq]
    norm_num at h ⊢
    linarith
  have e1 : (1 / ((3 / 2 : ℝ) ^ s) ^ 2) / (3 / 2 : ℝ) ^ s
      = (1 / ((3 / 2 : ℝ) ^ s) ^ 2) * (1 / (3 / 2 : ℝ) ^ s) := by ring
  have e2 : 1 / 100 / (3 / 2 : ℝ) ^ s
      = 1 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

theorem c0_quarter_add_c0W_le {s : ℕ} (hs : 4 ≤ s) :
    (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      ≤ 1 / 10 / (3 / 2 : ℝ) ^ s := by
  have h1 := c0_quarter_le hs
  have h2 := c0W_le hs
  have h5 : (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      = (1 / ((3 / 2 : ℝ) ^ s) ^ 2) / 4
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4)) := by ring
  rw [h5]
  have h1' : (1 / ((3 / 2 : ℝ) ^ s) ^ 2) / 4
      ≤ 5 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by
    have e : 5 / 100 / (3 / 2 : ℝ) ^ s
        = 5 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by ring
    rwa [e] at h1
  have h2' : (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      ≤ 5 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by
    have e : 5 / 100 / (3 / 2 : ℝ) ^ s
        = 5 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by ring
    rwa [e] at h2
  have e3 : 1 / 10 / (3 / 2 : ℝ) ^ s
      = 1 / 10 * (1 / (3 / 2 : ℝ) ^ s) := by ring
  rw [e3]
  linarith

theorem deac_concrete {s : ℕ} (hs : 16 ≤ s) {xy : ℝ}
    (hxy : 4 * xy / (3 / 2 : ℝ) ^ s ≤ 2 / 100 / (3 / 2 : ℝ) ^ s) :
    1 / (3 / 2 : ℝ) ^ s
      + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * (1 / 4 + 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
          + 1 / (3 / 2 : ℝ) ^ s)
      + 4 * xy / (3 / 2 : ℝ) ^ s ≤ 4 / (3 / 2 : ℝ) ^ s := by
  have hV0 : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  have h2 : 2 * (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      ≤ 9 / 100 / (3 / 2 : ℝ) ^ s := two_c0W_le (by omega)
  exact deac_deficit_le hV0 (c0_quarter_le (by omega)) h2
    (c0_div_V_le (by omega)) hxy

theorem acde_r_concrete {s : ℕ} (hs : 16 ≤ s) {w : ℝ} (hw : -9 / 4 ≤ w) :
    3 / (3 / 2 : ℝ) ^ s
      + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      - (1 / ((3 / 2 : ℝ) ^ s) ^ 2) * (w + 9 / 4)
      ≤ 4 / (3 / 2 : ℝ) ^ s := by
  have hV0 : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  have hc0 : (0 : ℝ) ≤ 1 / ((3 / 2 : ℝ) ^ s) ^ 2 := by positivity
  exact acde_r_deficit_le hV0 (c0_quarter_le (by omega))
    (c0W_le (by omega)) (mul_nonneg hc0 (by linarith))

theorem eacd_concrete {s : ℕ} (hs : 16 ≤ s) {A P B : ℝ}
    (hA : A ≤ 29 / 10 / (3 / 2 : ℝ) ^ s) (hP : 0 ≤ P)
    (hB : B ≤ 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))) :
    1 / (3 / 2 : ℝ) ^ s + A
      + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      + B - P
      - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      ≤ 4 / (3 / 2 : ℝ) ^ s := by
  have hV0 : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  have hW : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4) := by
    positivity
  exact eacd_deficit_le hV0 hA (c0_quarter_add_c0W_le (by omega)) hP hB hW

theorem eacd_concrete_weak {s : ℕ} (hs : 16 ≤ s) {A P B : ℝ}
    (hA : A ≤ 3 / (3 / 2 : ℝ) ^ s) (hP : 0 ≤ P)
    (hB : B ≤ 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))) :
    1 / (3 / 2 : ℝ) ^ s + A
      + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      + B - P
      - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      ≤ 41 / 10 / (3 / 2 : ℝ) ^ s := by
  have hV0 : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  have hW : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4) := by
    positivity
  exact eacd_deficit_le_weak hV0 hA (c0_quarter_add_c0W_le (by omega)) hP hB hW

end Fc012LowerConcrete
