import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage1

/-! Fc012ClosedForms for lean-aa072c324606: thinking-e closed forms
(n-8e61f742db) for the gap lines defined in Fc012CorrectedStage1
(sole E definition, owner lean-b5a0e173fb47). With
Uc = (3/2)^(t+2), V = (3/2)^s, Yc = (1/2)^(s+delta), K = Yc*Uc,
Yi = (1/2)^(i+delta), Pi = (3/2)^i: ACDE (o=0) and DEAC (o=1)
closed forms for i <= s+2, EACD (o=2) for i <= s, and ACDE
corollaries at i = s+2 and i = s+1. Exact-verified against the
stage1 definitions (fractions, s<25). This is algebra only:
E_peak sandwich / Gamma NOT established. -/
namespace Fc012ClosedForms

open Fc012CorrectedStage1

theorem xi_mul_yi {s delta i : ℕ} (hi : i ≤ s + 2) :
    (1 / (2 : ℝ) ^ (s + 2 - i)) * (1 / 2 ^ (i + delta))
      = 1 / 2 ^ (s + 2 + delta) := by
  simp only [one_div, ← mul_inv, ← pow_add]
  congr 2
  omega

theorem yc_eq (s delta : ℕ) :
    (1 / 2 : ℝ) ^ (s + delta) = 4 / 2 ^ (s + 2 + delta) := by
  have hx : (2 : ℝ) ^ (s + delta) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow,
    show s + 2 + delta = (s + delta) + 2 by ring, pow_add]
  field_simp [hx]
  ring

theorem w_eq (s delta t : ℕ) :
    (3 / 2 : ℝ) ^ (t + 2) / 2 ^ (s + 2 + delta)
      = ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2)) / 4 := by
  rw [yc_eq]
  field_simp

theorem acde_alpha {s delta t i : ℕ} (hi : i ≤ s + 2) :
    gapAlpha s delta t i 0
      = -3 * (3 / 2 : ℝ) ^ (t + 2) / 2 - 1 / 4
        - ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2)) / 4
        + (1 / 2) ^ (i + delta) * (3 / 2) ^ (t + 2)
        + (3 / 2) ^ i / (3 / 2) ^ s := by
  have hw := w_eq s delta t
  unfold gapAlpha
  simp only [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, show (3 / 2 : ℝ) = 3 * (2 : ℝ)⁻¹ by norm_num, mul_pow, div_pow, one_pow, one_div, ← inv_pow] at hw ⊢
  linear_combination -hw

theorem acde_beta {s delta t i : ℕ} (hi : i ≤ s + 2) :
    gapBeta s delta t i 0
      = -1 / 2 - 3 / (3 / 2 : ℝ) ^ s
        + 2 * (1 / 2) ^ (i + delta) * (3 / 2) ^ (t + 2)
        - ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2)) / 2
        + 2 * (3 / 2) ^ i / (3 / 2) ^ s := by
  have hprod := xi_mul_yi (delta := delta) hi
  have hyc := yc_eq s delta
  unfold gapBeta
  simp only [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, show (3 / 2 : ℝ) = 3 * (2 : ℝ)⁻¹ by norm_num, mul_pow, div_pow, one_pow, one_div, ← inv_pow] at hprod hyc ⊢
  ring_nf at hprod hyc ⊢
  linear_combination
    (-2 * (3 ^ (t + 2) * (2 : ℝ)⁻¹ ^ (t + 2))) * hprod
      + ((3 ^ (t + 2) * (2 : ℝ)⁻¹ ^ (t + 2)) / 2) * hyc

theorem deac_alpha {s delta t i : ℕ} (hi : i ≤ s + 2) :
    gapAlpha s delta t i 1
      = (3 / 2 : ℝ) ^ (t + 2) * (1 - (1 / 2) ^ (s + delta)) / 2
        - 1 / 4 - (1 - (1 / 2) ^ (i + delta)) / (3 / 2) ^ s
        + (1 / 2) ^ (s + delta) * (3 / 2) ^ i
          / (4 * (3 / 2) ^ s) := by
  rcases (by omega : i ≤ s ∨ i = s + 1 ∨ i = s + 2) with h | h | h
  · obtain ⟨d, rfl⟩ : ∃ d, s = i + d := ⟨s - i, by omega⟩
    unfold gapAlpha
    simp only [show i + d + 2 - i = d + 2 by omega, div_pow, one_pow,
      pow_add]
    field_simp
    ring
  · subst h
    unfold gapAlpha
    simp only [show s + 2 - (s + 1) = 1 by omega, div_pow, one_pow,
      pow_add]
    field_simp
    ring
  · subst h
    unfold gapAlpha
    simp only [show s + 2 - (s + 2) = 0 by omega, div_pow, one_pow,
      pow_add]
    field_simp
    ring

theorem deac_beta {s delta t i : ℕ} (hi : i ≤ s + 2) :
    gapBeta s delta t i 1
      = -1 / 2 - 1 / (3 / 2 : ℝ) ^ s
        + ((3 / 2) ^ i * (1 / 2) ^ (s + delta) / 2
          + 2 * (1 / 2) ^ (i + delta)
          - (1 / 2) ^ (s + delta)) / (3 / 2) ^ s := by
  rcases (by omega : i ≤ s ∨ i = s + 1 ∨ i = s + 2) with h | h | h
  · obtain ⟨d, rfl⟩ : ∃ d, s = i + d := ⟨s - i, by omega⟩
    unfold gapBeta
    simp only [show i + d + 2 - i = d + 2 by omega, div_pow, one_pow,
      pow_add]
    field_simp
    ring
  · subst h
    unfold gapBeta
    simp only [show s + 2 - (s + 1) = 1 by omega, div_pow, one_pow,
      pow_add]
    field_simp
    ring
  · subst h
    unfold gapBeta
    simp only [show s + 2 - (s + 2) = 0 by omega, div_pow, one_pow,
      pow_add]
    field_simp
    ring

theorem two_thirds_pow (i : ℕ) :
    (2 / 3 : ℝ) ^ i = 1 / (3 / 2) ^ i := by
  rw [div_pow, div_pow]
  field_simp

theorem yi_mul_uc_div {delta t i : ℕ} :
    (1 / (2 : ℝ) ^ (i + delta)) * (3 / 2) ^ (t + 2)
        / (3 / 2) ^ i
      = (3 / 2) ^ (t + 2) * (1 / 2) ^ delta / 3 ^ i := by
  simp only [div_pow, one_pow, pow_add]
  field_simp

theorem k_mul_pow_div {s delta t i : ℕ} (hi : i ≤ s) :
    ((1 / 2 : ℝ) ^ (s + delta) * (3 / 2) ^ (t + 2))
        * 3 ^ (s - i) / (3 / 2) ^ s
      = (3 / 2) ^ (t + 2) * (1 / 2) ^ delta / 3 ^ i := by
  obtain ⟨d, rfl⟩ : ∃ d, s = i + d := ⟨s - i, by omega⟩
  simp only [div_pow, one_pow, pow_add,
    Nat.add_sub_cancel_left]
  field_simp

theorem k_mul_two_pow_div {s delta t i : ℕ} :
    ((1 / 2 : ℝ) ^ (s + delta) * (3 / 2) ^ (t + 2))
        * (2 ^ (s + 1) / 3 ^ i)
      = 2 * ((3 / 2) ^ (t + 2) * (1 / 2) ^ delta / 3 ^ i) := by
  simp only [div_pow, one_pow, pow_add]
  field_simp

theorem eacd_alpha {s delta t i : ℕ} (hi : i ≤ s) :
    gapAlpha s delta t i 2
      = (3 / 2 : ℝ) ^ (t + 2) / 2 - 1 / 4
        - ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2)) / 4
        - 2 * (3 / 2) ^ (t + 2) * (2 / 3) ^ i
        + ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2))
          * 3 ^ (s - i) / (3 / 2) ^ s
        + 1 / (3 / 2) ^ s := by
  have hw := w_eq s delta t
  have hdiv := two_thirds_pow i
  have hbE := yi_mul_uc_div (delta := delta) (t := t) (i := i)
  have hE := k_mul_pow_div hi (delta := delta) (t := t)
  unfold gapAlpha
  simp only [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, show (3 / 2 : ℝ) = 3 * (2 : ℝ)⁻¹ by norm_num, mul_pow, div_pow, one_pow, one_div, ← inv_pow] at hw hdiv hbE hE ⊢
  linear_combination -hw
    + (2 * (3 ^ (t + 2) * (2 : ℝ)⁻¹ ^ (t + 2))) * hdiv + hbE - hE

theorem eacd_beta {s delta t i : ℕ} (hi : i ≤ s) :
    gapBeta s delta t i 2
      = -1 / 2 - 1 / (3 / 2 : ℝ) ^ s
        + ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2)) / 2
        + ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2))
          * (2 ^ (s + 1) / 3 ^ i - (2 / 3) ^ i) := by
  obtain ⟨d, rfl⟩ : ∃ d, s = i + d := ⟨s - i, by omega⟩
  unfold gapBeta
  simp only [show i + d + 2 - i = d + 2 by omega, div_pow, one_pow,
    pow_add]
  field_simp
  ring

theorem acde_alpha_succ_succ (s delta t : ℕ) :
    gapAlpha s delta t (s + 2) 0
      = -3 * (3 / 2 : ℝ) ^ (t + 2) / 2 + 2 := by
  have h := acde_alpha (s := s) (delta := delta) (t := t)
    (i := s + 2) (by omega)
  rw [h]
  simp only [div_pow, one_pow, pow_add]
  field_simp
  ring

theorem acde_beta_succ_succ (s delta t : ℕ) :
    gapBeta s delta t (s + 2) 0
      = 4 - 3 / (3 / 2 : ℝ) ^ s := by
  have h := acde_beta (s := s) (delta := delta) (t := t)
    (i := s + 2) (by omega)
  rw [h]
  simp only [div_pow, one_pow, pow_add]
  field_simp
  ring

theorem acde_alpha_succ (s delta t : ℕ) :
    gapAlpha s delta t (s + 1) 0
      = -3 * (3 / 2 : ℝ) ^ (t + 2) / 2 + 5 / 4
        + ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2)) / 4 := by
  have h := acde_alpha (s := s) (delta := delta) (t := t)
    (i := s + 1) (by omega)
  rw [h]
  simp only [div_pow, one_pow, pow_add]
  field_simp
  ring

theorem acde_beta_succ (s delta t : ℕ) :
    gapBeta s delta t (s + 1) 0
      = 5 / 2 - 3 / (3 / 2) ^ s
        + ((1 / 2) ^ (s + delta) * (3 / 2) ^ (t + 2)) / 2 := by
  have h := acde_beta (s := s) (delta := delta) (t := t)
    (i := s + 1) (by omega)
  rw [h]
  simp only [div_pow, one_pow, pow_add]
  field_simp
  ring

end Fc012ClosedForms
