import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1

/-! Stage54 lean-282e40ac071f DO NOT SUBMIT until stage53 verdict:
threshold discharge: concrete alpha = (3/2)^(m+2) * (1/2)^a never
equals 8/3, 16/9 or 32/27 (parity: equality would give a power of
3 equal to a power of 2 in Nat). Discharges the ha1/ha2/ha3
hypotheses carried by stage49/stage52.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage54

open BandJ2Stage1

theorem alpha_ne_eight_thirds {m a : ℕ} :
    (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (8/3 : ℝ) := by
  intro h
  have hα : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a
      = (3 : ℝ) ^ (m + 2) / (2 : ℝ) ^ (m + 2 + a) := by
    rw [div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [hα] at h
  have h2 : (3 : ℝ) ^ (m + 3) = (2 : ℝ) ^ (m + a + 5) := by
    field_simp at h
    have e1 : (3 : ℝ) ^ (m + 3) = 3 * (3 : ℝ) ^ (m + 2) := by ring
    have e2 : (2 : ℝ) ^ (m + a + 5) = 8 * (2 : ℝ) ^ (m + 2 + a) := by ring
    rw [e1, e2]
    linarith [h]
  have hnat : (3 : ℕ) ^ (m + 3) = (2 : ℕ) ^ (m + a + 5) := by
    exact_mod_cast h2
  have h1 : (3 : ℕ) ^ (m + 3) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hmod : (2 : ℕ) ^ (m + a + 5) % 2 = 0 := by
    rw [Nat.pow_mod]
    simp
  omega

theorem alpha_ne_sixteen_ninths {m a : ℕ} :
    (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (16/9 : ℝ) := by
  intro h
  have hα : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a
      = (3 : ℝ) ^ (m + 2) / (2 : ℝ) ^ (m + 2 + a) := by
    rw [div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [hα] at h
  have h2 : (3 : ℝ) ^ (m + 4) = (2 : ℝ) ^ (m + a + 6) := by
    field_simp at h
    have e1 : (3 : ℝ) ^ (m + 4) = 9 * (3 : ℝ) ^ (m + 2) := by ring
    have e2 : (2 : ℝ) ^ (m + a + 6) = 16 * (2 : ℝ) ^ (m + 2 + a) := by ring
    rw [e1, e2]
    linarith [h]
  have hnat : (3 : ℕ) ^ (m + 4) = (2 : ℕ) ^ (m + a + 6) := by
    exact_mod_cast h2
  have h1 : (3 : ℕ) ^ (m + 4) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hmod : (2 : ℕ) ^ (m + a + 6) % 2 = 0 := by
    rw [Nat.pow_mod]
    simp
  omega

theorem alpha_ne_thirtytwo_twentysevenths {m a : ℕ} :
    (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (32/27 : ℝ) := by
  intro h
  have hα : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a
      = (3 : ℝ) ^ (m + 2) / (2 : ℝ) ^ (m + 2 + a) := by
    rw [div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [hα] at h
  have h2 : (3 : ℝ) ^ (m + 5) = (2 : ℝ) ^ (m + a + 7) := by
    field_simp at h
    have e1 : (3 : ℝ) ^ (m + 5) = 27 * (3 : ℝ) ^ (m + 2) := by ring
    have e2 : (2 : ℝ) ^ (m + a + 7) = 32 * (2 : ℝ) ^ (m + 2 + a) := by ring
    rw [e1, e2]
    linarith [h]
  have hnat : (3 : ℕ) ^ (m + 5) = (2 : ℕ) ^ (m + a + 7) := by
    exact_mod_cast h2
  have h1 : (3 : ℕ) ^ (m + 5) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hmod : (2 : ℕ) ^ (m + a + 7) % 2 = 0 := by
    rw [Nat.pow_mod]
    simp
  omega

end BandJ2Stage54
