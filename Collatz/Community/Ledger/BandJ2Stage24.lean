import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7

/-! Stage24 lean-282e40ac071f DO NOT SUBMIT until stage23 verdict:
monotonicity of the six j=2 gaps. Each gap is affine in alpha with
negative factor (stage1), hence strictly antitone in alpha for
t < 1, with exact difference formula; concretely at
alpha = (3/2)^(m+2)*(1/2)^a (m >= 6) each gap strictly increases
from a to a+1 as alpha halves. This is the monotonicity input the
redundancy assembly needs; concrete CDEA predicate identification
and gap_other assembly NOT in this file; persistence/gamma/StepOnS
NOT established. -/
namespace BandJ2Stage24

open BandJ2Stage1 BandJ2Stage7

theorem gapD2_1_sub (alpha1 alpha2 t : ℝ) :
    gapD2_1 alpha2 t - gapD2_1 alpha1 t = (alpha2 - alpha1) * ((-27/26) + (9/13) * t) := by
  rw [gapD2_1_eq, gapD2_1_eq]; ring

theorem gapD2_1_strictAnti {t : ℝ} (ht : t < 1) :
    StrictAnti fun alpha => gapD2_1 alpha t := by
  intro alpha1 alpha2 h
  have hf := gapD2_1_factor_neg ht
  have hsub := gapD2_1_sub alpha1 alpha2 t
  have : gapD2_1 alpha2 t - gapD2_1 alpha1 t < 0 := by
    rw [hsub]; exact mul_neg_of_pos_of_neg (by linarith) hf
  linarith

theorem gapE2_1_sub (alpha1 alpha2 t : ℝ) :
    gapE2_1 alpha2 t - gapE2_1 alpha1 t = (alpha2 - alpha1) * ((-3/2) + (3/2) * t) := by
  rw [gapE2_1_eq, gapE2_1_eq]; ring

theorem gapE2_1_strictAnti {t : ℝ} (ht : t < 1) :
    StrictAnti fun alpha => gapE2_1 alpha t := by
  intro alpha1 alpha2 h
  have hf := gapE2_1_factor_neg ht
  have hsub := gapE2_1_sub alpha1 alpha2 t
  have : gapE2_1 alpha2 t - gapE2_1 alpha1 t < 0 := by
    rw [hsub]; exact mul_neg_of_pos_of_neg (by linarith) hf
  linarith

theorem gapD2_2_sub (alpha1 alpha2 t : ℝ) :
    gapD2_2 alpha2 t - gapD2_2 alpha1 t = (alpha2 - alpha1) * ((-243/188) + (27/47) * t) := by
  rw [gapD2_2_eq, gapD2_2_eq]; ring

theorem gapD2_2_strictAnti {t : ℝ} (ht : t < 1) :
    StrictAnti fun alpha => gapD2_2 alpha t := by
  intro alpha1 alpha2 h
  have hf := gapD2_2_factor_neg ht
  have hsub := gapD2_2_sub alpha1 alpha2 t
  have : gapD2_2 alpha2 t - gapD2_2 alpha1 t < 0 := by
    rw [hsub]; exact mul_neg_of_pos_of_neg (by linarith) hf
  linarith

theorem gapE2_2_sub (alpha1 alpha2 t : ℝ) :
    gapE2_2 alpha2 t - gapE2_2 alpha1 t = (alpha2 - alpha1) * ((-9/4) + (9/4) * t) := by
  rw [gapE2_2_eq, gapE2_2_eq]; ring

theorem gapE2_2_strictAnti {t : ℝ} (ht : t < 1) :
    StrictAnti fun alpha => gapE2_2 alpha t := by
  intro alpha1 alpha2 h
  have hf := gapE2_2_factor_neg ht
  have hsub := gapE2_2_sub alpha1 alpha2 t
  have : gapE2_2 alpha2 t - gapE2_2 alpha1 t < 0 := by
    rw [hsub]; exact mul_neg_of_pos_of_neg (by linarith) hf
  linarith

theorem gapD2_3_sub (alpha1 alpha2 t : ℝ) :
    gapD2_3 alpha2 t - gapD2_3 alpha1 t = (alpha2 - alpha1) * ((-2187/1256) + (81/157) * t) := by
  rw [gapD2_3_eq, gapD2_3_eq]; ring

theorem gapD2_3_strictAnti {t : ℝ} (ht : t < 1) :
    StrictAnti fun alpha => gapD2_3 alpha t := by
  intro alpha1 alpha2 h
  have hf := gapD2_3_factor_neg ht
  have hsub := gapD2_3_sub alpha1 alpha2 t
  have : gapD2_3 alpha2 t - gapD2_3 alpha1 t < 0 := by
    rw [hsub]; exact mul_neg_of_pos_of_neg (by linarith) hf
  linarith

theorem gapE2_3_sub (alpha1 alpha2 t : ℝ) :
    gapE2_3 alpha2 t - gapE2_3 alpha1 t = (alpha2 - alpha1) * ((-27/8) + (27/8) * t) := by
  rw [gapE2_3_eq, gapE2_3_eq]; ring

theorem gapE2_3_strictAnti {t : ℝ} (ht : t < 1) :
    StrictAnti fun alpha => gapE2_3 alpha t := by
  intro alpha1 alpha2 h
  have hf := gapE2_3_factor_neg ht
  have hsub := gapE2_3_sub alpha1 alpha2 t
  have : gapE2_3 alpha2 t - gapE2_3 alpha1 t < 0 := by
    rw [hsub]; exact mul_neg_of_pos_of_neg (by linarith) hf
  linarith

theorem gapD2_1_concrete_succ_gt {m a : ℕ} (hm : 6 ≤ m) :
    gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) <
      gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1))
        ((2 / 3 : ℝ) ^ (m + 2)) := by
  apply gapD2_1_strictAnti (t_lt_one_of_m_ge_six hm)
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have heq : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1) =
      ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) / 2 := by
    rw [pow_succ]; ring
  rw [heq]; linarith

theorem gapE2_1_concrete_succ_gt {m a : ℕ} (hm : 6 ≤ m) :
    gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) <
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1))
        ((2 / 3 : ℝ) ^ (m + 2)) := by
  apply gapE2_1_strictAnti (t_lt_one_of_m_ge_six hm)
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have heq : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1) =
      ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) / 2 := by
    rw [pow_succ]; ring
  rw [heq]; linarith

theorem gapD2_2_concrete_succ_gt {m a : ℕ} (hm : 6 ≤ m) :
    gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) <
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1))
        ((2 / 3 : ℝ) ^ (m + 2)) := by
  apply gapD2_2_strictAnti (t_lt_one_of_m_ge_six hm)
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have heq : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1) =
      ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) / 2 := by
    rw [pow_succ]; ring
  rw [heq]; linarith

theorem gapE2_2_concrete_succ_gt {m a : ℕ} (hm : 6 ≤ m) :
    gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) <
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1))
        ((2 / 3 : ℝ) ^ (m + 2)) := by
  apply gapE2_2_strictAnti (t_lt_one_of_m_ge_six hm)
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have heq : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1) =
      ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) / 2 := by
    rw [pow_succ]; ring
  rw [heq]; linarith

theorem gapD2_3_concrete_succ_gt {m a : ℕ} (hm : 6 ≤ m) :
    gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) <
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1))
        ((2 / 3 : ℝ) ^ (m + 2)) := by
  apply gapD2_3_strictAnti (t_lt_one_of_m_ge_six hm)
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have heq : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1) =
      ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) / 2 := by
    rw [pow_succ]; ring
  rw [heq]; linarith

theorem gapE2_3_concrete_succ_gt {m a : ℕ} (hm : 6 ≤ m) :
    gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) <
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1))
        ((2 / 3 : ℝ) ^ (m + 2)) := by
  apply gapE2_3_strictAnti (t_lt_one_of_m_ge_six hm)
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have heq : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (a + 1) =
      ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) / 2 := by
    rw [pow_succ]; ring
  rw [heq]; linarith

end BandJ2Stage24
