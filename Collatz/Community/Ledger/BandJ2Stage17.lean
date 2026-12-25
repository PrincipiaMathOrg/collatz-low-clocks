import Mathlib
import Collatz.Community.Ledger.BandJ2Stage8
import Collatz.Community.Ledger.BandJ2Stage12

/-! Stage17 draft lean-282e40ac071f DO NOT SUBMIT until stage14/15/16
verdicts (one in-flight check per lane): top equality boundary of the
j=2 sign table, completing stage13 (which covered alpha = 16/9 and
alpha = 32/27). At alpha = 8/3 the d=1 gaps vanish and the d=2,3 gaps
are negative, for m >= 6, t = (2/3)^(m+2); plus the concrete-alpha
form via stage12 alpha_eq_iff. Concrete CDEA predicate identification
NOT in this file; persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage17

open BandJ2Stage1 BandJ2Stage8 BandJ2Stage12

theorem mixed_eq_top {m : ℕ} (hm : 6 ≤ m) :
    gapD2_1 (8 / 3 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_1 (8 / 3 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapD2_2 (8 / 3 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 (8 / 3 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 (8 / 3 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 (8 / 3 : ℝ) ((2 / 3 : ℝ) ^ (m + 2)) < 0 :=
  ⟨(gapD2_1_sign_concrete _ hm).2.1.mpr rfl,
    (gapE2_1_sign_concrete _ hm).2.1.mpr rfl,
    (gapD2_2_sign_concrete _ hm).1.mpr (by norm_num),
    (gapE2_2_sign_concrete _ hm).1.mpr (by norm_num),
    (gapD2_3_sign_concrete _ hm).1.mpr (by norm_num),
    (gapE2_3_sign_concrete _ hm).1.mpr (by norm_num)⟩

theorem mixed_eq_top_concrete {m a : ℕ} (hm : 6 ≤ m)
    (heq : (1 / 2 : ℝ) ^ a = (8 / 3) * (2 / 3) ^ (m + 2)) :
    gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2)) < 0 := by
  have h : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a = 8 / 3 :=
    (alpha_eq_iff m a).mpr heq
  rw [h]
  exact mixed_eq_top hm

end BandJ2Stage17
