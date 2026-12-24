import Mathlib
import Collatz.Community.Ledger.BandJ2Stage13
import Collatz.Community.Ledger.BandJ2Stage15
import Collatz.Community.Ledger.BandJ2Stage16
import Collatz.Community.Ledger.BandJ2Stage17
import Collatz.Community.Ledger.BandJ2Stage18

/-! Stage23 lean-282e40ac071f: exhaustive seven-regime classification
of the j=2 sign table (m >= 6, t = (2/3)^(m+2)), assembling stages
13/15/16/17/18. Every alpha lies in exactly the listed order of
regimes separated by 32/27 < 16/9 < 8/3: all-positive, d=3 zero,
mixed-low, d=2 zero, mixed-mid, d=1 zero, all-negative; plus the
concrete-alpha form with (1/2)^a against T*t. Concrete CDEA
predicate identification and redundancy gap_other assembly NOT in
this file; persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage23

open BandJ2Stage1 BandJ2Stage13 BandJ2Stage15 BandJ2Stage16
  BandJ2Stage17 BandJ2Stage18

theorem sign_classification {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (alpha < (32 / 27 : ℝ) ∧
      0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))) ∨
    (alpha = (32 / 27 : ℝ) ∧
      0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0) ∨
    ((32 / 27 : ℝ) < alpha ∧ alpha < (16 / 9 : ℝ) ∧
      0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0) ∨
    (alpha = (16 / 9 : ℝ) ∧
      0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0) ∨
    ((16 / 9 : ℝ) < alpha ∧ alpha < (8 / 3 : ℝ) ∧
      0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0) ∨
    (alpha = (8 / 3 : ℝ) ∧
      gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0) ∨
    ((8 / 3 : ℝ) < alpha ∧
      gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0) := by
  rcases lt_trichotomy alpha (32 / 27 : ℝ) with h | h | h
  · exact Or.inl ⟨h, all_pos_of_alpha_lt_low hm h⟩
  · subst h
    exact Or.inr (Or.inl (And.intro rfl (mixed_band_eq_low hm)))
  · rcases lt_trichotomy alpha (16 / 9 : ℝ) with h2 | h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨h, h2, mixed_band_low hm h h2⟩))
    · subst h2
      exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro rfl (mixed_band_eq_mid hm)))))
    · rcases lt_trichotomy alpha (8 / 3 : ℝ) with h3 | h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨h2, h3, mixed_band_mid hm h2 h3⟩))))
      · subst h3
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (And.intro rfl (mixed_eq_top hm)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ⟨h3, all_neg_of_alpha_gt_top hm h3⟩)))))

theorem sign_classification_concrete {m a : ℕ} (hm : 6 ≤ m) :
    ((1 / 2 : ℝ) ^ a < (32 / 27 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) ∧
      0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))) ∨
    ((1 / 2 : ℝ) ^ a = (32 / 27 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) ∧
      0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0) ∨
    ((32 / 27 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) < (1 / 2 : ℝ) ^ a ∧ (1 / 2 : ℝ) ^ a < (16 / 9 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) ∧
      0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0) ∨
    ((1 / 2 : ℝ) ^ a = (16 / 9 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) ∧
      0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0) ∨
    ((16 / 9 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) < (1 / 2 : ℝ) ^ a ∧ (1 / 2 : ℝ) ^ a < (8 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) ∧
      0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0) ∨
    ((1 / 2 : ℝ) ^ a = (8 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) ∧
      gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0) ∨
    ((8 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m + 2) < (1 / 2 : ℝ) ^ a ∧
      gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0) := by
  rcases lt_trichotomy ((1 / 2 : ℝ) ^ a)
      ((32 / 27 : ℝ) * (2 / 3 : ℝ) ^ (m + 2)) with h | h | h
  · exact Or.inl ⟨h, all_pos_concrete hm h⟩
  · exact Or.inr (Or.inl (And.intro h (mixed_eq_low_concrete hm h)))
  · rcases lt_trichotomy ((1 / 2 : ℝ) ^ a)
        ((16 / 9 : ℝ) * (2 / 3 : ℝ) ^ (m + 2)) with h2 | h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨h, h2, mixed_low_concrete hm h h2⟩))
    · exact Or.inr (Or.inr (Or.inr
        (Or.inl (And.intro h2 (mixed_eq_mid_concrete hm h2)))))
    · rcases lt_trichotomy ((1 / 2 : ℝ) ^ a)
          ((8 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m + 2)) with h3 | h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨h2, h3, mixed_mid_concrete hm h2 h3⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (And.intro h3 (mixed_eq_top_concrete hm h3)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ⟨h3, all_neg_concrete hm h3⟩)))))

end BandJ2Stage23
