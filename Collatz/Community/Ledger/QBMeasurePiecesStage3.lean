import Collatz.Community.Ledger.QBMeasureAffineInvStage1

/- [lean-e] Q(B) limit-measure M(theta), stage 3 (draft, do-not-submit
until stage 1 lands): the stated 6-piece A + B/theta formula as a
definition, its continuity at the five joins, and its global bounds
245/1296 <= piece(theta) <= 7229/34992 on [1, 3/2], from stage-1
monotonicity by sign of B and exact endpoint values. That M(theta)
equals this piecewise function (tuple enumeration/pruning and the
limit-window union identification) is NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasurePieces

open CollatzConjecture.QBMeasureAffineInv
  (affineInv affineInv_antitone_of_nonneg affineInv_monotone_of_nonpos)

noncomputable def qbPiece (t : ℝ) : ℝ :=
  if t < 256 / 243 then affineInv (1 / 8) (1328 / 19683) t
  else if t < 2432 / 2187 then affineInv (1 / 4) (-1264 / 19683) t
  else if t < 66560 / 59049 then affineInv (3 / 8) (-4000 / 19683) t
  else if t < 32 / 27 then affineInv (7 / 16) (-16160 / 59049) t
  else if t < 74240 / 59049 then affineInv (3 / 16) (1336 / 59049) t
  else affineInv (1 / 8) (664 / 6561) t


theorem piece1_bounds {t : ℝ} (h1 : (1 : ℝ) ≤ t) (h2 : t ≤ (256 / 243 : ℝ)) :
    (245 / 1296 : ℝ) ≤ affineInv (1 / 8 : ℝ) (1328 / 19683 : ℝ) t
      ∧ affineInv (1 / 8 : ℝ) (1328 / 19683 : ℝ) t ≤ (30307 / 157464 : ℝ) := by
  have hc1 : (0:ℝ) < (1 : ℝ) := by norm_num
  have hle1 := affineInv_antitone_of_nonneg (by norm_num : (0:ℝ) ≤ (1328 / 19683 : ℝ)) (1 / 8 : ℝ) hc1 h1
  have hle2 := affineInv_antitone_of_nonneg (by norm_num : (0:ℝ) ≤ (1328 / 19683 : ℝ)) (1 / 8 : ℝ) (lt_of_lt_of_le hc1 h1) h2
  unfold affineInv at hle1 hle2
  norm_num at hle1 hle2
  unfold affineInv
  constructor <;> linarith


theorem piece2_bounds {t : ℝ} (h1 : (256 / 243 : ℝ) ≤ t) (h2 : t ≤ (2432 / 2187 : ℝ)) :
    (245 / 1296 : ℝ) ≤ affineInv (1 / 4 : ℝ) (-1264 / 19683 : ℝ) t
      ∧ affineInv (1 / 4 : ℝ) (-1264 / 19683 : ℝ) t ≤ (263 / 1368 : ℝ) := by
  have hc1 : (0:ℝ) < (256 / 243 : ℝ) := by norm_num
  have hle1 := affineInv_monotone_of_nonpos (by norm_num : (-1264 / 19683 : ℝ) ≤ (0:ℝ)) (1 / 4 : ℝ) hc1 h1
  have hle2 := affineInv_monotone_of_nonpos (by norm_num : (-1264 / 19683 : ℝ) ≤ (0:ℝ)) (1 / 4 : ℝ) (lt_of_lt_of_le hc1 h1) h2
  unfold affineInv at hle1 hle2
  norm_num at hle1 hle2
  unfold affineInv
  constructor <;> linarith


theorem piece3_bounds {t : ℝ} (h1 : (2432 / 2187 : ℝ) ≤ t) (h2 : t ≤ (66560 / 59049 : ℝ)) :
    (263 / 1368 : ℝ) ≤ affineInv (3 / 8 : ℝ) (-4000 / 19683 : ℝ) t
      ∧ affineInv (3 / 8 : ℝ) (-4000 / 19683 : ℝ) t ≤ (81 / 416 : ℝ) := by
  have hc1 : (0:ℝ) < (2432 / 2187 : ℝ) := by norm_num
  have hle1 := affineInv_monotone_of_nonpos (by norm_num : (-4000 / 19683 : ℝ) ≤ (0:ℝ)) (3 / 8 : ℝ) hc1 h1
  have hle2 := affineInv_monotone_of_nonpos (by norm_num : (-4000 / 19683 : ℝ) ≤ (0:ℝ)) (3 / 8 : ℝ) (lt_of_lt_of_le hc1 h1) h2
  unfold affineInv at hle1 hle2
  norm_num at hle1 hle2
  unfold affineInv
  constructor <;> linarith


theorem piece4_bounds {t : ℝ} (h1 : (66560 / 59049 : ℝ) ≤ t) (h2 : t ≤ (32 / 27 : ℝ)) :
    (81 / 416 : ℝ) ≤ affineInv (7 / 16 : ℝ) (-16160 / 59049 : ℝ) t
      ∧ affineInv (7 / 16 : ℝ) (-16160 / 59049 : ℝ) t ≤ (7229 / 34992 : ℝ) := by
  have hc1 : (0:ℝ) < (66560 / 59049 : ℝ) := by norm_num
  have hle1 := affineInv_monotone_of_nonpos (by norm_num : (-16160 / 59049 : ℝ) ≤ (0:ℝ)) (7 / 16 : ℝ) hc1 h1
  have hle2 := affineInv_monotone_of_nonpos (by norm_num : (-16160 / 59049 : ℝ) ≤ (0:ℝ)) (7 / 16 : ℝ) (lt_of_lt_of_le hc1 h1) h2
  unfold affineInv at hle1 hle2
  norm_num at hle1 hle2
  unfold affineInv
  constructor <;> linarith


theorem piece5_bounds {t : ℝ} (h1 : (32 / 27 : ℝ) ≤ t) (h2 : t ≤ (74240 / 59049 : ℝ)) :
    (1907 / 9280 : ℝ) ≤ affineInv (3 / 16 : ℝ) (1336 / 59049 : ℝ) t
      ∧ affineInv (3 / 16 : ℝ) (1336 / 59049 : ℝ) t ≤ (7229 / 34992 : ℝ) := by
  have hc1 : (0:ℝ) < (32 / 27 : ℝ) := by norm_num
  have hle1 := affineInv_antitone_of_nonneg (by norm_num : (0:ℝ) ≤ (1336 / 59049 : ℝ)) (3 / 16 : ℝ) hc1 h1
  have hle2 := affineInv_antitone_of_nonneg (by norm_num : (0:ℝ) ≤ (1336 / 59049 : ℝ)) (3 / 16 : ℝ) (lt_of_lt_of_le hc1 h1) h2
  unfold affineInv at hle1 hle2
  norm_num at hle1 hle2
  unfold affineInv
  constructor <;> linarith


theorem piece6_bounds {t : ℝ} (h1 : (74240 / 59049 : ℝ) ≤ t) (h2 : t ≤ (3 / 2 : ℝ)) :
    (30307 / 157464 : ℝ) ≤ affineInv (1 / 8 : ℝ) (664 / 6561 : ℝ) t
      ∧ affineInv (1 / 8 : ℝ) (664 / 6561 : ℝ) t ≤ (1907 / 9280 : ℝ) := by
  have hc1 : (0:ℝ) < (74240 / 59049 : ℝ) := by norm_num
  have hle1 := affineInv_antitone_of_nonneg (by norm_num : (0:ℝ) ≤ (664 / 6561 : ℝ)) (1 / 8 : ℝ) hc1 h1
  have hle2 := affineInv_antitone_of_nonneg (by norm_num : (0:ℝ) ≤ (664 / 6561 : ℝ)) (1 / 8 : ℝ) (lt_of_lt_of_le hc1 h1) h2
  unfold affineInv at hle1 hle2
  norm_num at hle1 hle2
  unfold affineInv
  constructor <;> linarith


theorem join1_continuous :
    affineInv (1 / 8 : ℝ) (1328 / 19683 : ℝ) (256 / 243 : ℝ)
      = affineInv (1 / 4 : ℝ) (-1264 / 19683 : ℝ) (256 / 243 : ℝ) := by
  unfold affineInv
  norm_num


theorem join2_continuous :
    affineInv (1 / 4 : ℝ) (-1264 / 19683 : ℝ) (2432 / 2187 : ℝ)
      = affineInv (3 / 8 : ℝ) (-4000 / 19683 : ℝ) (2432 / 2187 : ℝ) := by
  unfold affineInv
  norm_num


theorem join3_continuous :
    affineInv (3 / 8 : ℝ) (-4000 / 19683 : ℝ) (66560 / 59049 : ℝ)
      = affineInv (7 / 16 : ℝ) (-16160 / 59049 : ℝ) (66560 / 59049 : ℝ) := by
  unfold affineInv
  norm_num


theorem join4_continuous :
    affineInv (7 / 16 : ℝ) (-16160 / 59049 : ℝ) (32 / 27 : ℝ)
      = affineInv (3 / 16 : ℝ) (1336 / 59049 : ℝ) (32 / 27 : ℝ) := by
  unfold affineInv
  norm_num


theorem join5_continuous :
    affineInv (3 / 16 : ℝ) (1336 / 59049 : ℝ) (74240 / 59049 : ℝ)
      = affineInv (1 / 8 : ℝ) (664 / 6561 : ℝ) (74240 / 59049 : ℝ) := by
  unfold affineInv
  norm_num


theorem qbPiece_bounds {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 3 / 2) :
    (245 / 1296 : ℝ) ≤ qbPiece t ∧ qbPiece t ≤ 7229 / 34992 := by
  unfold qbPiece
  by_cases hc1 : t < 256 / 243
  · rw [if_pos hc1]
    have h := piece1_bounds h1 (le_of_lt hc1)
    constructor <;> linarith [h.1, h.2]
  · rw [if_neg hc1]
    by_cases hc2 : t < 2432 / 2187
    · rw [if_pos hc2]
      have h := piece2_bounds (le_of_not_gt hc1) (le_of_lt hc2)
      constructor <;> linarith [h.1, h.2]
    · rw [if_neg hc2]
      by_cases hc3 : t < 66560 / 59049
      · rw [if_pos hc3]
        have h := piece3_bounds (le_of_not_gt hc2) (le_of_lt hc3)
        constructor <;> linarith [h.1, h.2]
      · rw [if_neg hc3]
        by_cases hc4 : t < 32 / 27
        · rw [if_pos hc4]
          have h := piece4_bounds (le_of_not_gt hc3) (le_of_lt hc4)
          constructor <;> linarith [h.1, h.2]
        · rw [if_neg hc4]
          by_cases hc5 : t < 74240 / 59049
          · rw [if_pos hc5]
            have h := piece5_bounds (le_of_not_gt hc4) (le_of_lt hc5)
            constructor <;> linarith [h.1, h.2]
          · rw [if_neg hc5]
            have h := piece6_bounds (le_of_not_gt hc5) h2
            constructor <;> linarith [h.1, h.2]

theorem qbPiece_at_min_join :
    qbPiece (256 / 243) = 245 / 1296 := by
  unfold qbPiece affineInv
  norm_num

theorem qbPiece_at_max_join :
    qbPiece (32 / 27) = 7229 / 34992 := by
  unfold qbPiece affineInv
  norm_num

theorem qbPiece_one :
    qbPiece 1 = 30307 / 157464 := by
  unfold qbPiece affineInv
  norm_num

theorem qbPiece_three_halves :
    qbPiece (3 / 2) = 30307 / 157464 := by
  unfold qbPiece affineInv
  norm_num

end CollatzConjecture.QBMeasurePieces
