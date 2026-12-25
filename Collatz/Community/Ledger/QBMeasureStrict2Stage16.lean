import Collatz.Community.Ledger.QBMeasureStrictMStage15

/- [lean-e] Q(B) stage 16 (draft, do-not-submit until stage 15
lands): strict interior comparisons for the remaining pieces 2, 3
and 6 of the explicit 6-piece qbM, completing stage 14 (pieces 1,
4, 5): interior values lie strictly between the join values at the
piece endpoints. The M = qbM identification is NOT established
here and remains an explicit hypothesis for the consumer. Window
enumeration and Collatz dynamics are NOT established.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_mem_piece2_strict {θ : ℝ}
    (h1 : 256 / 243 < θ) (h2 : θ < 2432 / 2187) :
    245 / 1296 < qbM θ ∧ qbM θ < 263 / 1368 := by
  constructor
  · rw [qbM_eq_piece2 h1 h2.le, ← qbM_at_min_join,
      qbM_eq_piece1 (by norm_num)]
    have h := qbM_piece2_strictMonoOn
      (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
      (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩) h1
    have hval : (1 : ℝ) / 8 + 1328 / (19683 * (256 / 243)) =
        1 / 4 - 1264 / (19683 * (256 / 243)) := by norm_num
    rwa [hval]
  · rw [qbM_eq_piece2 h1 h2.le, ← qbM_at_join2,
      qbM_eq_piece2 (by norm_num) le_rfl]
    exact qbM_piece2_strictMonoOn
      (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩)
      (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) h2

theorem qbM_mem_piece3_strict {θ : ℝ}
    (h1 : 2432 / 2187 < θ) (h2 : θ < 66560 / 59049) :
    263 / 1368 < qbM θ ∧ qbM θ < 81 / 416 := by
  constructor
  · rw [qbM_eq_piece3 h1 h2.le, ← qbM_at_join2,
      qbM_eq_piece2 (by norm_num) le_rfl]
    have h := qbM_piece3_strictMonoOn
      (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
      (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩) h1
    have hval : (1 : ℝ) / 4 - 1264 / (19683 * (2432 / 2187)) =
        3 / 8 - 4000 / (19683 * (2432 / 2187)) := by norm_num
    rwa [hval]
  · rw [qbM_eq_piece3 h1 h2.le, ← qbM_at_join3,
      qbM_eq_piece3 (by norm_num) le_rfl]
    exact qbM_piece3_strictMonoOn
      (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩)
      (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) h2

theorem qbM_mem_piece6_strict {θ : ℝ}
    (h1 : 74240 / 59049 < θ) (h2 : θ < 3 / 2) :
    1 / 8 + 1328 / 19683 < qbM θ ∧ qbM θ < 1907 / 9280 := by
  constructor
  · rw [qbM_eq_piece6 h1, ← qbM_three_half,
      qbM_eq_piece6 (by norm_num)]
    exact qbM_piece6_strictAntiOn
      (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩)
      (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) h2
  · rw [qbM_eq_piece6 h1, ← qbM_at_join5,
      qbM_eq_piece5 (by norm_num) le_rfl]
    have h := qbM_piece6_strictAntiOn
      (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
      (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩) h1
    have hval : (3 : ℝ) / 16 + 1336 / (59049 * (74240 / 59049)) =
        1 / 8 + 664 / (6561 * (74240 / 59049)) := by norm_num
    rwa [hval]

end CollatzConjecture.QBMeasure
