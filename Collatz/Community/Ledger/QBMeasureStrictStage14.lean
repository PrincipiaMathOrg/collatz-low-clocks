import Collatz.Community.Ledger.QBMeasureTableStage13

/- [lean-e] Q(B) stage 14 (draft, do-not-submit until stage 13
lands): strict interior comparisons for the explicit 6-piece qbM
near its minimum join 256/243 and maximum join 32/27, from the
per-piece strict monotonicity of stage 12 and the join values of
stages 8/9/13. The M = qbM identification is NOT established here
and remains an explicit hypothesis for the consumer. Window
enumeration and Collatz dynamics are NOT established.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_lt_qbM_one_of_mem_piece1 {θ : ℝ}
    (h1 : (1 : ℝ) < θ) (h2 : θ ≤ 256 / 243) :
    qbM θ < qbM 1 := by
  rw [qbM_eq_piece1 h2, qbM_one]
  have h := qbM_piece1_strictAntiOn
    (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨h1.le, h2⟩) h1
  simpa using h

theorem qbM_gt_min_of_mem_piece1 {θ : ℝ}
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ < 256 / 243) :
    245 / 1296 < qbM θ := by
  rw [qbM_eq_piece1 h2.le, ← qbM_at_min_join,
    qbM_eq_piece1 le_rfl]
  exact qbM_piece1_strictAntiOn
    (Set.mem_Icc.mpr ⟨h1, h2.le⟩)
    (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) h2

theorem qbM_lt_max_of_mem_piece4 {θ : ℝ}
    (h1 : 66560 / 59049 < θ) (h2 : θ < 32 / 27) :
    qbM θ < 7229 / 34992 := by
  rw [qbM_eq_piece4 h1 h2.le, ← qbM_at_max_join,
    qbM_eq_piece4 (by norm_num) le_rfl]
  exact qbM_piece4_strictMonoOn
    (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩)
    (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) h2

theorem qbM_lt_max_of_mem_piece5 {θ : ℝ}
    (h1 : 32 / 27 < θ) (h2 : θ ≤ 74240 / 59049) :
    qbM θ < 7229 / 34992 := by
  rw [qbM_eq_piece5 h1 h2]
  have h := qbM_piece5_strictAntiOn
    (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨h1.le, h2⟩) h1
  have hval : (3 : ℝ) / 16 + 1336 / (59049 * (32 / 27)) =
      7229 / 34992 := by norm_num
  dsimp only at h
  rw [hval] at h
  exact h

end CollatzConjecture.QBMeasure
