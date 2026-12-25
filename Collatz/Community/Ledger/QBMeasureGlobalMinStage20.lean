import Collatz.Community.Ledger.QBMeasureStrictTableMStage19

/- [lean-e] Q(B) stage 20 (draft, do-not-submit until stage 19
lands): global strict minimum of the explicit 6-piece qbM on
[1, 3/2] at the join 256/243, assembling the per-piece strict
comparisons of stages 14/16 with endpoint values at the remaining
joins. The M = qbM identification is NOT established here and
remains an explicit hypothesis for the consumer. Window
enumeration and Collatz dynamics are NOT established.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_gt_min_of_ne {θ : ℝ}
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) (hne : θ ≠ 256 / 243) :
    245 / 1296 < qbM θ := by
  rcases lt_trichotomy θ (256 / 243) with h | h | h
  · exact qbM_gt_min_of_mem_piece1 h1 h
  · exact absurd h hne
  · by_cases hle : θ ≤ (2432 / 2187)
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, qbM_at_join2]; norm_num
      · exact (qbM_mem_piece2_strict h hlt).1
    · have hgt : (2432 / 2187) < θ := lt_of_not_ge hle
      by_cases hle : θ ≤ (66560 / 59049)
      · rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, qbM_at_join3]; norm_num
        · have := (qbM_mem_piece3_strict hgt hlt).1
          norm_num at this ⊢; linarith
      · have hgt2 : (66560 / 59049) < θ := lt_of_not_ge hle
        by_cases hle : θ ≤ (32 / 27)
        · have hgt4 : (81 : ℝ) / 416 < qbM θ := by
            rw [qbM_eq_piece4 hgt2 hle, ← qbM_at_join3,
              qbM_eq_piece3 (by norm_num) le_rfl]
            have hmono := qbM_piece4_strictMonoOn
              (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
              (Set.mem_Icc.mpr ⟨hgt2.le, hle⟩) hgt2
            have hval : (3 : ℝ) / 8 -
                4000 / (19683 * (66560 / 59049)) =
                7 / 16 - 16160 / (59049 * (66560 / 59049)) := by
              norm_num
            rwa [hval]
          norm_num at hgt4 ⊢; linarith
        · have hgt3 : (32 / 27) < θ := lt_of_not_ge hle
          by_cases hle : θ ≤ (74240 / 59049)
          · rcases eq_or_lt_of_le hle with heq | hlt
            · rw [heq, qbM_at_join5]; norm_num
            · have hgt5 : (1907 : ℝ) / 9280 < qbM θ := by
                rw [qbM_eq_piece5 hgt3 hle, ← qbM_at_join5,
                  qbM_eq_piece5 (by norm_num) le_rfl]
                exact qbM_piece5_strictAntiOn
                  (Set.mem_Icc.mpr ⟨hgt3.le, hle⟩)
                  (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) hlt
              norm_num at hgt5 ⊢; linarith
          · have hgt4 : (74240 / 59049) < θ := lt_of_not_ge hle
            rcases eq_or_lt_of_le h2 with heq | hlt
            · rw [heq, qbM_three_half]; norm_num
            · have := (qbM_mem_piece6_strict hgt4 hlt).1
              norm_num at this ⊢; linarith

theorem M_gt_min_of_ne_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2)
    (hne : θ ≠ 256 / 243) :
    245 / 1296 < M θ := by
  rw [hM θ h1 h2]
  exact qbM_gt_min_of_ne h1 h2 hne

end CollatzConjecture.QBMeasure
