import Collatz.Community.Ledger.QBMeasureGlobalMinStage20

/- [lean-e] Q(B) stage 21: global strict maximum of the explicit
6-piece qbM on [1, 3/2] at the join 32/27, assembling the per-piece
strict comparisons of stages 14/16 with endpoint values at the
remaining joins, and the combined strict interior bounds away from
both extreme joins (with stage 20). The M = qbM identification is
NOT established here and remains an explicit hypothesis for the
consumer. Window enumeration and Collatz dynamics are NOT
established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_lt_max_of_ne {θ : ℝ}
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) (hne : θ ≠ 32 / 27) :
    qbM θ < 7229 / 34992 := by
  by_cases hle : θ ≤ (256 / 243)
  · by_cases hθ : θ = 1
    · rw [hθ, qbM_one]; norm_num
    · have h1lt : (1 : ℝ) < θ :=
        lt_of_le_of_ne h1 (fun h => hθ h.symm)
      have h := qbM_lt_qbM_one_of_mem_piece1 h1lt hle
      rw [qbM_one] at h
      norm_num at h ⊢; linarith
  · have hgt : (256 / 243) < θ := lt_of_not_ge hle
    by_cases hle : θ ≤ (2432 / 2187)
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, qbM_at_join2]; norm_num
      · have h := (qbM_mem_piece2_strict hgt hlt).2
        norm_num at h ⊢; linarith
    · have hgt2 : (2432 / 2187) < θ := lt_of_not_ge hle
      by_cases hle : θ ≤ (66560 / 59049)
      · rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, qbM_at_join3]; norm_num
        · have h := (qbM_mem_piece3_strict hgt2 hlt).2
          norm_num at h ⊢; linarith
      · have hgt3 : (66560 / 59049) < θ := lt_of_not_ge hle
        rcases lt_trichotomy θ (32 / 27) with h | h | h
        · exact qbM_lt_max_of_mem_piece4 hgt3 h
        · exact absurd h hne
        · by_cases hle : θ ≤ (74240 / 59049)
          · exact qbM_lt_max_of_mem_piece5 h hle
          · have hgt4 : (74240 / 59049) < θ := lt_of_not_ge hle
            rcases eq_or_lt_of_le h2 with heq | hlt
            · rw [heq, qbM_three_half]; norm_num
            · have h := (qbM_mem_piece6_strict hgt4 hlt).2
              norm_num at h ⊢; linarith

theorem M_lt_max_of_ne_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2)
    (hne : θ ≠ 32 / 27) :
    M θ < 7229 / 34992 := by
  rw [hM θ h1 h2]
  exact qbM_lt_max_of_ne h1 h2 hne

theorem qbM_strict_mem_of_ne_min_max {θ : ℝ}
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2)
    (hne1 : θ ≠ 256 / 243) (hne2 : θ ≠ 32 / 27) :
    245 / 1296 < qbM θ ∧ qbM θ < 7229 / 34992 :=
  ⟨qbM_gt_min_of_ne h1 h2 hne1, qbM_lt_max_of_ne h1 h2 hne2⟩

theorem M_strict_mem_of_ne_min_max_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2)
    (hne1 : θ ≠ 256 / 243) (hne2 : θ ≠ 32 / 27) :
    245 / 1296 < M θ ∧ M θ < 7229 / 34992 := by
  rw [hM θ h1 h2]
  exact qbM_strict_mem_of_ne_min_max h1 h2 hne1 hne2

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_lt_max_of_ne
#print axioms CollatzConjecture.QBMeasure.M_lt_max_of_ne_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.qbM_strict_mem_of_ne_min_max
#print axioms CollatzConjecture.QBMeasure.M_strict_mem_of_ne_min_max_of_eq_qbM
