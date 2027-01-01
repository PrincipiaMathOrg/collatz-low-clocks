import Collatz.Community.Ledger.QBMeasureUniqueExtremesStage22

/- [lean-e] Q(B) stage 23: strict monotonicity of the explicit
6-piece qbM on each closed piece interval: strictly antitone on
pieces 1, 5, 6 and strictly monotone on pieces 2, 3, 4, from the
stage-10 piece formulas (left endpoints via the join values), plus
M wrappers. The M = qbM identification is NOT established here and
remains an explicit hypothesis for the consumer. Window enumeration
and Collatz dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure


theorem qbM_strictAntiOn_piece1 :
    StrictAntiOn qbM (Set.Icc (1 : ℝ) (256 / 243)) := by
  intro x hx y hy hxy
  have hxpos : (0 : ℝ) < x := by linarith [hx.1]
  have hypos : (0 : ℝ) < y := by linarith [hy.1, hxy]
  have hfx : qbM x = 1 / 8 + 1328 / (19683 * x) := qbM_eq_piece1 hx.2
  have hfy : qbM y = 1 / 8 + 1328 / (19683 * y) := qbM_eq_piece1 hy.2
  have hlt : 1328 / (19683 * y) < 1328 / (19683 * x) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by linarith [hxy])
  rw [hfx, hfy]
  linarith

theorem qbM_strictMonoOn_piece2 :
    StrictMonoOn qbM (Set.Icc (256 / 243 : ℝ) (2432 / 2187)) := by
  intro x hx y hy hxy
  have hxpos : (0 : ℝ) < x := by linarith [hx.1]
  have hypos : (0 : ℝ) < y := by linarith [hy.1, hxy]
  have hfx : qbM x = 1 / 4 - 1264 / (19683 * x) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [qbM_at_min_join]; norm_num
    · exact qbM_eq_piece2 hlt hx.2
  have hfy : qbM y = 1 / 4 - 1264 / (19683 * y) := qbM_eq_piece2 (lt_of_le_of_lt hx.1 hxy) hy.2
  have hlt : 1264 / (19683 * y) < 1264 / (19683 * x) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by linarith [hxy])
  rw [hfx, hfy]
  linarith

theorem qbM_strictMonoOn_piece3 :
    StrictMonoOn qbM (Set.Icc (2432 / 2187 : ℝ) (66560 / 59049)) := by
  intro x hx y hy hxy
  have hxpos : (0 : ℝ) < x := by linarith [hx.1]
  have hypos : (0 : ℝ) < y := by linarith [hy.1, hxy]
  have hfx : qbM x = 3 / 8 - 4000 / (19683 * x) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [qbM_at_join2]; norm_num
    · exact qbM_eq_piece3 hlt hx.2
  have hfy : qbM y = 3 / 8 - 4000 / (19683 * y) := qbM_eq_piece3 (lt_of_le_of_lt hx.1 hxy) hy.2
  have hlt : 4000 / (19683 * y) < 4000 / (19683 * x) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by linarith [hxy])
  rw [hfx, hfy]
  linarith

theorem qbM_strictMonoOn_piece4 :
    StrictMonoOn qbM (Set.Icc (66560 / 59049 : ℝ) (32 / 27)) := by
  intro x hx y hy hxy
  have hxpos : (0 : ℝ) < x := by linarith [hx.1]
  have hypos : (0 : ℝ) < y := by linarith [hy.1, hxy]
  have hfx : qbM x = 7 / 16 - 16160 / (59049 * x) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [qbM_at_join3]; norm_num
    · exact qbM_eq_piece4 hlt hx.2
  have hfy : qbM y = 7 / 16 - 16160 / (59049 * y) := qbM_eq_piece4 (lt_of_le_of_lt hx.1 hxy) hy.2
  have hlt : 16160 / (59049 * y) < 16160 / (59049 * x) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by linarith [hxy])
  rw [hfx, hfy]
  linarith

theorem qbM_strictAntiOn_piece5 :
    StrictAntiOn qbM (Set.Icc (32 / 27 : ℝ) (74240 / 59049)) := by
  intro x hx y hy hxy
  have hxpos : (0 : ℝ) < x := by linarith [hx.1]
  have hypos : (0 : ℝ) < y := by linarith [hy.1, hxy]
  have hfx : qbM x = 3 / 16 + 1336 / (59049 * x) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [qbM_at_max_join]; norm_num
    · exact qbM_eq_piece5 hlt hx.2
  have hfy : qbM y = 3 / 16 + 1336 / (59049 * y) := qbM_eq_piece5 (lt_of_le_of_lt hx.1 hxy) hy.2
  have hlt : 1336 / (59049 * y) < 1336 / (59049 * x) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by linarith [hxy])
  rw [hfx, hfy]
  linarith

theorem qbM_strictAntiOn_piece6 :
    StrictAntiOn qbM (Set.Icc (74240 / 59049 : ℝ) (3 / 2)) := by
  intro x hx y hy hxy
  have hxpos : (0 : ℝ) < x := by linarith [hx.1]
  have hypos : (0 : ℝ) < y := by linarith [hy.1, hxy]
  have hfx : qbM x = 1 / 8 + 664 / (6561 * x) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [qbM_at_join5]; norm_num
    · exact qbM_eq_piece6 hlt
  have hfy : qbM y = 1 / 8 + 664 / (6561 * y) := qbM_eq_piece6 (lt_of_le_of_lt hx.1 hxy)
  have hlt : 664 / (6561 * y) < 664 / (6561 * x) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by linarith [hxy])
  rw [hfx, hfy]
  linarith

theorem M_strictAntiOn_piece1_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    StrictAntiOn M (Set.Icc (1 : ℝ) (256 / 243)) := by
  intro x hx y hy hxy
  rw [hM x (by linarith [hx.1]) (by linarith [hx.2]),
    hM y (by linarith [hy.1]) (by linarith [hy.2])]
  exact qbM_strictAntiOn_piece1 hx hy hxy

theorem M_strictMonoOn_piece2_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    StrictMonoOn M (Set.Icc (256 / 243 : ℝ) (2432 / 2187)) := by
  intro x hx y hy hxy
  rw [hM x (by linarith [hx.1]) (by linarith [hx.2]),
    hM y (by linarith [hy.1]) (by linarith [hy.2])]
  exact qbM_strictMonoOn_piece2 hx hy hxy

theorem M_strictMonoOn_piece3_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    StrictMonoOn M (Set.Icc (2432 / 2187 : ℝ) (66560 / 59049)) := by
  intro x hx y hy hxy
  rw [hM x (by linarith [hx.1]) (by linarith [hx.2]),
    hM y (by linarith [hy.1]) (by linarith [hy.2])]
  exact qbM_strictMonoOn_piece3 hx hy hxy

theorem M_strictMonoOn_piece4_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    StrictMonoOn M (Set.Icc (66560 / 59049 : ℝ) (32 / 27)) := by
  intro x hx y hy hxy
  rw [hM x (by linarith [hx.1]) (by linarith [hx.2]),
    hM y (by linarith [hy.1]) (by linarith [hy.2])]
  exact qbM_strictMonoOn_piece4 hx hy hxy

theorem M_strictAntiOn_piece5_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    StrictAntiOn M (Set.Icc (32 / 27 : ℝ) (74240 / 59049)) := by
  intro x hx y hy hxy
  rw [hM x (by linarith [hx.1]) (by linarith [hx.2]),
    hM y (by linarith [hy.1]) (by linarith [hy.2])]
  exact qbM_strictAntiOn_piece5 hx hy hxy

theorem M_strictAntiOn_piece6_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    StrictAntiOn M (Set.Icc (74240 / 59049 : ℝ) (3 / 2)) := by
  intro x hx y hy hxy
  rw [hM x (by linarith [hx.1]) (by linarith [hx.2]),
    hM y (by linarith [hy.1]) (by linarith [hy.2])]
  exact qbM_strictAntiOn_piece6 hx hy hxy

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_strictAntiOn_piece1
#print axioms CollatzConjecture.QBMeasure.M_strictAntiOn_piece1_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.qbM_strictMonoOn_piece2
#print axioms CollatzConjecture.QBMeasure.M_strictMonoOn_piece2_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.qbM_strictMonoOn_piece3
#print axioms CollatzConjecture.QBMeasure.M_strictMonoOn_piece3_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.qbM_strictMonoOn_piece4
#print axioms CollatzConjecture.QBMeasure.M_strictMonoOn_piece4_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.qbM_strictAntiOn_piece5
#print axioms CollatzConjecture.QBMeasure.M_strictAntiOn_piece5_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.qbM_strictAntiOn_piece6
#print axioms CollatzConjecture.QBMeasure.M_strictAntiOn_piece6_of_eq_qbM
