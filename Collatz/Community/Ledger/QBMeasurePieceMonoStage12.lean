import Collatz.Community.Ledger.QBMeasureMonoStage11

/- [lean-e] Q(B) stage 12 (draft, do-not-submit until stage 11
lands): per-piece monotonicity of the explicit 6-piece qbM on its
six intervals (pieces 1, 5, 6 strictly antitone; pieces 2, 3, 4
strictly monotone; signs exact-verified from the coefficients),
for the M = qbM identification consumer (identification an
explicit hypothesis, NOT established here). Window enumeration
and Collatz dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem strictAntiOn_add_div_mul {A C K l u : ℝ} (hC : 0 < C)
    (hK : 0 < K) (hl : 0 < l) :
    StrictAntiOn (fun θ : ℝ => A + C / (K * θ)) (Set.Icc l u) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le hl hx.1
  have h : C / (K * y) < C / (K * x) :=
    div_lt_div_of_pos_left hC (mul_pos hK hx0)
      (mul_lt_mul_of_pos_left hxy hK)
  simp only
  linarith

theorem strictMonoOn_sub_div_mul {A C K l u : ℝ} (hC : 0 < C)
    (hK : 0 < K) (hl : 0 < l) :
    StrictMonoOn (fun θ : ℝ => A - C / (K * θ)) (Set.Icc l u) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le hl hx.1
  have h : C / (K * y) < C / (K * x) :=
    div_lt_div_of_pos_left hC (mul_pos hK hx0)
      (mul_lt_mul_of_pos_left hxy hK)
  simp only
  linarith

theorem qbM_piece1_strictAntiOn :
    StrictAntiOn (fun θ : ℝ => 1 / 8 + 1328 / (19683 * θ))
      (Set.Icc 1 (256 / 243)) :=
  strictAntiOn_add_div_mul (by norm_num) (by norm_num) (by norm_num)

theorem qbM_piece2_strictMonoOn :
    StrictMonoOn (fun θ : ℝ => 1 / 4 - 1264 / (19683 * θ))
      (Set.Icc (256 / 243) (2432 / 2187)) :=
  strictMonoOn_sub_div_mul (by norm_num) (by norm_num) (by norm_num)

theorem qbM_piece3_strictMonoOn :
    StrictMonoOn (fun θ : ℝ => 3 / 8 - 4000 / (19683 * θ))
      (Set.Icc (2432 / 2187) (66560 / 59049)) :=
  strictMonoOn_sub_div_mul (by norm_num) (by norm_num) (by norm_num)

theorem qbM_piece4_strictMonoOn :
    StrictMonoOn (fun θ : ℝ => 7 / 16 - 16160 / (59049 * θ))
      (Set.Icc (66560 / 59049) (32 / 27)) :=
  strictMonoOn_sub_div_mul (by norm_num) (by norm_num) (by norm_num)

theorem qbM_piece5_strictAntiOn :
    StrictAntiOn (fun θ : ℝ => 3 / 16 + 1336 / (59049 * θ))
      (Set.Icc (32 / 27) (74240 / 59049)) :=
  strictAntiOn_add_div_mul (by norm_num) (by norm_num) (by norm_num)

theorem qbM_piece6_strictAntiOn :
    StrictAntiOn (fun θ : ℝ => 1 / 8 + 664 / (6561 * θ))
      (Set.Icc (74240 / 59049) (3 / 2)) :=
  strictAntiOn_add_div_mul (by norm_num) (by norm_num) (by norm_num)

end CollatzConjecture.QBMeasure
