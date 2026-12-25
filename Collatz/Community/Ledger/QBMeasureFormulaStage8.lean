import Collatz.Community.Ledger.QBMeasureBoundsStage7

/- [lean-e] Q(B) stage 8 (draft, do-not-submit until EpisodeStart
chain frees the lane slot): the explicit 6-piece formula qbM from
the thinking-e enumeration table (audit script
verify_thinking_e_qb_measure_enumeration.py, exact PASS), defined
here as a concrete function, with its endpoint values, join
continuity values, M(1) = M(3/2), and the global bounds
245/1296 <= qbM theta <= 7229/34992 on [1, 3/2]. That the limit
measure M(theta) equals qbM (window enumeration / identification)
is NOT established here and remains an explicit hypothesis for the
consumer. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

noncomputable def qbM (θ : ℝ) : ℝ :=
  if θ ≤ 256 / 243 then 1 / 8 + 1328 / (19683 * θ)
  else if θ ≤ 2432 / 2187 then 1 / 4 - 1264 / (19683 * θ)
  else if θ ≤ 66560 / 59049 then 3 / 8 - 4000 / (19683 * θ)
  else if θ ≤ 32 / 27 then 7 / 16 - 16160 / (59049 * θ)
  else if θ ≤ 74240 / 59049 then 3 / 16 + 1336 / (59049 * θ)
  else 1 / 8 + 664 / (6561 * θ)

theorem piece_mem {A B l u θ c d : ℝ} (hl : 0 < l)
    (hθl : l ≤ θ) (hθu : θ ≤ u)
    (h1 : c ≤ A + B / l) (h2 : c ≤ A + B / u)
    (h3 : A + B / l ≤ d) (h4 : A + B / u ≤ d) :
    c ≤ A + B / θ ∧ A + B / θ ≤ d := by
  have hθ : 0 < θ := lt_of_lt_of_le hl hθl
  have hu : 0 < u := lt_of_lt_of_le hθ hθu
  have hy1 : 1 / u ≤ 1 / θ := one_div_le_one_div_of_le hθ hθu
  have hy2 : 1 / θ ≤ 1 / l := one_div_le_one_div_of_le hl hθl
  have eθ : B / θ = B * (1 / θ) := by ring
  have el : B / l = B * (1 / l) := by ring
  have eu : B / u = B * (1 / u) := by ring
  rw [eθ] at *
  rw [el] at h1 h3
  rw [eu] at h2 h4
  rcases le_total 0 B with hB | hB
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hy1 hB,
      mul_le_mul_of_nonneg_left hy2 hB]
  · constructor <;> nlinarith [mul_le_mul_of_nonpos_left hy1 hB,
      mul_le_mul_of_nonpos_left hy2 hB]

theorem qbM_mem {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) :
    245 / 1296 ≤ qbM θ ∧ qbM θ ≤ 7229 / 34992 := by
  unfold qbM
  split_ifs with h3 h4 h5 h6 h7
  · have := piece_mem (A := 1 / 8) (B := 1328 / 19683) (l := 1)
      (u := 256 / 243) (θ := θ) (c := 245 / 1296) (d := 7229 / 34992)
      (by norm_num) h1 h3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    convert this using 2 <;> ring
  · have := piece_mem (A := 1 / 4) (B := -1264 / 19683)
      (l := 256 / 243) (u := 2432 / 2187) (θ := θ) (c := 245 / 1296)
      (d := 7229 / 34992) (by norm_num) (le_of_not_ge h3) h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert this using 2 <;> ring
  · have := piece_mem (A := 3 / 8) (B := -4000 / 19683)
      (l := 2432 / 2187) (u := 66560 / 59049) (θ := θ) (c := 245 / 1296)
      (d := 7229 / 34992) (by norm_num) (le_of_not_ge h4) h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert this using 2 <;> ring
  · have := piece_mem (A := 7 / 16) (B := -16160 / 59049)
      (l := 66560 / 59049) (u := 32 / 27) (θ := θ) (c := 245 / 1296)
      (d := 7229 / 34992) (by norm_num) (le_of_not_ge h5) h6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert this using 2 <;> ring
  · have := piece_mem (A := 3 / 16) (B := 1336 / 59049)
      (l := 32 / 27) (u := 74240 / 59049) (θ := θ) (c := 245 / 1296)
      (d := 7229 / 34992) (by norm_num) (le_of_not_ge h6) h7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert this using 2 <;> ring
  · have := piece_mem (A := 1 / 8) (B := 664 / 6561)
      (l := 74240 / 59049) (u := 3 / 2) (θ := θ) (c := 245 / 1296)
      (d := 7229 / 34992) (by norm_num) (le_of_not_ge h7) h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert this using 2 <;> ring

theorem qbM_one : qbM 1 = 1 / 8 + 1328 / 19683 := by
  unfold qbM; norm_num

theorem qbM_three_half : qbM (3 / 2) = 1 / 8 + 1328 / 19683 := by
  unfold qbM; norm_num

theorem qbM_at_min_join : qbM (256 / 243) = 245 / 1296 := by
  unfold qbM; norm_num

theorem qbM_at_max_join : qbM (32 / 27) = 7229 / 34992 := by
  unfold qbM; norm_num

end CollatzConjecture.QBMeasure
