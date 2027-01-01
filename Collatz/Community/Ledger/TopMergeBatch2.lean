import Mathlib

/-!
[lean-g] BACKUP do-not-submit until lean-4ca71d1d7180 taken. TopMerge full classes batch2 (28 classes, single-leaf forcing). Gamma NOT established.
-/

namespace CollatzConjecture.TopMergeBatch2


/-- v2-forcing from a congruence (divisibility form). -/
theorem v2_forcing_of_congr {a b bd c : ℤ} {v T : ℕ}
    (hdvd : (2 : ℤ) ^ v ∣ a * c + b)
    (hnot : ¬ (2 : ℤ) ^ (v + 1) ∣ a * c + b)
    (hcong : bd ≡ c [ZMOD (2 : ℤ) ^ T])
    (hscale : (2 : ℤ) ^ (v + 1) ∣ a * (2 : ℤ) ^ T) :
    (2 : ℤ) ^ v ∣ a * bd + b ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ a * bd + b := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hcong
  have hpert : (2 : ℤ) ^ (v + 1) ∣ a * (bd - c) := by
    have hdiff : bd - c = -((2 : ℤ) ^ T * u) := by linarith [hu]
    rw [hdiff]
    have he : a * -((2 : ℤ) ^ T * u) = -((a * (2 : ℤ) ^ T) * u) := by ring
    rw [he]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hscale u)
  have hsum : a * bd + b = (a * c + b) + a * (bd - c) := by ring
  have hv1 : (2 : ℤ) ^ v ∣ (2 : ℤ) ^ (v + 1) := ⟨2, pow_succ 2 v⟩
  constructor
  · rw [hsum]
    exact dvd_add hdvd (dvd_trans hv1 hpert)
  · intro h
    apply hnot
    have hd : (2 : ℤ) ^ (v + 1) ∣ (a * bd + b) - a * (bd - c) :=
      dvd_sub h hpert
    have heq : (a * bd + b) - a * (bd - c) = a * c + b := by ring
    rwa [heq] at hd




theorem forcing_700 {bd : ℤ} (hcong : bd ≡ 379 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 6 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 4 ∣ 269 * bd + 17 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 269 * bd + 17) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 379) (v := 6) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 379) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 379) (v := 3) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 269) (b := 17) (c := 379) (v := 4) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_700 : (3189 : ℤ) = 3189 ∧ (201 : ℤ) = 201 ∧ (1728 : ℤ) = 4 * 432 := by norm_num

theorem forcing_720 {bd : ℤ} (hcong : bd ≡ 89 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 2 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21)
    ∧ ((2 : ℤ) ^ 4 ∣ 10701 * bd + 171 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 10701 * bd + 171)
    ∧ ((2 : ℤ) ^ 2 ∣ 13005 * bd + 207 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 13005 * bd + 207) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 89) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 89) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 89) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 89) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 89) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 89) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 10701) (b := 171) (c := 89) (v := 4) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13005) (b := 207) (c := 89) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_720 : (123957 : ℤ) = 123957 ∧ (1971 : ℤ) = 1971 ∧ (34992 : ℤ) = 4 * 8748 := by norm_num

theorem forcing_736 {bd : ℤ} (hcong : bd ≡ 59 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 4 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 6 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 59) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 59) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 59) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 59) (v := 6) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_736 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (48 : ℤ) = 1 * 48 := by norm_num

theorem forcing_760 {bd : ℤ} (hcong : bd ≡ 51 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 3 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 5 ∣ 1029 * bd + 33 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 1029 * bd + 33)
    ∧ ((2 : ℤ) ^ 3 ∣ 1797 * bd + 57 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 1797 * bd + 57) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 51) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 51) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 51) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 51) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1029) (b := 33) (c := 51) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1797) (b := 57) (c := 51) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_760 : (18477 : ℤ) = 18477 ∧ (585 : ℤ) = 585 ∧ (7776 : ℤ) = 4 * 1944 := by norm_num

theorem forcing_800 {bd : ℤ} (hcong : bd ≡ 53 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 53) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 53) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 53) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 53) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_800 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_816 {bd : ℤ} (hcong : bd ≡ 71 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 71) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 71) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 71) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 71) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_816 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_824 {bd : ℤ} (hcong : bd ≡ 27 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 4 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 27) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 27) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 27) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 27) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_824 : (1797 : ℤ) = 1797 ∧ (57 : ℤ) = 57 ∧ (432 : ℤ) = 4 * 108 := by norm_num

theorem forcing_864 {bd : ℤ} (hcong : bd ≡ 47 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 2 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 47) (v := 2) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 47) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 47) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 47) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_864 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (12 : ℤ) = 1 * 12 := by norm_num

theorem forcing_888 {bd : ℤ} (hcong : bd ≡ 3 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 3 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 4 ∣ 1029 * bd + 33 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 1029 * bd + 33)
    ∧ ((2 : ℤ) ^ 3 ∣ 1797 * bd + 57 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 1797 * bd + 57)
    ∧ ((2 : ℤ) ^ 6 ∣ 13869 * bd + 441 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 13869 * bd + 441)
    ∧ ((2 : ℤ) ^ 4 ∣ 18477 * bd + 585 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 18477 * bd + 585) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 3) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 3) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 3) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 3) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1029) (b := 33) (c := 3) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1797) (b := 57) (c := 3) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13869) (b := 441) (c := 3) (v := 6) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 18477) (b := 585) (c := 3) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_888 : (180117 : ℤ) = 180117 ∧ (5697 : ℤ) = 5697 ∧ (139968 : ℤ) = 4 * 34992 := by norm_num

theorem forcing_912 {bd : ℤ} (hcong : bd ≡ 53 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 3 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 53) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 53) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 53) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 53) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 53) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 53) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_912 : (13005 : ℤ) = 13005 ∧ (207 : ℤ) = 207 ∧ (1944 : ℤ) = 4 * 486 := by norm_num

theorem forcing_928 {bd : ℤ} (hcong : bd ≡ 41 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 41) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 41) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 41) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 41) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_928 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_944 {bd : ℤ} (hcong : bd ≡ 47 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 47) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 47) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 47) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 47) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_944 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_992 {bd : ℤ} (hcong : bd ≡ 35 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 3 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 5 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 35) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 35) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 35) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 35) (v := 5) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_992 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (24 : ℤ) = 1 * 24 := by norm_num

theorem forcing_1056 {bd : ℤ} (hcong : bd ≡ 29 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 29) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 29) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 29) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 29) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1056 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_1072 {bd : ℤ} (hcong : bd ≡ 23 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 23) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 23) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 23) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 23) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1072 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_1080 {bd : ℤ} (hcong : bd ≡ 187 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 4 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 187) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 187) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 187) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 187) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1080 : (1797 : ℤ) = 1797 ∧ (57 : ℤ) = 57 ∧ (432 : ℤ) = 4 * 108 := by norm_num

theorem forcing_1104 {bd : ℤ} (hcong : bd ≡ 17 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 2 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21)
    ∧ ((2 : ℤ) ^ 3 ∣ 10701 * bd + 171 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 10701 * bd + 171)
    ∧ ((2 : ℤ) ^ 2 ∣ 13005 * bd + 207 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 13005 * bd + 207)
    ∧ ((2 : ℤ) ^ 5 ∣ 110133 * bd + 1755 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 110133 * bd + 1755)
    ∧ ((2 : ℤ) ^ 3 ∣ 123957 * bd + 1971 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 123957 * bd + 1971) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 17) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 17) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 17) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 17) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 17) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 17) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 10701) (b := 171) (c := 17) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13005) (b := 207) (c := 17) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 110133) (b := 1755) (c := 17) (v := 5) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 123957) (b := 1971) (c := 17) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1104 : (1157085 : ℤ) = 1157085 ∧ (18387 : ℤ) = 18387 ∧ (629856 : ℤ) = 4 * 157464 := by norm_num

theorem forcing_1120 {bd : ℤ} (hcong : bd ≡ 23 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 2 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 23) (v := 2) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 23) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 23) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 23) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1120 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (12 : ℤ) = 1 * 12 := by norm_num

theorem forcing_1168 {bd : ℤ} (hcong : bd ≡ 5 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 3 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 5) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 5) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 5) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 5) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 5) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 5) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1168 : (13005 : ℤ) = 13005 ∧ (207 : ℤ) = 207 ∧ (1944 : ℤ) = 4 * 486 := by norm_num

theorem forcing_1184 {bd : ℤ} (hcong : bd ≡ 17 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 17) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 17) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 17) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 17) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1184 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_1200 {bd : ℤ} (hcong : bd ≡ 127 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 127) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 127) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 127) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 127) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1200 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_1212 {bd : ℤ} (hcong : bd ≡ 507 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 6 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 4 ∣ 269 * bd + 17 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 269 * bd + 17) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 507) (v := 6) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 507) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 507) (v := 3) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 269) (b := 17) (c := 507) (v := 4) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1212 : (3189 : ℤ) = 3189 ∧ (201 : ℤ) = 201 ∧ (1728 : ℤ) = 4 * 432 := by norm_num

theorem forcing_1232 {bd : ℤ} (hcong : bd ≡ 121 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 2 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21)
    ∧ ((2 : ℤ) ^ 4 ∣ 10701 * bd + 171 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 10701 * bd + 171)
    ∧ ((2 : ℤ) ^ 2 ∣ 13005 * bd + 207 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 13005 * bd + 207) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 121) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 121) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 121) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 121) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 121) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 121) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 10701) (b := 171) (c := 121) (v := 4) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13005) (b := 207) (c := 121) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1232 : (123957 : ℤ) = 123957 ∧ (1971 : ℤ) = 1971 ∧ (34992 : ℤ) = 4 * 8748 := by norm_num

theorem forcing_1248 {bd : ℤ} (hcong : bd ≡ 11 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 5 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 7 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (7 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 11) (v := 5) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 11) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 11) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 11) (v := 7) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1248 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (96 : ℤ) = 1 * 96 := by norm_num

theorem forcing_1272 {bd : ℤ} (hcong : bd ≡ 115 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 3 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 5 ∣ 1029 * bd + 33 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 1029 * bd + 33)
    ∧ ((2 : ℤ) ^ 3 ∣ 1797 * bd + 57 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 1797 * bd + 57) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 115) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 115) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 115) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 115) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1029) (b := 33) (c := 115) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1797) (b := 57) (c := 115) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1272 : (18477 : ℤ) = 18477 ∧ (585 : ℤ) = 585 ∧ (7776 : ℤ) = 4 * 1944 := by norm_num

theorem forcing_1312 {bd : ℤ} (hcong : bd ≡ 5 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 5) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 5) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 5) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 5) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1312 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_1328 {bd : ℤ} (hcong : bd ≡ 103 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 103) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 103) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 103) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 103) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1328 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_1336 {bd : ℤ} (hcong : bd ≡ 91 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 4 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 91) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 91) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 91) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 91) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1336 : (1797 : ℤ) = 1797 ∧ (57 : ℤ) = 57 ∧ (432 : ℤ) = 4 * 108 := by norm_num

end CollatzConjecture.TopMergeBatch2
