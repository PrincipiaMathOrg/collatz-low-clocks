import Mathlib

/-!
[lean-g] BACKUP do-not-submit until lean-4ca71d1d7180 taken. TopMerge full classes batch1 (28 classes, single-leaf forcing). Gamma NOT established.
-/

namespace CollatzConjecture.TopMergeBatch1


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




theorem forcing_32 {bd : ℤ} (hcong : bd ≡ 61 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 61) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 61) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 61) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 61) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_32 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_48 {bd : ℤ} (hcong : bd ≡ 87 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 87) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 87) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 87) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 87) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_48 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_56 {bd : ℤ} (hcong : bd ≡ 59 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 4 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 59) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 59) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 59) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 59) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_56 : (1797 : ℤ) = 1797 ∧ (57 : ℤ) = 57 ∧ (432 : ℤ) = 4 * 108 := by norm_num

theorem forcing_80 {bd : ℤ} (hcong : bd ≡ 81 [ZMOD (2 : ℤ) ^ 7]) :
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
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 81) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 81) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 81) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 81) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 81) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 81) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 10701) (b := 171) (c := 81) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13005) (b := 207) (c := 81) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 110133) (b := 1755) (c := 81) (v := 5) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 123957) (b := 1971) (c := 81) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_80 : (1157085 : ℤ) = 1157085 ∧ (18387 : ℤ) = 18387 ∧ (629856 : ℤ) = 4 * 157464 := by norm_num

theorem forcing_96 {bd : ℤ} (hcong : bd ≡ 55 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 2 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 55) (v := 2) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 55) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 55) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 55) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_96 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (12 : ℤ) = 1 * 12 := by norm_num

theorem forcing_144 {bd : ℤ} (hcong : bd ≡ 69 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 3 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 69) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 69) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 69) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 69) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 69) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 69) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_144 : (13005 : ℤ) = 13005 ∧ (207 : ℤ) = 207 ∧ (1944 : ℤ) = 4 * 486 := by norm_num

theorem forcing_160 {bd : ℤ} (hcong : bd ≡ 49 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 49) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 49) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 49) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 49) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_160 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_176 {bd : ℤ} (hcong : bd ≡ 63 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 63) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 63) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 63) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 63) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_176 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_188 {bd : ℤ} (hcong : bd ≡ 251 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 6 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 4 ∣ 269 * bd + 17 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 269 * bd + 17) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 251) (v := 6) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 251) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 251) (v := 3) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 269) (b := 17) (c := 251) (v := 4) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_188 : (3189 : ℤ) = 3189 ∧ (201 : ℤ) = 201 ∧ (1728 : ℤ) = 4 * 432 := by norm_num

theorem forcing_208 {bd : ℤ} (hcong : bd ≡ 57 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 2 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21)
    ∧ ((2 : ℤ) ^ 4 ∣ 10701 * bd + 171 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 10701 * bd + 171)
    ∧ ((2 : ℤ) ^ 2 ∣ 13005 * bd + 207 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 13005 * bd + 207) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 57) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 57) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 57) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 57) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 57) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 57) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 10701) (b := 171) (c := 57) (v := 4) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13005) (b := 207) (c := 57) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_208 : (123957 : ℤ) = 123957 ∧ (1971 : ℤ) = 1971 ∧ (34992 : ℤ) = 4 * 8748 := by norm_num

theorem forcing_248 {bd : ℤ} (hcong : bd ≡ 243 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 3 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 5 ∣ 1029 * bd + 33 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 1029 * bd + 33)
    ∧ ((2 : ℤ) ^ 3 ∣ 1797 * bd + 57 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 1797 * bd + 57) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 243) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 243) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 243) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 243) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1029) (b := 33) (c := 243) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1797) (b := 57) (c := 243) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_248 : (18477 : ℤ) = 18477 ∧ (585 : ℤ) = 585 ∧ (7776 : ℤ) = 4 * 1944 := by norm_num

theorem forcing_288 {bd : ℤ} (hcong : bd ≡ 37 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 37) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 37) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 37) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 37) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_288 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_304 {bd : ℤ} (hcong : bd ≡ 39 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 39) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 39) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 39) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 39) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_304 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_312 {bd : ℤ} (hcong : bd ≡ 219 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 4 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 219) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 219) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 219) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 219) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_312 : (1797 : ℤ) = 1797 ∧ (57 : ℤ) = 57 ∧ (432 : ℤ) = 4 * 108 := by norm_num

theorem forcing_352 {bd : ℤ} (hcong : bd ≡ 31 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 2 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 31) (v := 2) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 31) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 31) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 31) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_352 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (12 : ℤ) = 1 * 12 := by norm_num

theorem forcing_400 {bd : ℤ} (hcong : bd ≡ 21 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 3 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 21) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 21) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 21) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 21) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 21) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 21) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_400 : (13005 : ℤ) = 13005 ∧ (207 : ℤ) = 207 ∧ (1944 : ℤ) = 4 * 486 := by norm_num

theorem forcing_416 {bd : ℤ} (hcong : bd ≡ 25 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 25) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 25) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 25) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 25) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_416 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_432 {bd : ℤ} (hcong : bd ≡ 15 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 15) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 15) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 15) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 15) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_432 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_480 {bd : ℤ} (hcong : bd ≡ 19 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 3 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 5 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 19) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 19) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 19) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 19) (v := 5) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_480 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (24 : ℤ) = 1 * 24 := by norm_num

theorem forcing_544 {bd : ℤ} (hcong : bd ≡ 13 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 13) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 13) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 13) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 13) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_544 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_560 {bd : ℤ} (hcong : bd ≡ 119 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 119) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 119) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 119) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 119) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_560 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_568 {bd : ℤ} (hcong : bd ≡ 123 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 4 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 123) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 123) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 123) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 123) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_568 : (1797 : ℤ) = 1797 ∧ (57 : ℤ) = 57 ∧ (432 : ℤ) = 4 * 108 := by norm_num

theorem forcing_572 {bd : ℤ} (hcong : bd ≡ 475 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 5 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 4 ∣ 269 * bd + 17 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 269 * bd + 17)
    ∧ ((2 : ℤ) ^ 7 ∣ 1653 * bd + 105 ∧ ¬ (2 : ℤ) ^ (7 + 1) ∣ 1653 * bd + 105)
    ∧ ((2 : ℤ) ^ 5 ∣ 3189 * bd + 201 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 3189 * bd + 201) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 475) (v := 5) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 475) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 475) (v := 3) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 269) (b := 17) (c := 475) (v := 4) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1653) (b := 105) (c := 475) (v := 7) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 3189) (b := 201) (c := 475) (v := 5) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_572 : (33309 : ℤ) = 33309 ∧ (2097 : ℤ) = 2097 ∧ (31104 : ℤ) = 4 * 7776 := by norm_num

theorem forcing_600 {bd : ℤ} (hcong : bd ≡ 239 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 2 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 6 ∣ 645 * bd + 21 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 645 * bd + 21)
    ∧ ((2 : ℤ) ^ 4 ∣ 2181 * bd + 69 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 2181 * bd + 69) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 239) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 239) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 239) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 239) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 645) (b := 21) (c := 239) (v := 6) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 2181) (b := 69) (c := 239) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_600 : (24237 : ℤ) = 24237 ∧ (765 : ℤ) = 765 ∧ (15552 : ℤ) = 4 * 3888 := by norm_num

theorem forcing_608 {bd : ℤ} (hcong : bd ≡ 7 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 2 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 7) (v := 2) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 7) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 7) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 7) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_608 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (12 : ℤ) = 1 * 12 := by norm_num

theorem forcing_656 {bd : ℤ} (hcong : bd ≡ 101 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 3 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 101) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 101) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 101) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 101) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 101) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 101) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_656 : (13005 : ℤ) = 13005 ∧ (207 : ℤ) = 207 ∧ (1944 : ℤ) = 4 * 486 := by norm_num

theorem forcing_672 {bd : ℤ} (hcong : bd ≡ 1 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 1) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 1) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 1) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 1) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_672 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_688 {bd : ℤ} (hcong : bd ≡ 95 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 95) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 95) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 95) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 95) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_688 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

end CollatzConjecture.TopMergeBatch1
