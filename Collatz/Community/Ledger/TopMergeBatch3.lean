import Mathlib

/-!
[lean-g] BACKUP do-not-submit until lean-4ca71d1d7180 taken. TopMerge full classes batch3 (27 classes, single-leaf forcing). Gamma NOT established.
-/

namespace CollatzConjecture.TopMergeBatch3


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




theorem forcing_1376 {bd : ℤ} (hcong : bd ≡ 63 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 2 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 63) (v := 2) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 63) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 63) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 63) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1376 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (12 : ℤ) = 1 * 12 := by norm_num

theorem forcing_1424 {bd : ℤ} (hcong : bd ≡ 85 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 3 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 85) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 85) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 85) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 85) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 85) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 85) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1424 : (13005 : ℤ) = 13005 ∧ (207 : ℤ) = 207 ∧ (1944 : ℤ) = 4 * 486 := by norm_num

theorem forcing_1440 {bd : ℤ} (hcong : bd ≡ 57 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 57) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 57) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 57) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 57) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1440 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_1456 {bd : ℤ} (hcong : bd ≡ 79 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 79) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 79) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 79) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 79) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1456 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_1504 {bd : ℤ} (hcong : bd ≡ 51 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 3 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 5 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 51) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 51) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 51) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 51) (v := 5) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1504 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (24 : ℤ) = 1 * 24 := by norm_num

theorem forcing_1568 {bd : ℤ} (hcong : bd ≡ 45 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 45) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 45) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 45) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 45) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1568 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_1584 {bd : ℤ} (hcong : bd ≡ 55 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 55) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 55) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 55) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 55) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1584 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_1592 {bd : ℤ} (hcong : bd ≡ 251 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 4 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 251) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 251) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 251) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 251) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1592 : (1797 : ℤ) = 1797 ∧ (57 : ℤ) = 57 ∧ (432 : ℤ) = 4 * 108 := by norm_num

theorem forcing_1596 {bd : ℤ} (hcong : bd ≡ 219 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 5 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 4 ∣ 269 * bd + 17 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 269 * bd + 17)
    ∧ ((2 : ℤ) ^ 7 ∣ 1653 * bd + 105 ∧ ¬ (2 : ℤ) ^ (7 + 1) ∣ 1653 * bd + 105)
    ∧ ((2 : ℤ) ^ 5 ∣ 3189 * bd + 201 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 3189 * bd + 201) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 219) (v := 5) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 219) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 219) (v := 3) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 269) (b := 17) (c := 219) (v := 4) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1653) (b := 105) (c := 219) (v := 7) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 3189) (b := 201) (c := 219) (v := 5) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1596 : (33309 : ℤ) = 33309 ∧ (2097 : ℤ) = 2097 ∧ (31104 : ℤ) = 4 * 7776 := by norm_num

theorem forcing_1624 {bd : ℤ} (hcong : bd ≡ 111 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 2 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 6 ∣ 645 * bd + 21 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 645 * bd + 21)
    ∧ ((2 : ℤ) ^ 4 ∣ 2181 * bd + 69 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 2181 * bd + 69) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 111) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 111) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 111) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 111) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 645) (b := 21) (c := 111) (v := 6) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 2181) (b := 69) (c := 111) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1624 : (24237 : ℤ) = 24237 ∧ (765 : ℤ) = 765 ∧ (15552 : ℤ) = 4 * 3888 := by norm_num

theorem forcing_1632 {bd : ℤ} (hcong : bd ≡ 39 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 2 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 39) (v := 2) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 39) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 39) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 39) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1632 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (12 : ℤ) = 1 * 12 := by norm_num

theorem forcing_1680 {bd : ℤ} (hcong : bd ≡ 37 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 3 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 37) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 37) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 37) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 37) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 37) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 37) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1680 : (13005 : ℤ) = 13005 ∧ (207 : ℤ) = 207 ∧ (1944 : ℤ) = 4 * 486 := by norm_num

theorem forcing_1696 {bd : ℤ} (hcong : bd ≡ 33 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 33) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 33) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 33) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 33) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1696 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_1712 {bd : ℤ} (hcong : bd ≡ 31 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 31) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 31) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 31) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 31) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1712 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_1724 {bd : ℤ} (hcong : bd ≡ 123 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 6 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 4 ∣ 269 * bd + 17 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 269 * bd + 17) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 123) (v := 6) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 123) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 123) (v := 3) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 269) (b := 17) (c := 123) (v := 4) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1724 : (3189 : ℤ) = 3189 ∧ (201 : ℤ) = 201 ∧ (1728 : ℤ) = 4 * 432 := by norm_num

theorem forcing_1744 {bd : ℤ} (hcong : bd ≡ 25 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 2 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21)
    ∧ ((2 : ℤ) ^ 4 ∣ 10701 * bd + 171 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 10701 * bd + 171)
    ∧ ((2 : ℤ) ^ 2 ∣ 13005 * bd + 207 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 13005 * bd + 207) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 25) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 25) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 25) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 25) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 25) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 25) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 10701) (b := 171) (c := 25) (v := 4) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13005) (b := 207) (c := 25) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1744 : (123957 : ℤ) = 123957 ∧ (1971 : ℤ) = 1971 ∧ (34992 : ℤ) = 4 * 8748 := by norm_num

theorem forcing_1760 {bd : ℤ} (hcong : bd ≡ 27 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 4 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 6 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 27) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 27) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 27) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 27) (v := 6) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1760 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (48 : ℤ) = 1 * 48 := by norm_num

theorem forcing_1784 {bd : ℤ} (hcong : bd ≡ 179 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 3 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 5 ∣ 1029 * bd + 33 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 1029 * bd + 33)
    ∧ ((2 : ℤ) ^ 3 ∣ 1797 * bd + 57 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 1797 * bd + 57) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 179) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 179) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 179) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 179) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1029) (b := 33) (c := 179) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1797) (b := 57) (c := 179) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1784 : (18477 : ℤ) = 18477 ∧ (585 : ℤ) = 585 ∧ (7776 : ℤ) = 4 * 1944 := by norm_num

theorem forcing_1824 {bd : ℤ} (hcong : bd ≡ 21 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 21) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 21) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 21) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 21) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1824 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_1840 {bd : ℤ} (hcong : bd ≡ 7 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 7) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 7) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 7) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 7) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1840 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_1848 {bd : ℤ} (hcong : bd ≡ 155 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 4 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 155) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 155) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 155) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 155) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1848 : (1797 : ℤ) = 1797 ∧ (57 : ℤ) = 57 ∧ (432 : ℤ) = 4 * 108 := by norm_num

theorem forcing_1888 {bd : ℤ} (hcong : bd ≡ 15 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 2 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 15) (v := 2) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 15) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 15) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 15) (v := 4) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1888 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (12 : ℤ) = 1 * 12 := by norm_num

theorem forcing_1912 {bd : ℤ} (hcong : bd ≡ 131 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 3 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 4 ∣ 1029 * bd + 33 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 1029 * bd + 33)
    ∧ ((2 : ℤ) ^ 3 ∣ 1797 * bd + 57 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 1797 * bd + 57)
    ∧ ((2 : ℤ) ^ 6 ∣ 13869 * bd + 441 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 13869 * bd + 441)
    ∧ ((2 : ℤ) ^ 4 ∣ 18477 * bd + 585 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 18477 * bd + 585) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 131) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 131) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 131) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 131) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1029) (b := 33) (c := 131) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1797) (b := 57) (c := 131) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13869) (b := 441) (c := 131) (v := 6) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 18477) (b := 585) (c := 131) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1912 : (180117 : ℤ) = 180117 ∧ (5697 : ℤ) = 5697 ∧ (139968 : ℤ) = 4 * 34992 := by norm_num

theorem forcing_1936 {bd : ℤ} (hcong : bd ≡ 117 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 3 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 117) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 117) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 117) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 117) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 117) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 117) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1936 : (13005 : ℤ) = 13005 ∧ (207 : ℤ) = 207 ∧ (1944 : ℤ) = 4 * 486 := by norm_num

theorem forcing_1952 {bd : ℤ} (hcong : bd ≡ 9 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 1 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 9) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 9) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 9) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 9) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1952 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (6 : ℤ) = 1 * 6 := by norm_num

theorem forcing_1968 {bd : ℤ} (hcong : bd ≡ 111 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 2 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 111) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 111) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 111) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 111) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_1968 : (1317 : ℤ) = 1317 ∧ (21 : ℤ) = 21 ∧ (108 : ℤ) = 4 * 27 := by norm_num

theorem forcing_2016 {bd : ℤ} (hcong : bd ≡ 3 [ZMOD (2 : ℤ) ^ 6]) :
    ((2 : ℤ) ^ 3 ∣ 125 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 125 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 240 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 240 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 248 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 248 * bd + 2)
    ∧ ((2 : ℤ) ^ 5 ∣ 500 * bd + 4 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 500 * bd + 4) := by
  refine ⟨v2_forcing_of_congr (a := 125) (b := 1) (c := 3) (v := 3) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 240) (b := 2) (c := 3) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 248) (b := 2) (c := 3) (v := 1) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 500) (b := 4) (c := 3) (v := 5) (T := 6) (by norm_num) (by norm_num) hcong (by norm_num)⟩

theorem merge_2016 : (125 : ℤ) = 125 ∧ (1 : ℤ) = 1 ∧ (24 : ℤ) = 1 * 24 := by norm_num

end CollatzConjecture.TopMergeBatch3
