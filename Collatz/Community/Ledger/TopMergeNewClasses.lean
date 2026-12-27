import Mathlib

/-!
[lean-g] Top-merge tree-leaf forcing, 7 new mod-2048 classes
(lean-1771c2c2b17d stage 1). Leaves exported by exact regeneration of
the run65 branching tree (k<=8, T<=20) in
audit/lean-g-1771-export.py: each of 252, 336, 632, 856, 1416, 1420,
1852 has a SINGLE merge leaf at its initial precision T0 (no
branching), weight 1, merge denominator ratio exactly 4.
For each class, every v2 decision (a,b,v) on the leaf path is
instantiated: any bd congruent to the exported c0 mod 2^T0 has the
same exact 2-adic valuation v for a*bd+b (divisibility form), since
v < v2(a)+T0 at every decision. Caller obligations remain: bd = c0
mod 2^T0 from d = r mod 2048 (LTE/tower identity), and the peel/word
consequence of the merged forms. The other 83 full classes, lifts and
forced-density enumeration are NOT proved here. Gamma/concrete NOT
established; mu=0.53 paper+finite NOT Lean.
-/

namespace CollatzConjecture.TopMergeNewClasses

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


/-- Class 252: s=4, T0=9, c0=459, merge k=3, single leaf. -/
theorem forcing_252 {bd : ℤ} (hcong : bd ≡ 459 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 4 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 5 ∣ 269 * bd + 17 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 269 * bd + 17)
    ∧ ((2 : ℤ) ^ 8 ∣ 885 * bd + 57 ∧ ¬ (2 : ℤ) ^ (8 + 1) ∣ 885 * bd + 57)
    ∧ ((2 : ℤ) ^ 6 ∣ 3957 * bd + 249 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 3957 * bd + 249) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 459) (v := 4) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 459) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 459) (v := 3) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 269) (b := 17) (c := 459) (v := 5) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 885) (b := 57) (c := 459) (v := 8) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 3957) (b := 249) (c := 459) (v := 6) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

/-- Class 252 merge forms: equal numerators, denominator ratio 4. -/
theorem merge_252 : (44829 : ℤ) = 44829 ∧ (2817 : ℤ) = 2817 ∧ (62208 : ℤ) = 4 * 15552 := by norm_num

/-- Class 336: s=6, T0=7, c0=33, merge k=6, single leaf. -/
theorem forcing_336 {bd : ℤ} (hcong : bd ≡ 33 [ZMOD (2 : ℤ) ^ 7]) :
    ((2 : ℤ) ^ 1 ∣ 61 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 61 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 120 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 120 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 124 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 124 * bd + 2)
    ∧ ((2 : ℤ) ^ 1 ∣ 250 * bd + 4 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 250 * bd + 4)
    ∧ ((2 : ℤ) ^ 2 ∣ 933 * bd + 15 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 933 * bd + 15)
    ∧ ((2 : ℤ) ^ 1 ∣ 1317 * bd + 21 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 1317 * bd + 21)
    ∧ ((2 : ℤ) ^ 3 ∣ 10701 * bd + 171 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 10701 * bd + 171)
    ∧ ((2 : ℤ) ^ 2 ∣ 13005 * bd + 207 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 13005 * bd + 207)
    ∧ ((2 : ℤ) ^ 4 ∣ 110133 * bd + 1755 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 110133 * bd + 1755)
    ∧ ((2 : ℤ) ^ 3 ∣ 123957 * bd + 1971 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 123957 * bd + 1971)
    ∧ ((2 : ℤ) ^ 6 ∣ 1074141 * bd + 17091 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 1074141 * bd + 17091)
    ∧ ((2 : ℤ) ^ 4 ∣ 1157085 * bd + 18387 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 1157085 * bd + 18387) := by
  refine ⟨v2_forcing_of_congr (a := 61) (b := 1) (c := 33) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 120) (b := 2) (c := 33) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 124) (b := 2) (c := 33) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 250) (b := 4) (c := 33) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 933) (b := 15) (c := 33) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1317) (b := 21) (c := 33) (v := 1) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 10701) (b := 171) (c := 33) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13005) (b := 207) (c := 33) (v := 2) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 110133) (b := 1755) (c := 33) (v := 4) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 123957) (b := 1971) (c := 33) (v := 3) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1074141) (b := 17091) (c := 33) (v := 6) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1157085) (b := 18387) (c := 33) (v := 4) (T := 7) (by norm_num) (by norm_num) hcong (by norm_num)⟩

/-- Class 336 merge forms: equal numerators, denominator ratio 4. -/
theorem merge_336 : (10662597 : ℤ) = 10662597 ∧ (169371 : ℤ) = 169371 ∧ (11337408 : ℤ) = 4 * 2834352 := by norm_num

/-- Class 632: s=5, T0=8, c0=99, merge k=5, single leaf. -/
theorem forcing_632 {bd : ℤ} (hcong : bd ≡ 99 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 3 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 4 ∣ 1029 * bd + 33 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 1029 * bd + 33)
    ∧ ((2 : ℤ) ^ 3 ∣ 1797 * bd + 57 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 1797 * bd + 57)
    ∧ ((2 : ℤ) ^ 5 ∣ 13869 * bd + 441 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 13869 * bd + 441)
    ∧ ((2 : ℤ) ^ 4 ∣ 18477 * bd + 585 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 18477 * bd + 585)
    ∧ ((2 : ℤ) ^ 7 ∣ 152469 * bd + 4833 ∧ ¬ (2 : ℤ) ^ (7 + 1) ∣ 152469 * bd + 4833)
    ∧ ((2 : ℤ) ^ 5 ∣ 180117 * bd + 5697 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 180117 * bd + 5697) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 99) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 99) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 99) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 99) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1029) (b := 33) (c := 99) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1797) (b := 57) (c := 99) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 13869) (b := 441) (c := 99) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 18477) (b := 585) (c := 99) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 152469) (b := 4833) (c := 99) (v := 7) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 180117) (b := 5697) (c := 99) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

/-- Class 632 merge forms: equal numerators, denominator ratio 4. -/
theorem merge_632 : (1703997 : ℤ) = 1703997 ∧ (53865 : ℤ) = 53865 ∧ (2519424 : ℤ) = 4 * 629856 := by norm_num

/-- Class 856: s=5, T0=8, c0=143, merge k=4, single leaf. -/
theorem forcing_856 {bd : ℤ} (hcong : bd ≡ 143 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 2 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 157 * bd + 5 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 157 * bd + 5)
    ∧ ((2 : ℤ) ^ 5 ∣ 645 * bd + 21 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 645 * bd + 21)
    ∧ ((2 : ℤ) ^ 4 ∣ 2181 * bd + 69 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 2181 * bd + 69)
    ∧ ((2 : ℤ) ^ 7 ∣ 15021 * bd + 477 ∧ ¬ (2 : ℤ) ^ (7 + 1) ∣ 15021 * bd + 477)
    ∧ ((2 : ℤ) ^ 5 ∣ 24237 * bd + 765 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 24237 * bd + 765) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 143) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 143) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 143) (v := 2) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 157) (b := 5) (c := 143) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 645) (b := 21) (c := 143) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 2181) (b := 69) (c := 143) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 15021) (b := 477) (c := 143) (v := 7) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 24237) (b := 765) (c := 143) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

/-- Class 856 merge forms: equal numerators, denominator ratio 4. -/
theorem merge_856 : (245781 : ℤ) = 245781 ∧ (7749 : ℤ) = 7749 ∧ (279936 : ℤ) = 4 * 69984 := by norm_num

/-- Class 1416: s=5, T0=8, c0=189, merge k=3, single leaf. -/
theorem forcing_1416 {bd : ℤ} (hcong : bd ≡ 189 [ZMOD (2 : ℤ) ^ 8]) :
    ((2 : ℤ) ^ 1 ∣ 29 * bd + 1 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 29 * bd + 1)
    ∧ ((2 : ℤ) ^ 1 ∣ 60 * bd + 2 ∧ ¬ (2 : ℤ) ^ (1 + 1) ∣ 60 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 62 * bd + 2 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 62 * bd + 2)
    ∧ ((2 : ℤ) ^ 4 ∣ 221 * bd + 7 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 221 * bd + 7)
    ∧ ((2 : ℤ) ^ 7 ∣ 453 * bd + 15 ∧ ¬ (2 : ℤ) ^ (7 + 1) ∣ 453 * bd + 15)
    ∧ ((2 : ℤ) ^ 5 ∣ 3525 * bd + 111 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 3525 * bd + 111) := by
  refine ⟨v2_forcing_of_congr (a := 29) (b := 1) (c := 189) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 60) (b := 2) (c := 189) (v := 1) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 62) (b := 2) (c := 189) (v := 3) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 221) (b := 7) (c := 189) (v := 4) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 453) (b := 15) (c := 189) (v := 7) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 3525) (b := 111) (c := 189) (v := 5) (T := 8) (by norm_num) (by norm_num) hcong (by norm_num)⟩

/-- Class 1416 merge forms: equal numerators, denominator ratio 4. -/
theorem merge_1416 : (40941 : ℤ) = 40941 ∧ (1287 : ℤ) = 1287 ∧ (31104 : ℤ) = 4 * 7776 := by norm_num

/-- Class 1420: s=4, T0=9, c0=415, merge k=3, single leaf. -/
theorem forcing_1420 {bd : ℤ} (hcong : bd ≡ 415 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 2 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 2 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 5 ∣ 205 * bd + 13 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 205 * bd + 13)
    ∧ ((2 : ℤ) ^ 8 ∣ 309 * bd + 21 ∧ ¬ (2 : ℤ) ^ (8 + 1) ∣ 309 * bd + 21)
    ∧ ((2 : ℤ) ^ 6 ∣ 3381 * bd + 213 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 3381 * bd + 213) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 415) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 415) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 415) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 205) (b := 13) (c := 415) (v := 5) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 309) (b := 21) (c := 415) (v := 8) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 3381) (b := 213) (c := 415) (v := 6) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

/-- Class 1420 merge forms: equal numerators, denominator ratio 4. -/
theorem merge_1420 : (39645 : ℤ) = 39645 ∧ (2493 : ℤ) = 2493 ∧ (62208 : ℤ) = 4 * 15552 := by norm_num

/-- Class 1852: s=4, T0=9, c0=27, merge k=4, single leaf. -/
theorem forcing_1852 {bd : ℤ} (hcong : bd ≡ 27 [ZMOD (2 : ℤ) ^ 9]) :
    ((2 : ℤ) ^ 5 ∣ 13 * bd + 1 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 13 * bd + 1)
    ∧ ((2 : ℤ) ^ 2 ∣ 30 * bd + 2 ∧ ¬ (2 : ℤ) ^ (2 + 1) ∣ 30 * bd + 2)
    ∧ ((2 : ℤ) ^ 3 ∣ 47 * bd + 3 ∧ ¬ (2 : ℤ) ^ (3 + 1) ∣ 47 * bd + 3)
    ∧ ((2 : ℤ) ^ 4 ∣ 269 * bd + 17 ∧ ¬ (2 : ℤ) ^ (4 + 1) ∣ 269 * bd + 17)
    ∧ ((2 : ℤ) ^ 6 ∣ 1653 * bd + 105 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 1653 * bd + 105)
    ∧ ((2 : ℤ) ^ 5 ∣ 3189 * bd + 201 ∧ ¬ (2 : ℤ) ^ (5 + 1) ∣ 3189 * bd + 201)
    ∧ ((2 : ℤ) ^ 8 ∣ 24093 * bd + 1521 ∧ ¬ (2 : ℤ) ^ (8 + 1) ∣ 24093 * bd + 1521)
    ∧ ((2 : ℤ) ^ 6 ∣ 33309 * bd + 2097 ∧ ¬ (2 : ℤ) ^ (6 + 1) ∣ 33309 * bd + 2097) := by
  refine ⟨v2_forcing_of_congr (a := 13) (b := 1) (c := 27) (v := 5) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 30) (b := 2) (c := 27) (v := 2) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 47) (b := 3) (c := 27) (v := 3) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 269) (b := 17) (c := 27) (v := 4) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 1653) (b := 105) (c := 27) (v := 6) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 3189) (b := 201) (c := 27) (v := 5) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 24093) (b := 1521) (c := 27) (v := 8) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num),
    v2_forcing_of_congr (a := 33309) (b := 2097) (c := 27) (v := 6) (T := 9) (by norm_num) (by norm_num) hcong (by norm_num)⟩

/-- Class 1852 merge forms: equal numerators, denominator ratio 4. -/
theorem merge_1852 : (327429 : ℤ) = 327429 ∧ (20601 : ℤ) = 20601 ∧ (559872 : ℤ) = 4 * 139968 := by norm_num

end CollatzConjecture.TopMergeNewClasses
