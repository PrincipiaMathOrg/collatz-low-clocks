import Mathlib

/-!
# E_peak i=4, t=0 abstract exact core

Parameter algebra for the i=4, t=0 E_peak regime: `G ∈ [1/3,1]`,
`0 < A ≤ 1/128` (from `s ≥ 16`, `A = (3/2)^(4-s)`),
`0 < u ≤ 1/65536` (from `u = 2^-s`), `K = 16GAu`, `q = 81Gu`,
`V = 81/(16A)`, crossing `c45 = (4GA-K)/(9/2-2GA)`.
Proves `c45 > 0`, the A/D-family margin expressions are nonnegative,
the theta formula lies in `(113/32+19G/32-1/64, 113/32+19G/32)`,
and the theta_AE gap formula lies in `[0, (1-G)/32]`.
Gap-line definitions / E = sup_c min lines are NOT formalized here;
this is the exact parameter-algebra core only. No Collatz
instantiation; neither open step is discharged.
-/

namespace CollatzConjecture.EpeakI4T0

variable {G A u V : ℚ}

private theorem ag_le (hG0 : 1 / 3 ≤ G) (hG1 : G ≤ 1) (hA : 0 < A) (hA' : A ≤ 1 / 128) :
    A * G ≤ 1 / 128 := by
  have h := mul_le_mul hA' hG1 (by linarith : (0:ℚ) ≤ G) (by norm_num : (0:ℚ) ≤ 1 / 128)
  simpa using h

/-- Crossing point positivity. -/
theorem c45_pos (hG0 : 1 / 3 ≤ G) (hG1 : G ≤ 1) (hA : 0 < A)
    (hA' : A ≤ 1 / 128) (hu : 0 < u) (hu' : u ≤ 1 / 65536) :
    0 < (4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) := by
  have hAG := ag_le hG0 hG1 hA hA'
  have hGA : G * A ≤ 1 / 128 := by rw [mul_comm]; exact hAG
  apply div_pos <;> nlinarith [mul_pos (by linarith : (0:ℚ) < G) hA,
    mul_pos (mul_pos (by linarith : (0:ℚ) < G) hA) hu]

/-- A-family and D-family margin expressions are nonnegative. -/
theorem margins_nonneg (hG0 : 1 / 3 ≤ G) (hG1 : G ≤ 1) (hA : 0 < A)
    (hA' : A ≤ 1 / 128) (hu : 0 < u) (hu' : u ≤ 1 / 65536) :
    0 ≤ 65 * (1 - G) * (9 - 16 * A * G * u) / (8 * (9 - 4 * A * G)) ∧
    0 ≤ G * (9 - 16 * A * G * u) * (36 - 32 * A - 729 * u) /
      (18 * (9 - 4 * A * G)) := by
  have hAG := ag_le hG0 hG1 hA hA'
  have hAGu : A * G * u ≤ 1 / 128 * (1 / 65536) := by
    have h := mul_le_mul hAG hu' hu.le (by norm_num)
    simpa using h
  constructor
  · apply div_nonneg
    · apply mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      nlinarith [mul_pos hA hu]
    · nlinarith
  · apply div_nonneg
    · apply mul_nonneg (mul_nonneg (by linarith) (by nlinarith [mul_pos hA hu]))
      nlinarith [mul_pos hA hu]
    · nlinarith

/-- Theta formula bounds. -/
theorem theta_bounds (hG0 : 1 / 3 ≤ G) (hG1 : G ≤ 1) (hA : 0 < A)
    (hA' : A ≤ 1 / 128) (hu : 0 < u) (hu' : u ≤ 1 / 65536)
    (hV : V = 81 / (16 * A)) :
    113 / 32 + 19 * G / 32 - 1 / 64 <
      1 + 81 * (1 + G) / 32 - 3 * (81 * G * u) / 8 +
        V * ((4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A)) *
          (1 + 16 * G * A * u) / 4 -
        (4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) -
        49 * G * ((4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) + 2) / 32 ∧
    1 + 81 * (1 + G) / 32 - 3 * (81 * G * u) / 8 +
        V * ((4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A)) *
          (1 + 16 * G * A * u) / 4 -
        (4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) -
        49 * G * ((4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) + 2) / 32 <
      113 / 32 + 19 * G / 32 ∧
    113 / 32 + 19 * G / 32 ≤ 33 / 8 := by
  have hAG := ag_le hG0 hG1 hA hA'
  have hGA : G * A ≤ 1 / 128 := by rw [mul_comm]; exact hAG
  have hAGu : A * G * u ≤ 1 / 128 * (1 / 65536) := by
    have h := mul_le_mul hAG hu' hu.le (by norm_num)
    simpa using h
  have hGu : G * u ≤ 1 / 65536 := by
    have h := mul_le_mul hG1 hu' hu.le (by norm_num)
    simpa using h
  have hAG2 : A * G ^ 2 ≤ 1 / 128 := by
    nlinarith [mul_le_mul hAG hG1 (by linarith) (by norm_num)]
  have hAG2u : A * G ^ 2 * u ≤ 1 / 128 * (1 / 65536) := by
    have h := mul_le_mul hAG2 hu' hu.le (by norm_num)
    simpa using h
  have hden : (0:ℚ) < 9 - 4 * A * G := by linarith
  have hden2 : (0:ℚ) < 9 / 2 - 2 * G * A := by linarith
  have hceq : (4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A)
      = (8 * G * A - 32 * G * A * u) / (9 - 4 * A * G) := by
    field_simp [ne_of_gt hden2, ne_of_gt hden]
    ring
  have hid1 : 113 / 32 + 19 * G / 32 -
      (1 + 81 * (1 + G) / 32 - 3 * (81 * G * u) / 8 +
        V * ((4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A)) *
          (1 + 16 * G * A * u) / 4 -
        (4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) -
        49 * G * ((4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) + 2) / 32)
      = G * (5184 * A * G * u ^ 2 - 2660 * A * G * u + 62 * A * G -
          256 * A * u + 64 * A + 2511 * u) / (8 * (9 - 4 * A * G)) := by
    rw [hV, hceq, eq_div_iff (ne_of_gt (mul_pos (by norm_num : (0:ℚ) < 8) hden))]
    field_simp [ne_of_gt hA, ne_of_gt hden2, ne_of_gt hden, show (9 - G * A * 4 : ℚ) ≠ 0 by nlinarith [hGA], show (9 / 2 - G * A * 2 : ℚ) ≠ 0 by nlinarith [hGA]]
    ring_nf
  have hid2 : (1 + 81 * (1 + G) / 32 - 3 * (81 * G * u) / 8 +
        V * ((4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A)) *
          (1 + 16 * G * A * u) / 4 -
        (4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) -
        49 * G * ((4 * G * A - 16 * G * A * u) / (9 / 2 - 2 * G * A) + 2) / 32) -
      (113 / 32 + 19 * G / 32 - 1 / 64)
      = (9 - (41472 * A * G ^ 2 * u ^ 2 - 21280 * A * G ^ 2 * u +
          496 * A * G ^ 2 - 2048 * A * G * u + 516 * A * G +
          20088 * G * u)) / (64 * (9 - 4 * A * G)) := by
    rw [hV, hceq, eq_div_iff (ne_of_gt (mul_pos (by norm_num : (0:ℚ) < 64) hden))]
    field_simp [ne_of_gt hA, ne_of_gt hden2, ne_of_gt hden, show (9 - G * A * 4 : ℚ) ≠ 0 by nlinarith [hGA], show (9 / 2 - G * A * 2 : ℚ) ≠ 0 by nlinarith [hGA]]
    ring_nf
  refine ⟨?_, ?_, by linarith⟩
  · have hpos : 0 < (9 - (41472 * A * G ^ 2 * u ^ 2 - 21280 * A * G ^ 2 * u +
        496 * A * G ^ 2 - 2048 * A * G * u + 516 * A * G +
        20088 * G * u)) / (64 * (9 - 4 * A * G)) := by
      apply div_pos _ (by linarith)
      have hAG2u2 : A * G ^ 2 * u ^ 2 ≤ 1 / 128 * (1 / 65536) := by
        nlinarith [hAG2u, mul_pos hA hu, sq_nonneg (u - 1)]
      have e1 : 496 * A * G ^ 2 ≤ 496 / 128 := by linarith [hAG2]
      have e2 : 516 * A * G ≤ 516 / 128 := by linarith [hAG]
      have e3 : 20088 * G * u ≤ 20088 / 65536 := by linarith [hGu]
      have e4 : 41472 * A * G ^ 2 * u ^ 2 ≤ 1 / 100 := by nlinarith [hAG2u2, hu', mul_pos hA hu]
      have e5 : 0 ≤ 21280 * A * G ^ 2 * u := by positivity
      have e6 : 0 ≤ 2048 * A * G * u := by positivity
      linarith only [e1, e2, e3, e4, e5, e6]
    rw [← hid2] at hpos
    linarith
  · have hpos : 0 < G * (5184 * A * G * u ^ 2 - 2660 * A * G * u + 62 * A * G -
        256 * A * u + 64 * A + 2511 * u) / (8 * (9 - 4 * A * G)) := by
      apply div_pos _ (by linarith)
      apply mul_pos (by linarith : (0:ℚ) < G)
      have f1 : 62 * A * G ≥ 62 * A / 3 := by nlinarith [hG0, hA]
      have f2 : 2660 * A * G * u ≤ A / 10 := by nlinarith [hGu, hA, mul_pos hA hu]
      have f3 : 256 * A * u ≤ A / 10 := by nlinarith [hu', hA]
      have f4 : 0 ≤ 5184 * A * G * u ^ 2 := by positivity
      have f5 : 0 < 2511 * u := by linarith only [hu]
      linarith only [f1, f2, f3, f4, f5, hA]
    rw [← hid1] at hpos
    linarith

/-- Theta_AE gap formula range. -/
theorem thetaAE_gap (hG0 : 1 / 3 ≤ G) (hG1 : G ≤ 1) (hA : 0 < A)
    (hA' : A ≤ 1 / 128) (hu : 0 < u) (hu' : u ≤ 1 / 65536) :
    0 ≤ (1 - G) * (9 - 16 * A * G * u) *
        (9 - 128 * A * (1 + G) + 2592 * A * G * u) /
        (32 * (9 - 4 * A * G) * (9 - 2 * A * (1 + G))) ∧
    (1 - G) * (9 - 16 * A * G * u) *
        (9 - 128 * A * (1 + G) + 2592 * A * G * u) /
        (32 * (9 - 4 * A * G) * (9 - 2 * A * (1 + G))) ≤ (1 - G) / 32 := by
  have hAG := ag_le hG0 hG1 hA hA'
  have hAGu : A * G * u ≤ 1 / 128 * (1 / 65536) := by
    have h := mul_le_mul hAG hu' hu.le (by norm_num)
    simpa using h
  have hGu : G * u ≤ 1 / 65536 := by
    have h := mul_le_mul hG1 hu' hu.le (by norm_num)
    simpa using h
  have hAG2 : A * G ^ 2 ≤ 1 / 128 := by
    nlinarith [mul_le_mul hAG hG1 (by linarith) (by norm_num)]
  have hAG2u : A * G ^ 2 * u ≤ 1 / 128 * (1 / 65536) := by
    have h := mul_le_mul hAG2 hu' hu.le (by norm_num)
    simpa using h
  have hden : (0:ℚ) < 9 - 4 * A * G := by linarith
  have hden3 : (0:ℚ) < 9 - 2 * A * (1 + G) := by nlinarith [mul_pos hA hu]
  have hid : (1 - G) / 32 -
      (1 - G) * (9 - 16 * A * G * u) *
        (9 - 128 * A * (1 + G) + 2592 * A * G * u) /
        (32 * (9 - 4 * A * G) * (9 - 2 * A * (1 + G)))
      = (2 * A * (1 - G) * (20736 * A * G ^ 2 * u ^ 2 - 1024 * A * G ^ 2 * u +
          4 * A * G ^ 2 - 1024 * A * G * u + 4 * A * G - 11592 * G * u +
          549 * G + 567)) /
        (32 * (9 - 4 * A * G) * (9 - 2 * A * (1 + G))) := by
    have hY : (9 - 2 * A * (1 + G) : ℚ) ≠ 0 := ne_of_gt hden3
    have key : (1 - G) / 32
        = ((1 - G) * (9 - 4 * A * G) * (9 - 2 * A * (1 + G))) /
          (32 * (9 - 4 * A * G) * (9 - 2 * A * (1 + G))) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hden)) hY),
        div_mul_eq_mul_div]
      ring
    rw [key, ← sub_div]
    congr 1
    ring
  constructor
  · apply div_nonneg
    · apply mul_nonneg (mul_nonneg (by linarith) (by nlinarith [mul_pos hA hu]))
      nlinarith [mul_pos hA hu]
    · apply mul_nonneg (mul_nonneg (by norm_num) hden.le) hden3.le
  · have hnn : 0 ≤ (2 * A * (1 - G) * (20736 * A * G ^ 2 * u ^ 2 -
        1024 * A * G ^ 2 * u + 4 * A * G ^ 2 - 1024 * A * G * u +
        4 * A * G - 11592 * G * u + 549 * G + 567)) /
        (32 * (9 - 4 * A * G) * (9 - 2 * A * (1 + G))) := by
      apply div_nonneg
      · apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) hA.le) (by linarith : (0:ℚ) ≤ 1 - G))
        nlinarith [mul_pos hA hu, hAG2u, hGu]
      · apply mul_nonneg (mul_nonneg (by norm_num) hden.le)
        nlinarith [mul_pos hA hu]
    rw [← hid] at hnn
    linarith

end CollatzConjecture.EpeakI4T0
