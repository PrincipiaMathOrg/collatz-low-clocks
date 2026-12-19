import Mathlib

/-!
Boundary-flux `E[w]` pricing budgets and scalar-spec counterexamples.

Abstract real-variable formalization only.  No census or dynamics statement is
asserted: the counterexamples show that mass caps plus the signed combo
condition do not, by themselves, imply the small within-cell bound.
-/

namespace BoundaryFluxPricing

/-- Bad-case bracket decomposition, with `sigma = D0 - 2*D1 + D2`. -/
theorem bad_bracket (D0 D1 D2 A10 A11 : ℝ) (hA10 : A10 ≠ 0) (hA11 : A11 ≠ 0) :
    (D0 - D1) / A10 - (D1 - D2) / A11
      = (D0 - 2 * D1 + D2) / A11 + (D0 - D1) * (1 / A10 - 1 / A11) := by
  field_simp
  ring

/-- Bad-case pricing identity and triangle budget. -/
theorem bad_budget (P D0 D1 D2 A10 A11 E0 E1 cell : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ 1 - P) (hA10 : 0 < A10) (hA11 : 0 < A11)
    (hE : E0 - E1
      = P * (1 - P) * ((D0 - D1) / A10 - (D1 - D2) / A11) + cell) :
    E0 - E1
        = P * (1 - P)
            * ((D0 - 2 * D1 + D2) / A11 + (D0 - D1) * (1 / A10 - 1 / A11))
          + cell
      ∧ |E0 - E1|
        ≤ P * (1 - P)
            * (|D0 - 2 * D1 + D2| / A11
              + |D0 - D1| * |1 / A10 - 1 / A11|)
          + |cell| := by
  have hId : E0 - E1
      = P * (1 - P)
          * ((D0 - 2 * D1 + D2) / A11 + (D0 - D1) * (1 / A10 - 1 / A11))
        + cell := by
    rw [hE, bad_bracket D0 D1 D2 A10 A11 hA10.ne' hA11.ne']
  refine ⟨hId, ?_⟩
  rw [hId]
  calc
    |P * (1 - P)
          * ((D0 - 2 * D1 + D2) / A11 + (D0 - D1) * (1 / A10 - 1 / A11))
        + cell|
        ≤ |P * (1 - P)
            * ((D0 - 2 * D1 + D2) / A11
              + (D0 - D1) * (1 / A10 - 1 / A11))|
          + |cell| := abs_add_le _ _
    _ = P * (1 - P)
          * |(D0 - 2 * D1 + D2) / A11
            + (D0 - D1) * (1 / A10 - 1 / A11)|
        + |cell| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hP hQ)]
    _ ≤ P * (1 - P)
          * (|D0 - 2 * D1 + D2| / A11
            + |D0 - D1| * |1 / A10 - 1 / A11|)
        + |cell| := by
          gcongr
          calc
              |(D0 - 2 * D1 + D2) / A11
                  + (D0 - D1) * (1 / A10 - 1 / A11)|
                  ≤ |(D0 - 2 * D1 + D2) / A11|
                    + |(D0 - D1) * (1 / A10 - 1 / A11)| := abs_add_le _ _
              _ = |D0 - 2 * D1 + D2| / A11
                    + |D0 - D1| * |1 / A10 - 1 / A11| := by
                    rw [abs_div, abs_of_pos hA11, abs_mul]

/-- Good-case pricing identity and triangle budget. -/
theorem good_budget (P D0 D1 A10 A11 E0 E1 cell : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ 1 - P) (hA10 : 0 < A10) (hA11 : 0 < A11)
    (hE : E0 - E1
      = -P * (1 - P) * (D0 * (1 / A10 + 1 / A11) - D1 / A11) + cell) :
    |E0 - E1|
      ≤ P * (1 - P)
          * (|D0| * (1 / A10 + 1 / A11) + |D1| / A11)
        + |cell| := by
  rw [hE]
  calc
    |-P * (1 - P) * (D0 * (1 / A10 + 1 / A11) - D1 / A11) + cell|
        ≤ |-P * (1 - P) * (D0 * (1 / A10 + 1 / A11) - D1 / A11)|
          + |cell| := abs_add_le _ _
    _ = P * (1 - P) * |D0 * (1 / A10 + 1 / A11) - D1 / A11|
          + |cell| := by
          rw [abs_mul, show -P * (1 - P) = -(P * (1 - P)) by ring, abs_neg, abs_of_nonneg (mul_nonneg hP hQ)]
    _ ≤ P * (1 - P)
          * (|D0| * (1 / A10 + 1 / A11) + |D1| / A11)
        + |cell| := by
          gcongr
          calc
              |D0 * (1 / A10 + 1 / A11) - D1 / A11|
                  ≤ |D0 * (1 / A10 + 1 / A11)| + |D1 / A11| :=
                    abs_sub _ _
              _ = |D0| * (1 / A10 + 1 / A11) + |D1| / A11 := by
                    rw [abs_mul, abs_div, abs_of_pos hA11,
                      abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / A10 + 1 / A11)]

/-- Bad scalar-spec counterexample.  Here `P` is any real in the stated
interval (in particular `log 2 / log 3`), `delta = 35/100`,
`h = 1 / (1 + delta + P/2)`, `m = (16/100, 20/100, 25/100)`,
`eps = (0, 0, 4/100)`, `Dk = -2*h*mk*epsk`, `Sk = -2*mk*epsk`. -/
theorem bad_counterexample (P : ℝ) (hP1 : 63 / 100 < P) (hP2 : P < 631 / 1000) :
    let delta : ℝ := 35 / 100
    let h : ℝ := 1 / (1 + delta + P / 2)
    let c : ℝ := P - 1 / 2
    let D0 : ℝ := -2 * h * (16 / 100) * 0
    let D1 : ℝ := -2 * h * (20 / 100) * 0
    let D2 : ℝ := -2 * h * (25 / 100) * (4 / 100)
    let S0 : ℝ := -2 * (16 / 100) * 0
    let S1 : ℝ := -2 * (20 / 100) * 0
    let S2 : ℝ := -2 * (25 / 100) * (4 / 100)
    let A10 : ℝ := ((16 / 100) + 20 / 100) / 2 + c * (S0 - S1)
    let A11 : ℝ := ((20 / 100) + 25 / 100) / 2 + c * (S1 - S2)
    (20 / 100 : ℝ) * 0 - (16 / 100) * 0 = 0
      ∧ (16 / 100 : ℝ) * (1 / 2 + 0) = 8 / 100
      ∧ (8 / 100 : ℝ) ≤ 5 / 100 + 13 * delta / 100
      ∧ (8 / 100 : ℝ) ≤ 65 / 1000 + 13 * delta / 100
      ∧ (20 / 100 : ℝ) ≤ 31 / 100
      ∧ A10 = 18 / 100
      ∧ 0 < A11
      ∧ |(P * (1 - P)) * ((D0 - D1) / A10 - (D1 - D2) / A11)|
          > 209 / 100000 := by
  intro delta h c D0 D1 D2 S0 S1 S2 A10 A11
  have hPQ : (232 : ℝ) / 1000 < P * (1 - P) := by nlinarith
  have hh : (600 : ℝ) / 1000 < h := by
    rw [show h = 1 / (1 + delta + P / 2) from rfl]
    rw [lt_div_iff₀ (by show (0:ℝ) < 1 + 35 / 100 + P / 2; linarith : (0:ℝ) < 1 + delta + P / 2)]
    norm_num [delta]
    linarith
  have hA11eq : A11 = 215 / 1000 + (20 / 1000) * P := by
    simp only [A11, c, S1, S2]
    ring
  have hA11pos : 0 < A11 := by rw [hA11eq]; linarith
  have hA11lt : A11 < 228 / 1000 := by rw [hA11eq]; linarith
  have hD : D0 = 0 ∧ D1 = 0 ∧ D2 = -(20 / 1000) * h := by
    refine ⟨by simp [D0], by simp [D1], by simp [D2]; ring⟩
  have hdiff : (P * (1 - P)) * ((D0 - D1) / A10 - (D1 - D2) / A11)
      = -((P * (1 - P)) * ((20 / 1000) * h / A11)) := by
    rw [hD.1, hD.2.1, hD.2.2]
    field_simp
    ring
  refine ⟨by norm_num, by norm_num, by norm_num [delta], by norm_num [delta],
    by norm_num, ?_, hA11pos, ?_⟩
  · simp [A10, S0, S1]
    norm_num
  · rw [hdiff, abs_neg, abs_of_pos (by positivity : (0:ℝ)
        < P * (1 - P) * ((20 / 1000) * h / A11))]
    have hratio : (52 : ℝ) / 1000 < (20 / 1000) * h / A11 := by
      rw [lt_div_iff₀ hA11pos]
      nlinarith [hh, hA11lt]
    nlinarith [hPQ, hratio]

/-- Good scalar-spec counterexample.  Here `delta = 1`,
`h = 1 / (2 + P/2)`, `m0 = 24/100`, `m1 = 20/100`, `eps0 = 4/100`,
`eps1 = 48/1000`, `D0 = D1 = -2*h*m0*eps0`, `S0 = S1 = -192/10000`. -/
theorem good_counterexample (P : ℝ) (hP1 : 63 / 100 < P) (hP2 : P < 631 / 1000) :
    let delta : ℝ := 1
    let h : ℝ := 1 / (2 + P / 2)
    let c : ℝ := P - 1 / 2
    let D0 : ℝ := -2 * h * (24 / 100) * (4 / 100)
    let D1 : ℝ := -2 * h * (24 / 100) * (4 / 100)
    let S0 : ℝ := -(192 / 10000)
    let S1 : ℝ := -(192 / 10000)
    let A10 : ℝ := (24 / 100) / 2 - c * S0
    let A11 : ℝ := ((24 / 100) + 20 / 100) / 2 + c * (S0 - S1)
    (20 / 100 : ℝ) * (48 / 1000) - (24 / 100) * (4 / 100) = 0
      ∧ (24 / 100 : ℝ) * (1 / 2 + 4 / 100) ≤ 5 / 100 + 13 * delta / 100
      ∧ (24 / 100 : ℝ) * (1 / 2 - 4 / 100) ≤ 65 / 1000 + 13 * delta / 100
      ∧ (20 / 100 : ℝ) ≤ 31 / 100
      ∧ A11 = 22 / 100
      ∧ 12 / 100 < A10
      ∧ |-P * (1 - P) * (D0 * (1 / A10 + 1 / A11) - D1 / A11)|
          > 209 / 100000 := by
  intro delta h c D0 D1 S0 S1 A10 A11
  have hPQ : (232 : ℝ) / 1000 < P * (1 - P) := by nlinarith
  have hh : (431 : ℝ) / 1000 < h := by
    rw [show h = 1 / (2 + P / 2) from rfl]
    rw [lt_div_iff₀ (by linarith : (0:ℝ) < 2 + P / 2)]
    linarith
  have hA10eq : A10 = 1104 / 10000 + (192 / 10000) * P := by
    simp only [A10, c, S0]
    ring
  have hA10pos : 0 < A10 := by rw [hA10eq]; linarith
  have hA10lt : A10 < 123 / 1000 := by rw [hA10eq]; linarith
  have hA11eq : A11 = 22 / 100 := by
    simp only [A11, S0, S1]
    norm_num
  have hD : D0 = -(192 / 10000) * h ∧ D1 = D0 := by
    refine ⟨by simp [D0]; ring, rfl⟩
  have hdiff : -P * (1 - P) * (D0 * (1 / A10 + 1 / A11) - D1 / A11)
      = (P * (1 - P)) * ((192 / 10000) * h / A10) := by
    rw [hD.2, hD.1, hA11eq]
    field_simp
    ring
  refine ⟨by norm_num, by norm_num [delta], by norm_num [delta], by norm_num,
    hA11eq, by rw [hA10eq]; linarith, ?_⟩
  rw [hdiff, abs_of_pos (by positivity : (0:ℝ)
      < P * (1 - P) * ((192 / 10000) * h / A10))]
  have hratio : (67 : ℝ) / 1000 < (192 / 10000) * h / A10 := by
    rw [lt_div_iff₀ hA10pos]
    nlinarith [hh, hA10lt]
  nlinarith [hPQ, hratio]

end BoundaryFluxPricing
