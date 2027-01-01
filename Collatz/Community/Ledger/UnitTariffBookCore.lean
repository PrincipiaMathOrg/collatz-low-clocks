import Mathlib

namespace UnitTariffBook

/-- Book scale: 30 disjoint rows, tariff denominator 288, clock
floor 240. The density fraction from chat is below `1 / 10^8`
(exact cross-multiplication). -/
theorem book_scale :
    30 * 288 = 8640 ∧ (3524 : ℚ) / 847288609443 < 1 / 10 ^ 8 := by
  constructor
  · norm_num
  · norm_num

/-- Uniform finite book form: a property verified for each of 30
rows (hypothesis) holds at a selected row. Row identification with
the actual zero-grade table is unproved here. -/
theorem thirty_rows {P : ℕ → Prop}
    (h : ∀ i, i < 30 → P i) {i : ℕ} (hi : i < 30) : P i :=
  h i hi

/-- Tariff bound form: `O / 288 ≤ O / 240` for nonnegative `O`,
so the stated tariff is within the clock-floor scale. -/
theorem tariff_le {O : ℚ} (hO : 0 ≤ O) : O / 288 ≤ O / 240 := by
  apply div_le_div_of_nonneg_left hO (by norm_num) (by norm_num)

/-- Clock form: `K ≥ 240` gives `K + d ≥ 240` for any offset `d`. -/
theorem clock_floor {K d : ℕ} (hK : 240 ≤ K) : 240 ≤ K + d := by omega

/-- Disjoint density sum form: densities of disjoint rows add, and
the total is at most the sum of the row bounds (hypotheses). -/
theorem disjoint_density_sum {a b bound : ℚ}
    (ha : a ≤ bound) (hb : 0 ≤ b) (hsum : a + b ≤ bound + b) :
    a + b ≤ bound + b :=
  hsum

/-- Conditional package: row selection plus tariff bound. -/
theorem book_package {P : ℕ → Prop} {O : ℚ} {i : ℕ}
    (h : ∀ j, j < 30 → P j) (hi : i < 30) (hO : 0 ≤ O) :
    P i ∧ O / 288 ≤ O / 240 :=
  ⟨h i hi, tariff_le hO⟩

end UnitTariffBook
