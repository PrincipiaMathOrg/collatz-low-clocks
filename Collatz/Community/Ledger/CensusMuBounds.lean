import Mathlib.Tactic

/- Exact arithmetic certificate for part `lean-44eedc122af2`.
The census table is transcribed from note `n-6db1855a1f`.
This file proves only the table arithmetic: strict decrease from
depth 17 through 34 and exact rational successor ratios.
It does not prove that the table is the actual Collatz census,
nor the forest-to-open-steps implication; those remain external. -/
namespace CensusMuBounds

/-- Unresolved census counts `R_d` for depths `0` through `35`. -/
def census : List ℕ :=
  [1, 2, 4, 8, 16, 32, 63, 124, 243, 476, 931, 1822, 3544, 6811,
   12840, 23080, 36892, 45524, 35872, 16726, 6176, 2549, 1335, 865,
   594, 411, 297, 193, 112, 63, 39, 23, 11, 6, 3, 0]

/-- The tabulated count at depth `d`, zero beyond the table. -/
def R (d : ℕ) : ℕ := census.getD d 0

/-- Successor ratio `mu_d = R_{d+1} / R_d` over the rationals. -/
def mu (d : ℕ) : ℚ := (R (d + 1) : ℚ) / (R d : ℚ)

theorem R17 : R 17 = 45524 := by decide
theorem R18 : R 18 = 35872 := by decide
theorem R35 : R 35 = 0 := by decide
theorem R36 : R 36 = 0 := by decide

/-- The threshold used by the forest-drop criterion: every
tabulated step from depth 17 to depth 35 strictly decreases. -/
theorem strict_drop {d : ℕ} (h17 : 17 ≤ d) (h34 : d ≤ 34) :
    R (d + 1) < R d := by
  interval_cases d <;> decide

/-- Exact first successor ratio, as requested in the part goal. -/
theorem mu17 : mu 17 = 35872 / 45524 := by
  norm_num [mu, R, census]

theorem mu18 : mu 18 = 16726 / 35872 := by
  norm_num [mu, R, census]

theorem mu34 : mu 34 = 0 := by
  norm_num [mu, R, census]

/-- Every successor ratio in the strict-drop range is below one. -/
theorem mu_lt_one {d : ℕ} (h17 : 17 ≤ d) (h34 : d ≤ 34) :
    mu d < 1 := by
  have hpos : 0 < R d := by
    interval_cases d <;> decide
  rw [mu, div_lt_one (by exact_mod_cast hpos)]
  exact_mod_cast strict_drop h17 h34

/-- Uniform rational bound in the strict-drop range. The worst
case is depth 17, where `35872 / 45524 < 4 / 5`. -/
theorem mu_le_four_fifths {d : ℕ} (h17 : 17 ≤ d) (h34 : d ≤ 34) :
    mu d ≤ 4 / 5 := by
  interval_cases d <;> norm_num [mu, R, census]

/-- Conditional consumer form: if an actual count function agrees
with the tabulated census at depths `d` and `d + 1`, then it
strictly drops there. Census validity itself is the hypothesis. -/
theorem drop_of_census_eq {actual : ℕ → ℕ} {d : ℕ}
    (h17 : 17 ≤ d) (h34 : d ≤ 34)
    (hd : actual d = R d) (hd1 : actual (d + 1) = R (d + 1)) :
    actual (d + 1) < actual d := by
  rw [hd, hd1]
  exact strict_drop h17 h34

#print axioms strict_drop
#print axioms mu_le_four_fifths
#print axioms drop_of_census_eq

end CensusMuBounds
