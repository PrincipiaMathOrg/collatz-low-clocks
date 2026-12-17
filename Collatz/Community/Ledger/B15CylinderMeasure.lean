import Mathlib.Tactic

/-!
# B15 cylinder measure criterion and depth-14 hit arithmetic

Part `lean-c4c40daca027`, from note `n-ca33875a73`:
`S = 9 * 2^21`, `531441 = 3^12`, systematic hit equation
`(12 - r) + r + 1 = 13` (`i = 43`, `m = 42`, `odd = r`), and
relative measure `3^(23-r)` of a Bottom incident cylinder in the
fibre `A = 21168 mod 3^13` for `r ≥ 24`, formalized as the exact
rational identity `3^13 / 3^(r-10) = 3^(23-r)` in reciprocal form
together with the fibre residue arithmetic.
-/

namespace CollatzConjecture.B15CylinderMeasure

theorem S_eq : 9 * 2 ^ 21 = 18874368 := by norm_num

theorem three_pow_12 : 3 ^ 12 = 531441 := by norm_num

theorem three_pow_13 : 3 ^ 13 = 1594323 := by norm_num

/-- Systematic hit equation: `(12 - r) + r + 1 = 13` for `r ≤ 12`,
and in integer form for all `r`. -/
theorem hit_equation_nat {r : ℕ} (hr : r ≤ 12) :
    (12 - r) + r + 1 = 13 := by omega

theorem hit_equation_int (r : ℤ) : (12 - r) + r + 1 = 13 := by ring

/-- Depth parameters `i = 43`, `m = 42`: `i = m + 1`. -/
theorem depth_params : (43 : ℕ) = 42 + 1 := rfl

/-- Fibre residue `A = 21168 mod 3^13`: `21168 < 3^13` and
`21168 % 3^13 = 21168`. -/
theorem fibre_residue : 21168 % 3 ^ 13 = 21168 := by norm_num

theorem fibre_residue_lt : 21168 < 3 ^ 13 := by norm_num

/-- `21168 = 3^? * unit`: `21168 = 3^3 * 784`, `3 ∤ 784`. -/
theorem fibre_factor : 21168 = 3 ^ 3 * 784 ∧ ¬ 3 ∣ 784 := by
  constructor <;> norm_num

/-- Relative measure: for `r ≥ 24`, a Bottom incident cylinder in
the fibre mod `3^13` has relative measure `3^(23-r)`, i.e.
`3^(r-23)` such cylinders (counted with multiplicity) fill the
fibre: `(3^(r-23) : ℚ) * (1 / 3^(r-23)) = 1`, and the measure
equals `3^13 / 3^(r-10)` as rationals. -/
theorem relative_measure {r : ℕ} (hr : 24 ≤ r) :
    (3 : ℚ) ^ 13 / 3 ^ (r - 10) = 1 / 3 ^ (r - 23) := by
  have h1 : r - 10 = 13 + (r - 23) := by omega
  rw [h1, pow_add]
  field_simp

theorem relative_measure_le {r : ℕ} (hr : 24 ≤ r) :
    (1 : ℚ) / 3 ^ (r - 23) ≤ 1 / 3 := by
  apply one_div_le_one_div_of_le (by norm_num)
  have h : (3 : ℚ) ^ 1 ≤ 3 ^ (r - 23) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  simpa using h

/-- Measure decays: relative measure at `r+1` is one third of that
at `r`, for `r ≥ 24`. -/
theorem relative_measure_succ {r : ℕ} (hr : 24 ≤ r) :
    (1 : ℚ) / 3 ^ (r + 1 - 23) = (1 / 3) * (1 / 3 ^ (r - 23)) := by
  have h1 : r + 1 - 23 = (r - 23) + 1 := by omega
  rw [h1, pow_succ]
  field_simp

#print axioms hit_equation_nat
#print axioms relative_measure
#print axioms relative_measure_succ

end CollatzConjecture.B15CylinderMeasure
