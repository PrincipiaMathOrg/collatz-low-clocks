import Mathlib

namespace CollatzConjecture.C3Shortfall

/-- Certificate scalars from the part statement. -/
def m : ℤ := 14
def v : ℤ := 6
def e3 : ℤ := 8
def e2 : ℤ := -17
noncomputable def delta : ℝ := 459 / 262144

/-- The shortfall is exactly `8`. -/
theorem shortfall_eq_eight : m - v = 8 := by
  unfold m v; norm_num

/-- The certificate refutes the general bound `v ≤ m - 9` at these
scalars: `6 > 14 - 9 = 5`. -/
theorem refutes_v_le_m_sub_nine : ¬ v ≤ m - 9 := by
  unfold m v; norm_num

/-- Advancement invariance of the shortfall: shifting both `m` and `v`
by the same amount leaves the shortfall at `8`, and the refutation of
`v ≤ m - 9` persists at every advancement. -/
theorem shortfall_advancement_invariant (t : ℤ) :
    (m + t) - (v + t) = 8 ∧ ¬ (v + t) ≤ (m + t) - 9 := by
  unfold m v
  constructor <;> omega

/-- The exponent scalars satisfy `e3 - e2 = 25` and the clock drop
`52 - 35 = 17`. -/
theorem exponent_and_clock_scalars : e3 - e2 = 25 ∧ 52 - 35 = 17 := by
  unfold e3 e2
  constructor <;> norm_num

/-- The delta scalar lies strictly between `1/1024` and `1/512`
(exact value `459/262144`). -/
theorem delta_bounds : (1 : ℝ) / 1024 < delta ∧ delta < 1 / 512 := by
  unfold delta
  constructor <;> norm_num

/-- A concrete `3`-adic valuation witness at level `6` in divisibility
form: `3^6` divides `729` but `3^7` does not. -/
theorem v3_witness : 3 ^ 6 ∣ 729 ∧ ¬ 3 ^ 7 ∣ 729 := by
  constructor <;> norm_num

/-- Counterexample form: there exist integers `m v` with shortfall
exactly `8` violating `v ≤ m - 9`, so that bound cannot hold in general
beyond its box. -/
theorem exists_shortfall_counterexample :
    ∃ m v : ℤ, m - v = 8 ∧ ¬ v ≤ m - 9 :=
  ⟨14, 6, by norm_num, by norm_num⟩

end CollatzConjecture.C3Shortfall
