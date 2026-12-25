import Mathlib

namespace CollatzConjecture.EFrontierAbstract

/-- Stationary perturbation coefficient, abstract reals only. -/
noncomputable def E (a b : ℝ) : ℝ := (10 + 10 * a) / (1 - b)

/-- Precommit cost. -/
noncomputable def S (D T x c : ℝ) : ℝ := x + (D - T * min x c) / 10

/-- Axis threshold, `db`-only: with `D = 10a₀ + Tb₀ - (T - 10)` and
`T > 0`, `D / T ≤ b₀` iff `T ≥ 10 + 10a₀`. -/
theorem axis_db {a0 b0 T : ℝ} (hT : 0 < T) :
    (10 * a0 + T * b0 - (T - 10)) / T ≤ b0 ↔ 10 + 10 * a0 ≤ T := by
  rw [div_le_iff₀ hT]
  constructor <;> intro h <;> linarith

/-- Axis threshold, `da`-only: `D / 10 ≤ a₀` iff `T * (1 - b₀) ≥ 10`. -/
theorem axis_da {a0 b0 T : ℝ} :
    (10 * a0 + T * b0 - (T - 10)) / 10 ≤ a0 ↔ 10 ≤ T * (1 - b0) := by
  constructor <;> intro h <;> linarith

/-- Sequential dominance along the `s`-constant frontier
`s = 10da + Tdb = 10da' + Tdb'`: if `E(a₀-da, b₀-db) > T` and
`db < db'` (denominators positive), then increasing `db` (decreasing
`da` to keep `s`) strictly decreases `E`.  Algebraic form of
`dE/ddb = (T - E) / (1 - b₀ + db) < 0`. -/
theorem sequential_dominance {a0 b0 T da da' db db' : ℝ}
    (hs : 10 * da + T * db = 10 * da' + T * db')
    (hdb : db < db')
    (hu : 0 < 1 - b0 + db) (hu' : 0 < 1 - b0 + db')
    (hE : T < E (a0 - da) (b0 - db)) :
    E (a0 - da') (b0 - db') < E (a0 - da) (b0 - db) := by
  have hnum : 10 + 10 * (a0 - da) = 10 + 10 * a0 - (10 * da + T * db) + T * db := by
    ring
  have hnum' : 10 + 10 * (a0 - da') = 10 + 10 * a0 - (10 * da + T * db) + T * db' := by
    rw [hs]; ring
  set N : ℝ := 10 + 10 * a0 - (10 * da + T * db) with hN
  set u : ℝ := 1 - b0 with hu_def
  have hE' : T < (N + T * db) / (u + db) := by
    have := hE
    simp only [E] at this
    rw [hnum] at this
    have hden : 1 - (b0 - db) = u + db := by ring
    rw [hden] at this
    exact this
  have hNT : T * u < N := by
    rw [lt_div_iff₀ hu] at hE'
    linarith
  have hgoal : (N + T * db') / (u + db') < (N + T * db) / (u + db) := by
    rw [div_lt_iff₀ hu', div_mul_eq_mul_div, lt_div_iff₀ hu]
    nlinarith [hNT, hdb, hu, hu']
  have hden : 1 - (b0 - db) = u + db := by ring
  have hden' : 1 - (b0 - db') = u + db' := by ring
  simp only [E]
  rw [hnum, hnum', hden, hden']
  exact hgoal

/-- Precommit regret, exact form.  NOTE: the part text claimed
`S D T x c - S D T c c = max 0 (x - c)`, which is false for `T ≠ 10`
(e.g. `D=0, T=20, x=0, c=1` gives `1 ≠ 0`); the exact identity is
`max 0 (x - c) + (T/10 - 1) * max 0 (c - x)`. -/
theorem precommit_regret {D T x c : ℝ} :
    S D T x c - S D T c c
      = max 0 (x - c) + (T / 10 - 1) * max 0 (c - x) := by
  by_cases h : x ≤ c
  · have hmin : min x c = x := min_eq_left h
    have hmax1 : max 0 (x - c) = 0 := max_eq_left (by linarith)
    have hmax2 : max 0 (c - x) = c - x := max_eq_right (by linarith)
    simp only [S, hmin, min_self, hmax1, hmax2]
    ring
  · have hmin : min x c = c := min_eq_right (le_of_not_ge h)
    have hmax1 : max 0 (x - c) = x - c := max_eq_right (by linarith)
    have hmax2 : max 0 (c - x) = 0 := max_eq_left (by linarith)
    simp only [S, hmin, min_self, hmax1, hmax2]
    ring

/-- Numeric instantiation `a₀ = 637784/1000000`,
`b₀ = 288366/1000000`: at `T = 20` both axis thresholds hold; at
`T = 15` the `db`-only threshold fails and the `da`-only holds. -/
theorem instances :
    (10 * (637784 / 1000000 : ℝ) + 20 * (288366 / 1000000) - (20 - 10)) / 20
        ≤ 288366 / 1000000 ∧
    (10 * (637784 / 1000000 : ℝ) + 20 * (288366 / 1000000) - (20 - 10)) / 10
        ≤ 637784 / 1000000 ∧
    ¬ (10 * (637784 / 1000000 : ℝ) + 15 * (288366 / 1000000) - (15 - 10)) / 15
        ≤ 288366 / 1000000 ∧
    (10 * (637784 / 1000000 : ℝ) + 15 * (288366 / 1000000) - (15 - 10)) / 10
        ≤ 637784 / 1000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end CollatzConjecture.EFrontierAbstract
