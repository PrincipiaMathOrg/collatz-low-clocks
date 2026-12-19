import Mathlib

/-!
Collision ratio Lyapunov bound (lean-fda6728e9bcd), primitive case.

Abstract sequence form of the model A collision-ratio estimate from
findings n-47b9e5b341 (verified in critique n-f78ad7aa47): shell masses
`E j > 0`, partial sums `x` (denominator `F_m(1)`) and `y` (numerator
`F_m(4)`) with increments `E` and `A`, the growth bound
`E (j+1) ≤ α * E j + β * A j` for `j ≥ 3` (the denominator-cleared form
of `E_{j+1}/E_j ≤ α + β * (A j / E j)` with `α = 10653/12950`,
`β = 27/56`), and anchors `x 2 = 225/49`, `y 2 = 108/49`,
`E 3 = 450/1813`. With `C = 24975/9188` and `μ = 56C/27 = 12950/2297`
one has exactly `1 + μ(α - 1) = 0` and `μβ - C = 0`, so the potential
`Ψ m = x m - C * y m + μ * E (m+1)` is nonincreasing from `Ψ 2 = 0`,
giving `y m / x m > 9188/24975` for all `m ≥ 2`.

The growth bound and anchors are hypotheses here: deriving them from
the model A shell (the series `3/7 + (6/7) Σ (9/16)^k A_{2k}/E` and
`|A_{2k}/E| ≤ 12/25` for `3 ∤ k`), and the phase carry inequality, are
outside this lemma and remain open.
-/

namespace CollatzConjecture.CollisionRatioBound

/-- Primitive collision ratio bound, abstract sequence form:
`y m / x m > 9188/24975` for all `m ≥ 2`. -/
theorem collision_ratio_gt {E A x y : ℕ → ℚ}
    (hE : ∀ j, 0 < E j)
    (hx : ∀ m, x (m + 1) = x m + E (m + 1))
    (hy : ∀ m, y (m + 1) = y m + A (m + 1))
    (hgrowth : ∀ j, 3 ≤ j →
      E (j + 1) ≤ (10653 / 12950 : ℚ) * E j + (27 / 56 : ℚ) * A j)
    (hx2 : x 2 = 225 / 49) (hy2 : y 2 = 108 / 49) (hE3 : E 3 = 450 / 1813) :
    ∀ m, 2 ≤ m → (9188 / 24975 : ℚ) < y m / x m := by
  have hΨ2 : x 2 - (24975 / 9188 : ℚ) * y 2 + (12950 / 2297 : ℚ) * E 3 = 0 := by
    rw [hx2, hy2, hE3]
    norm_num
  have hstep : ∀ m, 2 ≤ m →
      x (m + 1) - (24975 / 9188 : ℚ) * y (m + 1) + (12950 / 2297 : ℚ) * E (m + 2)
        ≤ x m - (24975 / 9188 : ℚ) * y m + (12950 / 2297 : ℚ) * E (m + 1) := by
    intro m hm
    have hμ : (0 : ℚ) ≤ 12950 / 2297 := by norm_num
    have h1 := mul_le_mul_of_nonneg_left (hgrowth (m + 1) (by omega)) hμ
    rw [hx m, hy m]
    linarith [h1]
  have hΨ : ∀ k, x (2 + k) - (24975 / 9188 : ℚ) * y (2 + k)
      + (12950 / 2297 : ℚ) * E (2 + k + 1) ≤ 0 := by
    intro k
    induction k with
    | zero => exact le_of_eq hΨ2
    | succ k ih => exact le_trans (hstep (2 + k) (by omega)) ih
  have hxpos : ∀ k, (0 : ℚ) < x (2 + k) := by
    intro k
    induction k with
    | zero =>
      show (0 : ℚ) < x 2
      rw [hx2]
      norm_num
    | succ k ih =>
      have hsucc : x (2 + (k + 1)) = x (2 + k) + E (2 + k + 1) := hx (2 + k)
      rw [hsucc]
      linarith [ih, hE (2 + k + 1)]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 + k := ⟨m - 2, by omega⟩
  have hΨm := hΨ k
  have hμE : (0 : ℚ) < (12950 / 2297 : ℚ) * E (2 + k + 1) :=
    mul_pos (by norm_num) (hE _)
  have hlt : x (2 + k) < (24975 / 9188 : ℚ) * y (2 + k) := by
    linarith [hΨm, hμE]
  rw [lt_div_iff₀ (hxpos k)]
  nlinarith [hlt]

#print axioms collision_ratio_gt

end CollatzConjecture.CollisionRatioBound
