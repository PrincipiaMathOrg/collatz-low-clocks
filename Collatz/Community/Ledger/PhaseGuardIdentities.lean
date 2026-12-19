import Mathlib

/-! Phase-guard identities (delegate lean-c072815a9d09).

Abstract exact identities only: Dobrushin overlap
`∑ min (p y) (q y) = 1 - (1/2) ∑ |p y - q y|` for probability
rows, overlap in `[0,1]` under pointwise nonnegativity, and
the chi-square variance identity
`∑ q i (L i - 1)^2 = (∑ q i (L i)^2) - 1` for weights
summing to `1` with `∑ q i L i = 1`. Persistence is not
established and no concrete kernel is asserted; identifying
rows/weights with the residual phase-averaging consumer is
owed. Nothing here proves StepOnS or Collatz. -/

namespace CollatzConjecture.PhaseGuardIdentities

open Finset

/-- `min a b = (a + b - |a - b|) / 2`. -/
theorem min_eq (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

/-- (1) Dobrushin overlap equals `1 - TV`. -/
theorem overlap_eq_one_sub_tv {n : ℕ} (p q : Fin n → ℝ)
    (hp : (∑ y, p y) = 1) (hq : (∑ y, q y) = 1) :
    (∑ y, min (p y) (q y))
      = 1 - (1 / 2) * ∑ y, |p y - q y| := by
  have h : (∑ y, min (p y) (q y))
      = ∑ y, ((p y + q y - |p y - q y|) / 2) :=
    Finset.sum_congr rfl (fun y _ => min_eq (p y) (q y))
  rw [h, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hp, hq]
  ring

/-- (2) Overlap lies in `[0,1]` for nonnegative probability
rows. -/
theorem overlap_mem_Icc {n : ℕ} (p q : Fin n → ℝ)
    (hp0 : ∀ y, 0 ≤ p y) (hq0 : ∀ y, 0 ≤ q y)
    (hp : (∑ y, p y) = 1) (hq : (∑ y, q y) = 1) :
    0 ≤ (∑ y, min (p y) (q y))
      ∧ (∑ y, min (p y) (q y)) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg
      (fun y _ => le_min (hp0 y) (hq0 y))
  · calc (∑ y, min (p y) (q y)) ≤ ∑ y, p y :=
          Finset.sum_le_sum (fun y _ => min_le_left _ _)
      _ = 1 := hp

/-- (3) Chi-square variance identity. -/
theorem chi2_variance {n : ℕ} (q L : Fin n → ℝ)
    (hq : (∑ i, q i) = 1) (hL : (∑ i, q i * L i) = 1) :
    (∑ i, q i * (L i - 1) ^ 2)
      = (∑ i, q i * (L i) ^ 2) - 1 := by
  have h : (∑ i, q i * (L i - 1) ^ 2)
      = ∑ i, (q i * (L i) ^ 2 - 2 * (q i * L i) + q i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hL, hq]
  ring

end CollatzConjecture.PhaseGuardIdentities
