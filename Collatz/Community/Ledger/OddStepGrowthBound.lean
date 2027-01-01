import Mathlib

/-!
# Growth of `x + 1` along odd steps

If `2^(e i) x (i+1) = 3 x i + 1` with every `e i ≥ 1`, then `2^j (x_j + 1) ≤ 3^j (x_0 + 1)`:
each step multiplies `x + 1` by at most `3/2`, with equality exactly for single halvings
(`AscentRunIdentity`). Used in Rossi n-5f80078fa9 §3 (`x_j + 1 ≤ (3/2)^j (m + 1)`).
-/

namespace CollatzConjecture.OddStepGrowthBound

theorem step_bound {x x' e : ℕ} (he : 1 ≤ e) (h : 2 ^ e * x' = 3 * x + 1) :
    2 * (x' + 1) ≤ 3 * (x + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have : 2 * x' ≤ 3 * x + 1 := by
    calc 2 * x' ≤ 2 * (2 ^ k * x') := by nlinarith
      _ = 2 ^ (1 + k) * x' := by ring
      _ = 3 * x + 1 := h
  omega

theorem growth {x e : ℕ → ℕ} {j : ℕ} (he : ∀ i < j, 1 ≤ e i)
    (h : ∀ i < j, 2 ^ e i * x (i + 1) = 3 * x i + 1) :
    2 ^ j * (x j + 1) ≤ 3 ^ j * (x 0 + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (fun i hi => he i (by omega)) (fun i hi => h i (by omega))
    have h2 := step_bound (he j (by omega)) (h j (by omega))
    calc 2 ^ (j + 1) * (x (j + 1) + 1) = 2 ^ j * (2 * (x (j + 1) + 1)) := by ring
      _ ≤ 2 ^ j * (3 * (x j + 1)) := Nat.mul_le_mul_left _ h2
      _ = 3 * (2 ^ j * (x j + 1)) := by ring
      _ ≤ 3 * (3 ^ j * (x 0 + 1)) := Nat.mul_le_mul_left _ h1
      _ = 3 ^ (j + 1) * (x 0 + 1) := by ring

end CollatzConjecture.OddStepGrowthBound
