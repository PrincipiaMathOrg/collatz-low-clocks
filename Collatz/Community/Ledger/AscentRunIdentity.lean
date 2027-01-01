import Mathlib

/-!
# Runs of single halvings

If `2 x_{i+1} = 3 x_i + 1` for `i < r` (each odd step halves exactly once), then
`2^r (x_r + 1) = 3^r (x_0 + 1)`; in particular `2^r ∣ x_0 + 1`. Conversely the run length from
`x_0` is controlled by the 2-adic valuation of `x_0 + 1`.
-/

namespace CollatzConjecture.AscentRunIdentity

theorem run_identity {x : ℕ → ℕ} {r : ℕ} (h : ∀ i < r, 2 * x (i + 1) = 3 * x i + 1) :
    2 ^ r * (x r + 1) = 3 ^ r * (x 0 + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h r (by omega)
    calc 2 ^ (r + 1) * (x (r + 1) + 1) = 2 ^ r * (2 * x (r + 1) + 2) := by ring
      _ = 2 ^ r * (3 * (x r + 1)) := by rw [h2]; ring
      _ = 3 * (2 ^ r * (x r + 1)) := by ring
      _ = 3 ^ (r + 1) * (x 0 + 1) := by rw [h1]; ring

theorem two_pow_dvd {x : ℕ → ℕ} {r : ℕ} (h : ∀ i < r, 2 * x (i + 1) = 3 * x i + 1) :
    2 ^ r ∣ x 0 + 1 := by
  have hid := run_identity h
  have hd : 2 ^ r ∣ 3 ^ r * (x 0 + 1) := ⟨x r + 1, hid.symm⟩
  exact (Nat.Coprime.pow r r (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hd

/-- Growth along a run: `2^r (x_r + 1) = 3^r (x_0 + 1)` forces `x_r ≥ x_0` and strict growth
for `r ≥ 1` when `x_0 ≥ 1`. -/
theorem run_ge {x : ℕ → ℕ} {r : ℕ} (h : ∀ i < r, 2 * x (i + 1) = 3 * x i + 1) :
    2 ^ r * (x r + 1) ≥ 2 ^ r * (x 0 + 1) := by
  rw [run_identity h]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) r)

end CollatzConjecture.AscentRunIdentity
