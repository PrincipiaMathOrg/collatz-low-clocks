import Collatz.Community.Ledger.SyracEnergyGrowth

/-!
# The halving lemma for affine collision densities of the Syracuse law

`h n x = 3ⁿ · P(Syrac(ℤ/3ⁿ) = x mod 3ⁿ)` is `TaoDensity.h`. For `a X : ℕ` put
`J k a X = 3⁻ᵏ ∑_{x<3ᵏ} h k x · h k (a x + X) = 3ᵏ · P(W′ ≡ a W + X mod 3ᵏ)` (`W, W′` iid
Syracuse), the box-level collision density of `z ↦ a z + X` (struct-slowmode, critic-291
convention; the slice/Fourier context is n-a787a152ab).

* `halving_identity` (exact, `k = j+1 ≥ 1`):
  `J (j+1) (2a) X = ½ J (j+1) a X + 3^{-(j+1)} ∑_x G j x · h (j+1) (2a x + X)`,
  from the landed one-step recursion `h (j+1) y = ½ h (j+1) (2y) + G j y` and the bijection
  `x ↦ 2x` mod `3^{j+1}`.
* `halving` (struct-slowmode item 4, confirmed by critic-291 (1)): if `3 ∣ a + X` then
  `J (j+1) (2a) X = ½ J (j+1) a X`. The input term `G j x` lives on `x ≡ 2 (3)`, where
  `2a x + X ≡ a + X ≡ 0 (3)`, and the Syracuse law gives no mass to multiples of 3.
-/

namespace CollatzConjecture.Ceiling.SyracHalving
open Finset
open CollatzConjecture.TaoDensity hiding E
open CollatzConjecture.Ceiling.IntegerTritTrace CollatzConjecture.Ceiling.SyracEnergyGrowth

/-- `J k a X = 3⁻ᵏ ∑_{x<3ᵏ} h k x · h k (a x + X) = 3ᵏ P(W′ ≡ a W + X mod 3ᵏ)`. -/
noncomputable def J (k a X : ℕ) : ℝ := (∑ x ∈ range (3 ^ k), h k x * h k (a * x + X)) / 3 ^ k

lemma h_affine_mod (n a X x : ℕ) : h n (a * (x % 3 ^ n) + X) = h n (a * x + X) := by
  rw [← h_reduce n (a * x + X), ← h_reduce n (a * (x % 3 ^ n) + X)]
  congr 1
  simp [Nat.add_mod, Nat.mul_mod]

/-- Exact half-step identity for `J`. -/
theorem halving_identity (j a X : ℕ) :
    J (j + 1) (2 * a) X = 1 / 2 * J (j + 1) a X
      + (∑ x ∈ range (3 ^ (j + 1)), G j x * h (j + 1) (2 * a * x + X)) / 3 ^ (j + 1) := by
  unfold J
  have hs : ∑ x ∈ range (3 ^ (j + 1)), h (j + 1) x * h (j + 1) (2 * a * x + X)
      = 1 / 2 * ∑ x ∈ range (3 ^ (j + 1)), h (j + 1) (2 * x) * h (j + 1) (a * (2 * x) + X)
        + ∑ x ∈ range (3 ^ (j + 1)), G j x * h (j + 1) (2 * a * x + X) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [step j x, show a * (2 * x) = 2 * a * x by ring]; ring
  have ha : ∑ x ∈ range (3 ^ (j + 1)), h (j + 1) (2 * x) * h (j + 1) (a * (2 * x) + X)
      = ∑ x ∈ range (3 ^ (j + 1)), h (j + 1) x * h (j + 1) (a * x + X) := by
    have := sum_affine (j + 1) 2 0 (by norm_num)
      (fun y => h (j + 1) y * h (j + 1) (a * y + X))
      (fun x => by rw [h_reduce, h_affine_mod])
    simpa using this
  rw [hs, ha]; ring

/-- **Halving lemma** (struct-slowmode item 4; critic-291 (1)): if `3 ∣ a + X` then
`J k (2a) X = ½ J k a X` for every `k ≥ 1`. -/
theorem halving (j a X : ℕ) (haX : 3 ∣ a + X) :
    J (j + 1) (2 * a) X = 1 / 2 * J (j + 1) a X := by
  rw [halving_identity]
  have : ∑ x ∈ range (3 ^ (j + 1)), G j x * h (j + 1) (2 * a * x + X) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    unfold G
    split_ifs with hx
    · obtain ⟨q, rfl⟩ : ∃ q, x = 3 * q + 2 := ⟨x / 3, by omega⟩
      have e : 2 * a * (3 * q + 2) + X = 3 * (2 * a * q + a) + (a + X) := by ring
      rw [h_three j _ (by rw [e]; exact dvd_add (dvd_mul_right _ _) haX), mul_zero]
    · rw [zero_mul]
  rw [this, zero_div, add_zero]

/-- Iterated form: if `3 ∣ a + X` then `J k (2a) X ≤ J k a X` (both are nonnegative). -/
theorem halving_le (j a X : ℕ) (haX : 3 ∣ a + X) :
    J (j + 1) (2 * a) X ≤ J (j + 1) a X := by
  rw [halving j a X haX]
  have : 0 ≤ J (j + 1) a X :=
    div_nonneg (sum_nonneg fun _ _ => mul_nonneg (h_nonneg _ _) (h_nonneg _ _)) (by positivity)
  linarith

end CollatzConjecture.Ceiling.SyracHalving
