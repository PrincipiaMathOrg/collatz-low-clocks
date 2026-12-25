import Mathlib
import Collatz.Community.Ledger.AffineSignedMoments

/-!
# Cylinders are affine, so block moments are exact inside the bit budget

`T = shortcutStep`. `T^σ (b + 2^σ s) = T^σ b + 3^(oddCount σ b) s` (Terras). Hence for every `b`, `σ`, `ℓ`,
the block of length `ℓ` starting at step `σ` has `∑_{s<2^ℓ} W^2 = ℓ 2^ℓ` over the inputs
`b + 2^σ s`, `s < 2^ℓ` (n-803535455d).
-/

namespace CollatzConjecture.CylinderBlockMoments

open Finset Function CollatzConjecture.SignedPrefixGate

theorem oc_succ (n x : ℕ) : oddCount (n + 1) x = oddCount n (shortcutStep x) + x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [oddCount, if_pos (Nat.even_iff.mpr h)]; omega
  · have ne : ¬ Even x := by rw [Nat.even_iff]; omega
    rw [oddCount, if_neg ne]; omega

theorem step_affine (b B : ℕ) :
    shortcutStep (b + 2 * B) = shortcutStep b + 3 ^ (b % 2) * B := by
  rcases Nat.mod_two_eq_zero_or_one b with h | h
  · have h' : (b + 2 * B) % 2 = 0 := by omega
    rw [TenHalvingMerger.step_of_even h', TenHalvingMerger.step_of_even h, h, pow_zero, one_mul]
    omega
  · have h' : (b + 2 * B) % 2 = 1 := by omega
    rw [TenHalvingMerger.step_of_odd h', TenHalvingMerger.step_of_odd h, h, pow_one]
    omega

theorem cyl_affine : ∀ (σ b s : ℕ),
    shortcutStep^[σ] (b + 2 ^ σ * s) = shortcutStep^[σ] b + 3 ^ (oddCount σ b) * s
  | 0, b, s => by simp [oddCount]
  | σ + 1, b, s => by
    rw [iterate_succ_apply, iterate_succ_apply, show 2 ^ (σ + 1) * s = 2 * (2 ^ σ * s) by ring,
      step_affine, show 3 ^ (b % 2) * (2 ^ σ * s) = 2 ^ σ * (3 ^ (b % 2) * s) by ring,
      cyl_affine σ, oc_succ, pow_add]
    ring

theorem cyl_W_sq (σ ℓ b : ℕ) :
    ∑ s ∈ range (2 ^ ℓ),
        (2 * (oddCount ℓ (shortcutStep^[σ] (b + 2 ^ σ * s)) : ℤ) - ℓ) ^ 2 = (ℓ : ℤ) * 2 ^ ℓ := by
  have hy : (3 ^ (oddCount σ b)) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  simp_rw [cyl_affine]
  exact AffineSignedMoments.sum_W_sq ℓ _ _ hy

theorem cyl_W (σ ℓ b : ℕ) :
    ∑ s ∈ range (2 ^ ℓ),
        (2 * (oddCount ℓ (shortcutStep^[σ] (b + 2 ^ σ * s)) : ℤ) - ℓ) = 0 := by
  have hy : (3 ^ (oddCount σ b)) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  simp_rw [cyl_affine]
  exact AffineSignedMoments.sum_W ℓ _ _ hy

end CollatzConjecture.CylinderBlockMoments
