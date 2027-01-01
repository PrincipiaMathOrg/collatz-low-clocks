import Mathlib
import Collatz.Community.Ledger.CycleEquation

/-!
# The carry depends only on the residue mod `2^ℓ`

`shift`: `oddCount ℓ (x + 2^ℓ w) = oddCount ℓ x` and `carry ℓ (x + 2^ℓ w) = carry ℓ x`.
`cycle_div`: for a periodic point, `(2^p - 3^K) ∣ carry p (x % 2^p)` and
`x (2^p - 3^K) = carry p (x % 2^p)`: a cycle element is determined by its residue mod `2^p`
(its parity vector), as `x = carry / (2^p - 3^K)` — the Böhm–Sontacchi parametrisation.
-/

namespace CollatzConjecture.CarryResidue


open CollatzConjecture.SignedPrefixGate CollatzConjecture.CycleEquation

theorem step_shift (x w P : ℕ) :
    shortcutStep (x + 2 * P * w) =
      shortcutStep x + P * (if Even x then w else 3 * w) := by
  rcases Nat.mod_two_eq_zero_or_one x with hz | hz
  · have he : Even x := Nat.even_iff.mpr hz
    have hz' : (x + 2 * P * w) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_assoc, Nat.mul_mod_right]; omega
    rw [TenHalvingMerger.step_of_even hz', TenHalvingMerger.step_of_even hz, if_pos he]
    have : x + 2 * P * w = 2 * (x / 2 + P * w) := by
      rw [mul_add, ← mul_assoc]; omega
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  · have hne : ¬ Even x := by rw [Nat.even_iff]; omega
    have hz' : (x + 2 * P * w) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_assoc, Nat.mul_mod_right]; omega
    rw [TenHalvingMerger.step_of_odd hz', TenHalvingMerger.step_of_odd hz, if_neg hne]
    have h3 : 3 * (x + 2 * P * w) + 1 = (3 * x + 1) + 2 * (P * (3 * w)) := by ring
    rw [h3, Nat.add_mul_div_left _ _ (by norm_num)]

theorem even_shift (x w P : ℕ) : Even (x + 2 * P * w) ↔ Even x := by
  rw [Nat.even_add]
  have : Even (2 * P * w) := by rw [Nat.mul_assoc]; exact even_two_mul _
  tauto

theorem shift : ∀ ℓ x w : ℕ,
    oddCount ℓ (x + 2 ^ ℓ * w) = oddCount ℓ x ∧ carry ℓ (x + 2 ^ ℓ * w) = carry ℓ x
  | 0, x, w => by simp [oddCount, carry]
  | ℓ + 1, x, w => by
    have e : 2 ^ (ℓ + 1) * w = 2 * 2 ^ ℓ * w := by ring
    have hs := step_shift x w (2 ^ ℓ)
    have hev := even_shift x w (2 ^ ℓ)
    obtain ⟨h1, h2⟩ := shift ℓ (shortcutStep x) (if Even x then w else 3 * w)
    rw [e, oddCount, oddCount, carry, carry, hs, h1, h2]
    by_cases he : Even x
    · simp only [he, hev, if_true, and_self]
    · simp only [he, hev, if_false, and_self]

theorem shift_mod (ℓ x : ℕ) :
    oddCount ℓ x = oddCount ℓ (x % 2 ^ ℓ) ∧ carry ℓ x = carry ℓ (x % 2 ^ ℓ) := by
  have := shift ℓ (x % 2 ^ ℓ) (x / 2 ^ ℓ)
  rwa [Nat.mod_add_div] at this

theorem cycle_div {p x : ℕ} (hx : shortcutStep^[p] x = x) :
    (x : ℤ) * (2 ^ p - 3 ^ oddCount p (x % 2 ^ p)) = carry p (x % 2 ^ p) := by
  have h := cycle_eq hx
  obtain ⟨h1, h2⟩ := shift_mod p x
  rwa [h1, h2] at h

end CollatzConjecture.CarryResidue
