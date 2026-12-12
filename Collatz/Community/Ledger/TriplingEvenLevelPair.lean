import Mathlib
import Collatz.Community.Ledger.TriplingPostCenterMismatch

/-!
# Even-level entrance pairing for the post-center fair-bit chain

From a mismatch (odd offset `z`) at an odd level `D ≥ 3`, the two children enter the even levels
`D+1` and `D-1`. If `z ≡ 3 mod 4` both entry offsets are odd (valuation 0); if `z ≡ 1 mod 4`
one entry offset has 2-adic valuation exactly 1 and the other at least 2. Findings n-0a9f414eb8.
-/

namespace CollatzConjecture.TriplingEvenLevelPair

open CollatzConjecture.TriplingPostCenterMismatch

theorem three_pow_even_mod8 (k : ℕ) : (3 : ℤ) ^ (2 * k) % 8 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    norm_num [Int.mul_emod, ih]

theorem even_level_pair (D : ℕ) (hD : D % 2 = 1) (hD3 : 3 ≤ D) (z : ℤ) (hz : z % 2 = 1) :
    (child (D, z) false).1 = D + 1 ∧ (child (D, z) true).1 = D - 1 ∧
    (z % 4 = 3 → (child (D, z) false).2 % 2 = 1 ∧ (child (D, z) true).2 % 2 = 1) ∧
    (z % 4 = 1 →
      ((child (D, z) false).2 % 4 = 2 ∧ (child (D, z) true).2 % 4 = 0) ∨
      ((child (D, z) false).2 % 4 = 0 ∧ (child (D, z) true).2 % 4 = 2)) := by
  have hD0 : D ≠ 0 := by omega
  have hD1 : D - 1 ≠ 0 := by omega
  obtain ⟨k, hk⟩ : ∃ k, D - 1 = 2 * k := ⟨(D - 1) / 2, by omega⟩
  have h8 : (3 : ℤ) ^ (D - 1) % 8 = 1 := by rw [hk]; exact three_pow_even_mod8 k
  have hz' : ¬ z % 2 = 0 := by omega
  have cf : child (D, z) false = (D + 1, (3 * z + 1) / 2) := by
    simp [child, hz']
  have ct : child (D, z) true = (D - 1, (z - 3 ^ (D - 1)) / 2) := by
    simp [child, hz', hD0, hD1]
  rw [cf, ct]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro h4
    constructor <;> omega
  · intro h4
    have : z % 8 = 1 ∨ z % 8 = 5 := by omega
    rcases this with h | h
    · left; constructor <;> omega
    · right; constructor <;> omega

#print axioms even_level_pair

end CollatzConjecture.TriplingEvenLevelPair
