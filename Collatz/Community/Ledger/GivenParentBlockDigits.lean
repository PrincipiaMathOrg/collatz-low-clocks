import Mathlib

/-! # Doubling counts inside `inverse_prefix` blocks (n-b7b10cd6d8, tail estimate)

Each block of `TriplingSparseUpperReceiver.inverse_prefix` picks `d ≤ 5` with
`2^d x ≡ 2 (mod 9)` and moves to `b = (2^(d+1) x - 1)/3`. After the first block the centre
satisfies `b ≡ 1 (mod 3)`, and then `d` is determined by `b mod 9`: `d = 1, 5, 3` for
`b ≡ 1, 4, 7`. Only odd `d` occur, which is the source of the per-block factor of the note. -/

namespace CollatzConjecture.GivenParentBlockDigits

/-- For a unit residue `r` mod 9 the doubling count `d < 6` with `2^d r ≡ 2 (mod 9)` is unique. -/
theorem d_unique : ∀ r : Fin 9, r.val % 3 ≠ 0 → ∀ d d' : Fin 6,
    2 ^ d.val * r.val % 9 = 2 → 2 ^ d'.val * r.val % 9 = 2 → d = d' := by
  decide +kernel

/-- The doubling count on the residues `≡ 1 (mod 3)`. -/
theorem d_of_one_mod_three (x : ℕ) :
    (x % 9 = 1 → 2 ^ 1 * x % 9 = 2) ∧ (x % 9 = 4 → 2 ^ 5 * x % 9 = 2) ∧
      (x % 9 = 7 → 2 ^ 3 * x % 9 = 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> norm_num <;> omega

/-- After a block the new centre is `≡ 1 (mod 3)`. -/
theorem next_centre_one (a : ℕ) (ha : a % 9 = 2) : ((2 * a - 1) / 3) % 3 = 1 := by
  omega

/-- On centres `≡ 1 (mod 3)` the doubling count is odd: it is `1`, `3` or `5`. -/
theorem d_odd (x : ℕ) (hx : x % 3 = 1) (d : ℕ) (hd : d < 6) (h2 : 2 ^ d * x % 9 = 2) :
    d = 1 ∨ d = 3 ∨ d = 5 := by
  interval_cases d <;> norm_num at h2 ⊢ <;> omega

end CollatzConjecture.GivenParentBlockDigits
