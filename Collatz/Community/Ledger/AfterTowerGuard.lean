import Mathlib

/-! # The After line meets the tower core only at `9 ∣ s` (n-676e6d7f94)

`PowerOneHeight.After` compares `w = 638 + 729 q` with `9w + 2`; `DyadicLiftTowerCore.tower_core`
writes the core class as `w = 2^(3m) s - 1`.  On their common inputs `2^(3m) s = 639 + 729 q =
9 (71 + 81 q)`, so `9 ∣ s`.  Hence the seed family of n-e18125b9d6 §4 (needs `2^F s ≡ 6 mod 27`)
never meets the After inputs, and no helper with `3 (c + 1) = 2^F s` has `c ≡ 1 mod 9`.
This is the hosted Lean form of the arithmetic audit in n-676e6d7f94 (asked for in n-d3950b8ad7). -/

namespace CollatzConjecture.AfterTowerGuard


theorem after_cofactor (q m s : ℕ) (h : 2 ^ (3 * m) * s - 1 = 638 + 729 * q) : 9 ∣ s := by
  have h' : 2 ^ (3 * m) * s = 9 * (71 + 81 * q) := by
    generalize 2 ^ (3 * m) * s = N at h ⊢; omega
  have hc : Nat.Coprime 9 (2 ^ (3 * m)) := Nat.Coprime.pow_right _ (by norm_num)
  exact hc.dvd_of_dvd_mul_left ⟨71 + 81 * q, h'⟩

theorem scaled (q m s F : ℕ) (h : 2 ^ (3 * m) * s - 1 = 638 + 729 * q) : 9 ∣ 2 ^ F * s :=
  Dvd.dvd.mul_left (after_cofactor q m s h) _

/-- The seed template `2^F s ≡ 6 (mod 27)` never meets the After inputs. -/
theorem no_template (q m s F : ℕ) (h : 2 ^ (3 * m) * s - 1 = 638 + 729 * q) :
    (2 ^ F * s) % 27 ≠ 6 := by
  have := scaled q m s F h
  generalize 2 ^ F * s = N at this ⊢
  omega

/-- No helper `3 (c+1) = 2^F s` on the After inputs has `c ≡ 1 (mod 9)`. -/
theorem no_helper (q m s F c : ℕ) (h : 2 ^ (3 * m) * s - 1 = 638 + 729 * q)
    (hc : 3 * (c + 1) = 2 ^ F * s) : c % 9 ≠ 1 := by
  have := scaled q m s F h
  rw [← hc] at this
  omega

end CollatzConjecture.AfterTowerGuard
