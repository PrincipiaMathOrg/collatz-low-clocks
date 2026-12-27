import Mathlib
import Collatz.Community.Ledger.SteepCycleMin

/-!
# Every nontrivial cycle has `S < 2K`

For a finite set `A` of positive naturals mapped injectively into itself by `f` with
`3x+1 = 2^(e x) f x`: `Π(3x+1) = 2^S Π x`, and `3x + 1 ≤ 4x` with equality only at `x = 1`.
So if some state exceeds `1`, then `2^S < 4^K`, i.e. `S < 2K`. Together with `3^K < 2^S`
(`SteepCycleMin.lower`) this pins `K log₂3 < S < 2K`.
-/

namespace CollatzConjecture.CycleSlopeBelowTwo

open Finset

theorem slope_lt_two {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hpos : ∀ x ∈ A, 0 < x) (hbig : ∃ x ∈ A, 1 < x) :
    ∑ x ∈ A, e x < 2 * A.card := by
  have hP := SteepCycleMin.prod_identity hA injA he
  obtain ⟨y, hy, hy1⟩ := hbig
  have hlt : ∏ x ∈ A, (3 * x + 1) < ∏ x ∈ A, (4 * x) := by
    rw [← mul_prod_erase A (fun x => 3 * x + 1) hy, ← mul_prod_erase A (fun x => 4 * x) hy]
    have hp : 0 < ∏ x ∈ A.erase y, (4 * x) :=
      prod_pos (fun x hx => by have := hpos x (mem_of_mem_erase hx); omega)
    calc (3 * y + 1) * ∏ x ∈ A.erase y, (3 * x + 1)
        ≤ (3 * y + 1) * ∏ x ∈ A.erase y, (4 * x) :=
          Nat.mul_le_mul_left _ (prod_le_prod' (fun x hx => by
            have := hpos x (mem_of_mem_erase hx); omega))
      _ < (4 * y) * ∏ x ∈ A.erase y, (4 * x) := Nat.mul_lt_mul_of_pos_right (by omega) hp
  rw [hP, prod_mul_distrib, prod_const] at hlt
  have hPx : 0 < ∏ x ∈ A, x := prod_pos hpos
  have h2 : 2 ^ (∑ x ∈ A, e x) < 4 ^ A.card := by
    have : 2 ^ (∑ x ∈ A, e x) * ∏ x ∈ A, x < 4 ^ A.card * ∏ x ∈ A, x := hlt
    exact Nat.lt_of_mul_lt_mul_right this
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h2
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2

end CollatzConjecture.CycleSlopeBelowTwo
