import Mathlib

namespace CollatzConjecture.PoleThreeAdicFilter

/-- Conditional core for the pole reduction + 3-adic filter.
Pole configs A-D, T, C and the alpha<=5 certificate are not supplied
in the part/thread, so they are explicit inputs. Proved exactly: the
integrality filter arithmetic -- N = 2^i * T - C satisfies
N % 3^k = (2^i * T - C) % 3^k in ZMod (3^k); if the filter value is
nonzero mod 3^k then N is not divisible by 3^k; and alpha <= 5 gives
3^alpha <= 243. -/
theorem filter_mod {i T C k : ℕ} :
    ((2 ^ i * T - C : ℤ) : ZMod (3 ^ k)) =
      (2 : ZMod (3 ^ k)) ^ i * T - C := by
  push_cast
  ring

theorem not_dvd_of_filter_ne {N k : ℕ} (h : (N : ZMod (3 ^ k)) ≠ 0) :
    ¬ 3 ^ k ∣ N := by
  rintro ⟨q, rfl⟩
  apply h
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem alpha_bound {alpha : ℕ} (h : alpha ≤ 5) : 3 ^ alpha ≤ 243 := by
  calc 3 ^ alpha ≤ 3 ^ 5 := Nat.pow_le_pow_right (by norm_num) h
    _ = 243 := by norm_num

theorem zero_matches {mcount alpha : ℕ} (h : alpha ≤ 5)
    (hm : mcount = 0) : mcount = 0 ∧ 3 ^ alpha ≤ 243 :=
  ⟨hm, alpha_bound h⟩

end CollatzConjecture.PoleThreeAdicFilter
