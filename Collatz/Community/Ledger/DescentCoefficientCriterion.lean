import Collatz.Community.Ledger.DescentDensityOne

/-! # A contracting coefficient gives a smaller-start merger for large starts

If the affine coefficient of the first `h` shortcut steps of the actual start `n`
is below `2^h`, and `n` exceeds `2^h` times that coefficient, then the `h`-th
shortcut iterate is a smaller positive start on the orbit of `n`. In contrast with
`meetsSmaller_of_shortShortcutDescent`, the hypothesis is on `n` itself and not on
its canonical residue, at an arbitrary depth.
-/

namespace CollatzConjecture
namespace DescentDensity

open Function

theorem shortcutIterate_lt_of_slope_lt {h n : ℕ} (hs : shortcutSlope h n < 2 ^ h)
    (hn : 2 ^ h * shortcutSlope h n < n) : shortcutStep^[h] n < n := by
  have hb := two_pow_mul_shortcutIterate_le h n
  have h1 : (shortcutSlope h n + 1) * n ≤ 2 ^ h * n := Nat.mul_le_mul_right n hs
  have r1 : (shortcutSlope h n + 1) * n = shortcutSlope h n * n + n := by ring
  have r2 : shortcutSlope h n * (n + 2 ^ h) =
      shortcutSlope h n * n + 2 ^ h * shortcutSlope h n := by ring
  have h2 : 2 ^ h * shortcutStep^[h] n < 2 ^ h * n := by
    rw [r2] at hb
    omega
  exact Nat.lt_of_mul_lt_mul_left h2

theorem meetsSmaller_of_slope_lt {h n : ℕ} (hs : shortcutSlope h n < 2 ^ h)
    (hn : 2 ^ h * shortcutSlope h n < n) : MeetsSmaller n := by
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate h n
  refine ⟨shortcutStep^[h] n, i, 0, ?_, shortcutIterate_lt_of_slope_lt hs hn, hi⟩
  rw [← hi]
  exact iterate_collatzStep_pos hpos i

/-- In terms of the odd-input count: `3^(odd count) < 2^h` and `n > 6^h` suffice. -/
theorem meetsSmaller_of_oddCount_pow_lt {h n : ℕ}
    (hs : 3 ^ shortcutOddCount h n < 2 ^ h) (hn : 6 ^ h < n) : MeetsSmaller n := by
  apply meetsSmaller_of_slope_lt (h := h)
  · rw [shortcutSlope_eq_three_pow]
    exact hs
  · rw [shortcutSlope_eq_three_pow]
    have h3 : 3 ^ shortcutOddCount h n ≤ 3 ^ h := by
      have hle : shortcutOddCount h n ≤ h := by
        by_contra hc
        have : 3 ^ h ≤ 3 ^ shortcutOddCount h n :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h23 : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by norm_num) h
        omega
      exact Nat.pow_le_pow_right (by norm_num) hle
    have h6 : 2 ^ h * 3 ^ h = 6 ^ h := by
      rw [← mul_pow]
      norm_num
    calc 2 ^ h * 3 ^ shortcutOddCount h n ≤ 2 ^ h * 3 ^ h := Nat.mul_le_mul_left _ h3
      _ = 6 ^ h := h6
      _ < n := hn

end DescentDensity
end CollatzConjecture
