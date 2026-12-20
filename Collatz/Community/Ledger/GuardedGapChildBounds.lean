import Collatz.Ledger.MixedResiduesMore

/-!
# Guarded gap graph: child ratio bounds and parity congruence (n-1b967c5a34)

Deterministic inputs to the guarded-gap absorption argument of n-1b967c5a34.

A gap is `(d, g) : ℕ × ℤ` with ratio `r (d, g) = g / 3^d`. Its two children are
* `g` even: `A = (d, g/2)`, `B = (d, (3g + 1 - 3^d)/2)`;
* `g` odd: `A = (d + 1, (3g + 1)/2)`, and `B = (d - 1, (g - 3^(d-1))/2)` for `d ≥ 1`,
  `B = (1, (1 - 3g)/2)` for `d = 0`.

* `childA_r`: `|r A| ≤ |r|/2 + 1/6`;
* `childB_r`: `|r B| ≤ (3|r| + 1)/2`;
* `parity_congruence`: if `X, Y` have the same shortcut parities for `n` steps, then
  `X ≡ Y [MOD 2^n]`.

The square-root drift, the ratio bounds and the even-run coset count are not proved here, and
neither is any probabilistic statement.
-/

namespace CollatzConjecture.GuardedGapChildBounds

/-- First child of a gap. -/
def childA : ℕ × ℤ → ℕ × ℤ
  | (d, g) => if g % 2 = 0 then (d, g / 2) else (d + 1, (3 * g + 1) / 2)

/-- Second child of a gap. -/
def childB : ℕ × ℤ → ℕ × ℤ
  | (d, g) =>
    if g % 2 = 0 then (d, (3 * g + 1 - 3 ^ d) / 2)
    else if d = 0 then (1, (1 - 3 * g) / 2) else (d - 1, (g - 3 ^ (d - 1)) / 2)

/-- The ratio `g / 3^d` of a gap. -/
def r (p : ℕ × ℤ) : ℚ := p.2 / 3 ^ p.1

theorem childA_r (d : ℕ) (g : ℤ) : |r (childA (d, g))| ≤ |r (d, g)| / 2 + 1 / 6 := by
  have hq : (0 : ℚ) < 3 ^ d := by positivity
  have ht : (1 : ℚ) / 3 ^ d ≤ 1 := (div_le_one hq).mpr (one_le_pow₀ (by norm_num))
  have ht0 : (0 : ℚ) < 1 / 3 ^ d := by positivity
  have hx1 := le_abs_self ((g : ℚ) / 3 ^ d)
  have hx2 := neg_abs_le ((g : ℚ) / 3 ^ d)
  simp only [childA, r]
  split_ifs with h
  · have e : ((g / 2 : ℤ) : ℚ) / 3 ^ d = (g / 3 ^ d) / 2 := by
      rw [Int.cast_div (by omega) (by norm_num)]; push_cast; ring
    rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have e : (((3 * g + 1) / 2 : ℤ) : ℚ) / 3 ^ (d + 1) = (g / 3 ^ d) / 2 + (1 / 3 ^ d) / 6 := by
      rw [Int.cast_div (by omega) (by norm_num)]; push_cast; field_simp; ring
    rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem childB_r (d : ℕ) (g : ℤ) : |r (childB (d, g))| ≤ (3 * |r (d, g)| + 1) / 2 := by
  have hq : (0 : ℚ) < 3 ^ d := by positivity
  have ht : (1 : ℚ) / 3 ^ d ≤ 1 := (div_le_one hq).mpr (one_le_pow₀ (by norm_num))
  have ht0 : (0 : ℚ) < 1 / 3 ^ d := by positivity
  have hx1 := le_abs_self ((g : ℚ) / 3 ^ d)
  have hx2 := neg_abs_le ((g : ℚ) / 3 ^ d)
  simp only [childB, r]
  split_ifs with h hd
  · have h3 : (3 : ℤ) ^ d % 2 = 1 := Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
    have e : (((3 * g + 1 - 3 ^ d) / 2 : ℤ) : ℚ) / 3 ^ d =
        3 / 2 * (g / 3 ^ d) + (1 / 3 ^ d) / 2 - 1 / 2 := by
      rw [Int.cast_div (by omega) (by norm_num)]; push_cast; field_simp <;> ring
    rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · subst hd
    have e : (((1 - 3 * g) / 2 : ℤ) : ℚ) / 3 ^ 1 = 1 / 6 - (g / 3 ^ 0) / 2 := by
      rw [Int.cast_div (by omega) (by norm_num)]; push_cast; ring
    rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h3 : (3 : ℤ) ^ e % 2 = 1 := Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
    have e1 : (((g - 3 ^ e) / 2 : ℤ) : ℚ) / 3 ^ e = 3 / 2 * (g / 3 ^ (e + 1)) - 1 / 2 := by
      rw [Int.cast_div (by omega) (by norm_num)]; push_cast; field_simp; ring
    rw [e1]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Equal shortcut parities for `n` steps force congruence modulo `2^n`. -/
theorem parity_congruence (n : ℕ) : ∀ X Y : ℕ,
    (∀ j < n, shortcutStep^[j] X % 2 = shortcutStep^[j] Y % 2) → X ≡ Y [MOD 2 ^ n] := by
  induction n with
  | zero => intro X Y _; simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    intro X Y h
    have h0 : X % 2 = Y % 2 := h 0 (by omega)
    have hS : shortcutStep X ≡ shortcutStep Y [MOD 2 ^ n] := ih _ _ fun j hj => by
      simpa only [Function.iterate_succ_apply] using h (j + 1) (by omega)
    rw [Nat.modEq_iff_dvd] at hS ⊢
    unfold shortcutStep at hS
    rcases Nat.mod_two_eq_zero_or_one X with hx | hx
    · rw [if_pos (Nat.even_iff.mpr hx), if_pos (Nat.even_iff.mpr (by omega))] at hS
      push_cast at hS ⊢
      obtain ⟨k, hk⟩ := hS
      have e : (Y : ℤ) - X = 2 * (2 ^ n * k) := by rw [← hk]; omega
      exact ⟨k, by rw [e, pow_succ]; ring⟩
    · rw [if_neg (Nat.not_even_iff.mpr hx), if_neg (Nat.not_even_iff.mpr (by omega))] at hS
      push_cast at hS ⊢
      obtain ⟨k, hk⟩ := hS
      have e : 3 * ((Y : ℤ) - X) = 2 * (2 ^ n * k) := by rw [← hk]; omega
      have h23 : IsCoprime ((2 : ℤ) ^ (n + 1)) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
      exact h23.dvd_of_dvd_mul_right ⟨k, by rw [pow_succ]; linear_combination e⟩

end CollatzConjecture.GuardedGapChildBounds
