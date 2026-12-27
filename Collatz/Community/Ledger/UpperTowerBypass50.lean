import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# The explicit 50-step upper tower bypass (part lean-f738fc4cfe88, note n-9c680c7521)

For `h ≥ 230`, odd `w`, `2^h w = 17 + 243 k` and `3^(h+2) w ≡ 1 + 2^49 (mod 2^50)`, put
`B = 10 + 144 k` and `x = 2^(h-20) w - 1`. Then `0 < x`, `196609 x < B` and
`T^[h+54] (9B - 1) = T^[h+30] x` for the shortcut map `T = shortcutStep`.

Proof. Two steps take `9B - 1 = 89 + 1296 k` to `67 + 972 k = 2^(h+2) w - 1`; the odd run
(`shortcutIterate_two_pow_mul_sub_one`) then reaches `U₁ - 1`, `U₁ = 3^(h+2) w`. The odd run from
`x` reaches `U₂ - 1`, `U₂ = 3^(h-20) w`, so `U₁ = 3^22 U₂`. The residue hypothesis fixes
`U₁ ≡ 1 + 2^49` and hence `U₂ ≡ c = 1095732433970217 (mod 2^50)`. By the affine shift
`shortcutIterate_add_two_pow_mul` the last 50 steps are `2 + 3 q₁` and `91620697232 + 3^23 q₂`
(`U₁ = 1 + 2^49 + 2^50 q₁`, `U₂ = c + 2^50 q₂`), and `U₁ = 3^22 U₂` makes them equal.
The two parity words of the note are the ones of `2^49` (one odd step) and of `c - 1`
(23 odd steps); they are checked by evaluation (`tail_upper`, `tail_lower`, `odd_upper`,
`odd_lower`).
-/

namespace CollatzConjecture.UpperTowerBypass50

open CollatzConjecture

theorem tail_upper : shortcutStep^[50] (2 ^ 49) = 2 := by decide +kernel

theorem odd_upper : shortcutOddCount 50 (2 ^ 49) = 1 := by decide +kernel

theorem tail_lower : shortcutStep^[50] 1095732433970216 = 91620697232 := by decide +kernel

theorem odd_lower : shortcutOddCount 50 1095732433970216 = 23 := by decide +kernel

/-- `3^22` is invertible mod `2^50`: the residue of `U` is forced. -/
theorem residue {U : ℕ} (h : (3 ^ 22 * U) % 2 ^ 50 = 1 + 2 ^ 49) :
    U % 2 ^ 50 = 1095732433970217 := by
  have e : 532782480548905 * 3 ^ 22 = 1 + 2 ^ 50 * 14849702606 := by norm_num
  have h1 : (532782480548905 * (3 ^ 22 * U)) % 2 ^ 50 = U % 2 ^ 50 := by
    rw [← mul_assoc, e, add_mul, one_mul, mul_assoc, Nat.add_mul_mod_self_left]
  rw [← h1, Nat.mul_mod, h]
  norm_num

/-- The two-step entry into the upper tower. -/
theorem entry (k : ℕ) : shortcutStep^[2] (9 * (10 + 144 * k) - 1) = 67 + 972 * k := by
  show shortcutStep (shortcutStep (9 * (10 + 144 * k) - 1)) = _
  rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega,
    shortcutStep_of_mod_two_eq_one (n := 89 + 1296 * k) (by omega),
    show (3 * (89 + 1296 * k) + 1) / 2 = 134 + 1944 * k by omega,
    shortcutStep_of_mod_two_eq_zero (n := 134 + 1944 * k) (by omega)]
  omega

/-- **The 50-step upper tower bypass** (n-9c680c7521). -/
theorem upper_tower_bypass {h w k : ℕ} (hh : 230 ≤ h) (hw : w % 2 = 1)
    (hv : 2 ^ h * w = 17 + 243 * k) (hres : (3 ^ (h + 2) * w) % 2 ^ 50 = 1 + 2 ^ 49) :
    0 < 2 ^ (h - 20) * w - 1 ∧ 196609 * (2 ^ (h - 20) * w - 1) < 10 + 144 * k ∧
      shortcutStep^[h + 54] (9 * (10 + 144 * k) - 1)
        = shortcutStep^[h + 30] (2 ^ (h - 20) * w - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 20 := ⟨h - 20, by omega⟩
  rw [Nat.add_sub_cancel]
  have hX : 2 ^ (m + 20) * w = 1048576 * (2 ^ m * w) := by rw [pow_add]; ring
  have h4 : 2 ^ (m + 22) * w = 4 * (2 ^ (m + 20) * w) := by
    rw [show m + 22 = m + 20 + 2 by ring, pow_add]; ring
  have hXge : 2 ≤ 2 ^ m * w := by
    have h2m : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ≤ 2 ^ m := h2m
      _ ≤ 2 ^ m * w := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega, by omega, ?_⟩
  -- the upper arm reaches `3^(m+22) w - 1`
  have hup : shortcutStep^[m + 20 + 54] (9 * (10 + 144 * k) - 1)
      = shortcutStep^[50] (3 ^ (m + 22) * w - 1) := by
    rw [show m + 20 + 54 = 50 + (m + 22) + 2 by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, entry, show 67 + 972 * k = 2 ^ (m + 22) * w - 1 by omega,
      shortcutIterate_two_pow_mul_sub_one]
  -- the lower arm reaches `3^m w - 1`
  have hlo : shortcutStep^[m + 20 + 30] (2 ^ m * w - 1) = shortcutStep^[50] (3 ^ m * w - 1) := by
    rw [show m + 20 + 30 = 50 + m by ring, Function.iterate_add_apply,
      shortcutIterate_two_pow_mul_sub_one]
  rw [hup, hlo]
  have hU : 3 ^ (m + 22) * w = 3 ^ 22 * (3 ^ m * w) := by rw [pow_add]; ring
  rw [show m + 20 + 2 = m + 22 by ring, hU] at hres
  rw [hU]
  generalize 3 ^ m * w = U at hres ⊢
  have hc := residue hres
  -- `U = c + 2^50 q₂`, `3^22 U = 1 + 2^49 + 2^50 q₁`
  obtain ⟨q2, hq2⟩ : ∃ q, U = 1095732433970217 + 2 ^ 50 * q :=
    ⟨U / 2 ^ 50, by rw [← hc]; exact (Nat.mod_add_div U _).symm⟩
  obtain ⟨q1, hq1⟩ : ∃ q, 3 ^ 22 * U = 1 + 2 ^ 49 + 2 ^ 50 * q :=
    ⟨3 ^ 22 * U / 2 ^ 50, by rw [← hres]; exact (Nat.mod_add_div _ _).symm⟩
  have e1 : U - 1 = 1095732433970216 + 2 ^ 50 * q2 := by
    rw [hq2]; norm_num
  have e2 : 3 ^ 22 * U - 1 = 2 ^ 49 + 2 ^ 50 * q1 := by
    rw [hq1]; norm_num
  rw [e1, e2, shortcutIterate_add_two_pow_mul, shortcutIterate_add_two_pow_mul, tail_upper,
    odd_upper, tail_lower, odd_lower]
  rw [hq2] at hq1
  have hz : (2 : ℤ) ^ 50 * q1 = 2 ^ 50 * (30540232410 + 31381059609 * q2) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hq1
    push_cast at h
    linear_combination -h
  have hq : (q1 : ℤ) = 30540232410 + 31381059609 * q2 := mul_left_cancel₀ (by norm_num) hz
  zify
  rw [hq]
  ring

end CollatzConjecture.UpperTowerBypass50
