import Mathlib

/-!
# Sibling opposite case: `D > 45` from `(Hneg)` alone

Abstract integer form of the sibling-clock opposite-case lemma
(companion to paper note `n-678e63e7c6`, part `lean-f5dcbcda8d2a`).

Setting: `P ≥ 8`, `a = h + 2 + d`, `D = 3^a - 2^t > 0` (here
`t = P + m - q` in the near case `p = P`), opposite sign
`w > wplus = (19 * 2^(P-3) + 229) / 13` (natural division), and
`w * D < 2^d` (in the tuple this product equals `-u - B`).
Assuming only the gap hypothesis

  `(Hneg) : ∀ a t, a ≠ 2 → a ≠ 3 → a ≠ 4 → 2^t < 3^a →
      272 * 3^a < 45 * (3^a - 2^t) * 2^a`,

we prove `D > 45`.  Hence, combined with any size bound `D ≤ 5`
for the opposite case, that case is impossible.  No Step/S claim is
made here; `(Hneg)` and the size bound stay explicit hypotheses.
-/

namespace SiblingOppositeD45

/-- Denominator-cleared form of `(3/2)^a ≥ (3/2)^5 > 45 * 45 / 272`
for `a ≥ 5`: `45 * 45 * 2^a < 272 * 3^a`. -/
theorem pow_bound (a : ℕ) (ha : 5 ≤ a) :
    45 * 45 * 2 ^ a < 272 * 3 ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 5 + k := ⟨a - 5, by omega⟩
  have h23 : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hpos : 0 < (3 : ℕ) ^ k := pow_pos (by norm_num) k
  rw [pow_add, pow_add]
  calc 45 * 45 * (2 ^ 5 * 2 ^ k)
      = 64800 * 2 ^ k := by ring
    _ ≤ 64800 * 3 ^ k := Nat.mul_le_mul_left 64800 h23
    _ < 66096 * 3 ^ k :=
        mul_lt_mul_of_pos_right (by norm_num) hpos
    _ = 272 * (3 ^ 5 * 3 ^ k) := by ring

/-- For `P ≥ 8`, the opposite threshold
`wplus = (19 * 2^(P-3) + 229) / 13` is at least `64`. -/
theorem wplus_ge (P : ℕ) (hP : 8 ≤ P) :
    64 ≤ (19 * 2 ^ (P - 3) + 229) / 13 := by
  have hpow : 32 ≤ 2 ^ (P - 3) := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (P - 3) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Main lemma: in the sibling opposite case, `(Hneg)` alone forces
`D = 3^a - 2^t > 45`.

Case `a ≥ 5`: `(Hneg)` gives `272 * 3^a < 45 * D * 2^a`; if
`D ≤ 45` this contradicts `pow_bound`.
Case `a ≤ 4`: then `d ≤ 2`, so `w * D < 2^d ≤ 4`, but
`D ≥ 1` and `w ≥ wplus + 1 ≥ 65`, so `w * D ≥ 65`. -/
theorem d_gt_45 (P h d a t : ℕ) (w : ℤ)
    (hP : 8 ≤ P)
    (ha : a = h + 2 + d)
    (hDpos : 0 < (3 : ℤ) ^ a - 2 ^ t)
    (hopp : ((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) < w)
    (hprod : w * ((3 : ℤ) ^ a - 2 ^ t) < 2 ^ d)
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a) :
    45 < (3 : ℤ) ^ a - 2 ^ t := by
  by_contra hle
  push Not at hle
  by_cases ha5 : 5 ≤ a
  · -- Large `a`: contradict `(Hneg)` via `pow_bound`.
    have hlt_nat : 2 ^ t < 3 ^ a := by
      have hcast : ((2 ^ t : ℕ) : ℤ) < ((3 ^ a : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    have hH := Hneg a t (by omega) (by omega) (by omega) hlt_nat
    have hD_nat : 3 ^ a - 2 ^ t ≤ 45 := by
      have hcast : (((3 ^ a - 2 ^ t : ℕ)) : ℤ) ≤ 45 := by
        rw [Nat.cast_sub (le_of_lt hlt_nat)]
        push_cast
        linarith
      exact_mod_cast hcast
    have hle45 : 45 * (3 ^ a - 2 ^ t) * 2 ^ a ≤ 45 * 45 * 2 ^ a := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 45 hD_nat) (le_refl _)
    have hcontra := pow_bound a ha5
    omega
  · -- Small `a ≤ 4`: then `d ≤ 2` and the product bound is too small.
    have hd : d ≤ 2 := by omega
    have h2d : (2 : ℤ) ^ d ≤ 4 := by
      have hnat : 2 ^ d ≤ 2 ^ 2 :=
        Nat.pow_le_pow_right (by norm_num) hd
      have hcast : ((2 ^ d : ℕ) : ℤ) ≤ ((2 ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hw : 65 ≤ w := by
      have hwp := wplus_ge P hP
      have hcast : (64 : ℤ) ≤ ((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) := by
        exact_mod_cast hwp
      linarith
    have hD1 : (1 : ℤ) ≤ (3 : ℤ) ^ a - 2 ^ t := by linarith
    have hprod_ge : (65 : ℤ) ≤ w * ((3 : ℤ) ^ a - 2 ^ t) := by
      calc (65 : ℤ) = 65 * 1 := by norm_num
        _ ≤ w * ((3 : ℤ) ^ a - 2 ^ t) :=
            mul_le_mul hw hD1 (by norm_num) (by linarith)
    linarith

/-- Corollary: with any opposite-case size bound `D ≤ 5`, the
opposite case is impossible under `(Hneg)` alone.  This is the form
consumed by the assembly `lean-d8a3cec359cd`. -/
theorem opposite_impossible (P h d a t : ℕ) (w : ℤ)
    (hP : 8 ≤ P)
    (ha : a = h + 2 + d)
    (hDpos : 0 < (3 : ℤ) ^ a - 2 ^ t)
    (hopp : ((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) < w)
    (hprod : w * ((3 : ℤ) ^ a - 2 ^ t) < 2 ^ d)
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a)
    (hsize : (3 : ℤ) ^ a - 2 ^ t ≤ 5) :
    False := by
  have h45 := d_gt_45 P h d a t w hP ha hDpos hopp hprod Hneg
  linarith

end SiblingOppositeD45
