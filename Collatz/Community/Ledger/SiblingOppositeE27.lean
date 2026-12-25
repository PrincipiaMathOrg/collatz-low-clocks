import Mathlib

/-!
# Sibling opposite case: `E > 27` from `(Hpos)` alone

Abstract integer form of the sibling-clock opposite-case lemma
(paper note `n-678e63e7c6`, part `lean-139c9ba15b6d`).

Setting: `P ≥ 8`, `a = h + 2 + d`, `E = 2^t - 3^a > 0` (here
`t = P + m - q` in the near case `p = P`), opposite sign
`-w > wminus = (5 * 2^(P-2) + 55) / 17` (natural division), and
`E * (-w) < 2^d` (in the tuple this product equals `-u - B`).
Assuming only the gap hypothesis

  `(Hpos) : ∀ a t, a ≠ 3 → a ≠ 5 → 3^a < 2^t →
      416 * 3^a < 171 * (2^t - 3^a) * 2^a`,

we prove `E > 27`.  Hence, combined with any size bound `E ≤ 13`
for the opposite case, that case is impossible.  No Step/S claim is
made here; `(Hpos)` and the size bound stay explicit hypotheses.
-/

namespace SiblingOppositeE27

/-- Denominator-cleared form of `(3/2)^a ≥ (3/2)^6 > 171 * 27 / 416`
for `a ≥ 6`: `171 * 27 * 2^a < 416 * 3^a`. -/
theorem pow_bound (a : ℕ) (ha : 6 ≤ a) :
    171 * 27 * 2 ^ a < 416 * 3 ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 6 + k := ⟨a - 6, by omega⟩
  have h23 : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hpos : 0 < (3 : ℕ) ^ k := pow_pos (by norm_num) k
  rw [pow_add, pow_add]
  calc 171 * 27 * (2 ^ 6 * 2 ^ k)
      = 295488 * 2 ^ k := by ring
    _ ≤ 295488 * 3 ^ k := Nat.mul_le_mul_left 295488 h23
    _ < 303264 * 3 ^ k :=
        mul_lt_mul_of_pos_right (by norm_num) hpos
    _ = 416 * (3 ^ 6 * 3 ^ k) := by ring

/-- For `P ≥ 8`, the opposite threshold
`wminus = (5 * 2^(P-2) + 55) / 17` is at least `22`. -/
theorem wminus_ge (P : ℕ) (hP : 8 ≤ P) :
    22 ≤ (5 * 2 ^ (P - 2) + 55) / 17 := by
  have hpow : 64 ≤ 2 ^ (P - 2) := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (P - 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Main lemma: in the sibling opposite case, `(Hpos)` alone forces
`E = 2^t - 3^a > 27`.

Case `a ≥ 6`: `(Hpos)` gives `416 * 3^a < 171 * E * 2^a`; if
`E ≤ 27` this contradicts `pow_bound`.
Case `a ≤ 5`: then `d ≤ 3`, so `E * (-w) < 2^d ≤ 8`, but
`E ≥ 1` and `-w ≥ wminus + 1 ≥ 23`, so `E * (-w) ≥ 23`. -/
theorem e_gt_27 (P h d a t : ℕ) (w : ℤ)
    (hP : 8 ≤ P)
    (ha : a = h + 2 + d)
    (hEpos : 0 < (2 : ℤ) ^ t - 3 ^ a)
    (hopp : ((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) < -w)
    (hprod : ((2 : ℤ) ^ t - 3 ^ a) * (-w) < 2 ^ d)
    (Hpos : ∀ a t : ℕ, a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a) :
    27 < (2 : ℤ) ^ t - 3 ^ a := by
  by_contra hle
  push Not at hle
  by_cases ha6 : 6 ≤ a
  · -- Large `a`: contradict `(Hpos)` via `pow_bound`.
    have hlt_nat : 3 ^ a < 2 ^ t := by
      have hcast : ((3 ^ a : ℕ) : ℤ) < ((2 ^ t : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    have hH := Hpos a t (by omega) (by omega) hlt_nat
    have hE_nat : 2 ^ t - 3 ^ a ≤ 27 := by
      have hcast : (((2 ^ t - 3 ^ a : ℕ)) : ℤ) ≤ 27 := by
        rw [Nat.cast_sub (le_of_lt hlt_nat)]
        push_cast
        linarith
      exact_mod_cast hcast
    have hle27 : 171 * (2 ^ t - 3 ^ a) * 2 ^ a ≤ 171 * 27 * 2 ^ a := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 171 hE_nat) (le_refl _)
    have hcontra := pow_bound a ha6
    omega
  · -- Small `a ≤ 5`: then `d ≤ 3` and the product bound is too small.
    have hd : d ≤ 3 := by omega
    have h2d : (2 : ℤ) ^ d ≤ 8 := by
      have hnat : 2 ^ d ≤ 2 ^ 3 :=
        Nat.pow_le_pow_right (by norm_num) hd
      have hcast : ((2 ^ d : ℕ) : ℤ) ≤ ((2 ^ 3 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hw : 23 ≤ -w := by
      have hwm := wminus_ge P hP
      have hcast : (22 : ℤ) ≤ ((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) := by
        exact_mod_cast hwm
      linarith
    have hE1 : (1 : ℤ) ≤ (2 : ℤ) ^ t - 3 ^ a := by linarith
    have hprod_ge : (23 : ℤ) ≤ ((2 : ℤ) ^ t - 3 ^ a) * (-w) := by
      calc (23 : ℤ) = 1 * 23 := by norm_num
        _ ≤ ((2 : ℤ) ^ t - 3 ^ a) * (-w) :=
            mul_le_mul hE1 hw (by norm_num) (by linarith)
    linarith

/-- Corollary: with any opposite-case size bound `E ≤ 13`, the
opposite case is impossible under `(Hpos)` alone.  This is the form
consumed by the assembly `lean-d8a3cec359cd`, dropping `(Hopp)` and
the `SiblingClockEight` `E = 5` import there. -/
theorem opposite_impossible (P h d a t : ℕ) (w : ℤ)
    (hP : 8 ≤ P)
    (ha : a = h + 2 + d)
    (hEpos : 0 < (2 : ℤ) ^ t - 3 ^ a)
    (hopp : ((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) < -w)
    (hprod : ((2 : ℤ) ^ t - 3 ^ a) * (-w) < 2 ^ d)
    (Hpos : ∀ a t : ℕ, a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a)
    (hsize : (2 : ℤ) ^ t - 3 ^ a ≤ 13) :
    False := by
  have h27 := e_gt_27 P h d a t w hP ha hEpos hopp hprod Hpos
  linarith

end SiblingOppositeE27
