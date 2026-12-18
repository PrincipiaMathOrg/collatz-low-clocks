import Mathlib

/-! # Integer form of the optimized binary reserve bound

Companion to `Collatz/Community/Ledger/SparseClockBinaryReserve.lean`
(check ce9cc24502064ef9ab434ebe23718d6b), whose real bound
`B < 2 ^ 24 * 3 ^ ((1 + log 2 / log (3/2)) * H)` has an irrational exponent and therefore
no equivalent integer form. These two theorems are the integer content that implies it:
the level bound `2 ^ (7*L) < 2 ^ 103 * 3 ^ (12*H)` and the parent bound
`B ^ 7 < 2 ^ 168 * 3 ^ (19*H)`. Everything here is arithmetic over `ℕ`; the only facts used
about `2` and `3` are `2 ^ 19 ≤ 3 ^ 12` and the minimality of `L`.
-/

namespace CollatzConjecture
namespace SparseClockBinaryReserve

/-- Minimality of the level `L` in the exact integer form the bound needs:
`2 ^ (7*L) < 2 ^ 103 * 3 ^ (12*H)`. The exponent pair `(7, 12)` is the convergent
`12/7 ≥ log 2 / log (3/2)` certified by `2 ^ 19 ≤ 3 ^ 12`. -/
theorem reserve_level_bound (H L : ℕ)
    (hL : 256 * 3 ^ H * 2 ^ L ≤ 3 ^ L)
    (hmin : ∀ K, K < L → 3 ^ K < 256 * 3 ^ H * 2 ^ K) :
    2 ^ (7 * L) < 2 ^ 103 * 3 ^ (12 * H) := by
  have hg1 : (1:ℕ) ≤ 3 ^ H := Nat.one_le_pow _ _ (by norm_num)
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp only [pow_zero, Nat.mul_one] at hL; omega
    · exact h
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  subst hL'
  -- minimality at L', in the shape 3 ^ L' < 2 ^ 8 * 3 ^ H * 2 ^ L'
  have hmn : (3:ℕ) ^ L' < 2 ^ 8 * 3 ^ H * 2 ^ L' := by
    have := hmin L' (by omega); simpa using this
  -- twelfth powers
  have h12 : (3:ℕ) ^ (12 * L') < 2 ^ 96 * 3 ^ (12 * H) * 2 ^ (12 * L') := by
    have h := Nat.pow_lt_pow_left hmn (n := 12) (by norm_num)
    calc (3:ℕ) ^ (12 * L') = (3 ^ L') ^ 12 := by rw [← pow_mul, Nat.mul_comm]
      _ < (2 ^ 8 * 3 ^ H * 2 ^ L') ^ 12 := h
      _ = 2 ^ 96 * 3 ^ (12 * H) * 2 ^ (12 * L') := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm H 12,
            Nat.mul_comm L' 12]
  -- 2 ^ 19 ≤ 3 ^ 12 lifted to the L'-th power
  have h19 : (2:ℕ) ^ (19 * L') ≤ 3 ^ (12 * L') := by
    have h := Nat.pow_le_pow_left (show (2:ℕ) ^ 19 ≤ 3 ^ 12 by norm_num) L'
    calc (2:ℕ) ^ (19 * L') = (2 ^ 19) ^ L' := by rw [← pow_mul]
      _ ≤ (3 ^ 12) ^ L' := h
      _ = 3 ^ (12 * L') := by rw [← pow_mul]
  -- cancel the common factor 2 ^ (12 * L')
  have hcancel : (2:ℕ) ^ (7 * L') * 2 ^ (12 * L') < 2 ^ 96 * 3 ^ (12 * H) * 2 ^ (12 * L') := by
    calc (2:ℕ) ^ (7 * L') * 2 ^ (12 * L') = 2 ^ (19 * L') := by rw [← pow_add]; ring_nf
      _ ≤ 3 ^ (12 * L') := h19
      _ < 2 ^ 96 * 3 ^ (12 * H) * 2 ^ (12 * L') := h12
  have h7 : (2:ℕ) ^ (7 * L') < 2 ^ 96 * 3 ^ (12 * H) :=
    Nat.lt_of_mul_lt_mul_right hcancel
  calc (2:ℕ) ^ (7 * (L' + 1)) = 128 * 2 ^ (7 * L') := by rw [Nat.mul_add, pow_add]; ring
    _ < 128 * (2 ^ 96 * 3 ^ (12 * H)) := mul_lt_mul_of_pos_left h7 (by norm_num)
    _ = 2 ^ 103 * 3 ^ (12 * H) := by ring

/-- The explicit integer form of the parent bound: with `L` the least level and `r` inside the
binary window, `B = 10 + 144 * 3 ^ H * r` satisfies `B ^ 7 < 2 ^ 168 * 3 ^ (19 * H)`.
This is the integer consequence of `reserve_real_bound` and is proved here without any
real analysis. -/
theorem reserve_parent_bound_integer (H L r : ℕ)
    (hL : 256 * 3 ^ H * 2 ^ L ≤ 3 ^ L)
    (hmin : ∀ K, K < L → 3 ^ K < 256 * 3 ^ H * 2 ^ K)
    (hr2 : r < 2 ^ (L + 1)) :
    (10 + 144 * 3 ^ H * r) ^ 7 < 2 ^ 168 * 3 ^ (19 * H) := by
  have hg1 : (1:ℕ) ≤ 3 ^ H := Nat.one_le_pow _ _ (by norm_num)
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp only [pow_zero, Nat.mul_one] at hL; omega
    · exact h
  have hlev := reserve_level_bound H L hL hmin
  -- B < 293 * 3 ^ H * 2 ^ L
  have hX : 2 ≤ 3 ^ H * 2 ^ L := by
    have h2 : (2:ℕ) ≤ 2 ^ L := by
      calc (2:ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
    calc (2:ℕ) = 1 * 2 := by norm_num
      _ ≤ 3 ^ H * 2 ^ L := Nat.mul_le_mul hg1 h2
  have hrr : r < 2 * 2 ^ L := by rw [pow_succ] at hr2; omega
  have hB : 10 + 144 * 3 ^ H * r < 293 * (3 ^ H * 2 ^ L) := by
    have h1 : 144 * 3 ^ H * r < 288 * (3 ^ H * 2 ^ L) := by
      have hpos : 0 < 144 * 3 ^ H := by positivity
      calc 144 * 3 ^ H * r < 144 * 3 ^ H * (2 * 2 ^ L) := mul_lt_mul_of_pos_left hrr hpos
        _ = 288 * (3 ^ H * 2 ^ L) := by ring
    have h2 : 10 ≤ 5 * (3 ^ H * 2 ^ L) := by omega
    omega
  -- seventh powers
  calc (10 + 144 * 3 ^ H * r) ^ 7 < (293 * (3 ^ H * 2 ^ L)) ^ 7 :=
        Nat.pow_lt_pow_left hB (by norm_num)
    _ = 293 ^ 7 * 3 ^ (7 * H) * 2 ^ (7 * L) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm H 7, Nat.mul_comm L 7]; ring
    _ < 293 ^ 7 * 3 ^ (7 * H) * (2 ^ 103 * 3 ^ (12 * H)) :=
        mul_lt_mul_of_pos_left hlev (by positivity)
    _ = (293 ^ 7 * 2 ^ 103) * 3 ^ (19 * H) := by
        rw [show 19 * H = 7 * H + 12 * H by ring, pow_add]; ring
    _ ≤ 2 ^ 168 * 3 ^ (19 * H) := by
        refine Nat.mul_le_mul ?_ (le_refl _)
        calc 293 ^ 7 * 2 ^ 103 ≤ 2 ^ 65 * 2 ^ 103 := Nat.mul_le_mul (by norm_num) (le_refl _)
          _ = 2 ^ 168 := by rw [← pow_add]

end SparseClockBinaryReserve
end CollatzConjecture
