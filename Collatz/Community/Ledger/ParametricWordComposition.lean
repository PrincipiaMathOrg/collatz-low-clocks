import Mathlib

/-!
# Parametric word-composition core for a = 1 / a = 2 ray pairs

Abstract affine pair state `pair a s x = 3^a * x + s`, its composition
law (warm-up block followed by a binary-fixing block, parametrically),
the special ray offsets `s = 3^a - 1` for `a = 1, 2`, and the leaf
receipt arithmetic `C = 9A + Q - N`, `D ≡ 2098 (mod 2304)` hence
`D ≡ 1 (mod 9)`, and `old(D) = K*D < K*B = old(B)` from `D < B`, `K > 0`.

Explicitly NOT established here: that actual exit blocks `h ≤ 23`,
`E8-10` realize these pair states, the CRT donor `237093`
instantiation, the forward two-arm conclusion, or either open step
`noDivergentOrbit` / `noNontrivialCycle`. Those remain inputs for the
Floor callback-ray assembly.
-/

namespace CollatzConjecture.ParametricWordComposition

/-- Affine pair state: second coordinate `3^a * x + s`. -/
def pair (a s x : ℕ) : ℕ := 3 ^ a * x + s

/-- Composition of two affine pair blocks (warm-up then fixing):
exponents add and offsets transport as `3^b * s + t`. -/
theorem pair_compose (a b s t x : ℕ) :
    pair b t (pair a s x) = pair (a + b) (3 ^ b * s + t) x := by
  unfold pair
  rw [pow_add]
  ring

/-- Three-block composition, same transport rule iterated. -/
theorem pair_compose_three (a b c s t u x : ℕ) :
    pair c u (pair b t (pair a s x))
      = pair (a + b + c) (3 ^ c * (3 ^ b * s + t) + u) x := by
  unfold pair; rw [pow_add, pow_add]; ring

/-- Special ray offset `s = 3^a - 1`: the pair value plus one is
`3^a * (x + 1)`, for every `a` (Nat subtraction is exact here). -/
theorem pair_special_succ (a x : ℕ) :
    pair a (3 ^ a - 1) x + 1 = 3 ^ a * (x + 1) := by
  unfold pair
  have h : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hexp : 3 ^ a * (x + 1) = 3 ^ a * x + 3 ^ a := by ring
  omega

/-- The `a = 1` ray: `3x + 2`. -/
theorem pair_one (x : ℕ) : pair 1 (3 ^ 1 - 1) x = 3 * x + 2 := by
  unfold pair; norm_num

/-- The `a = 2` ray: `9x + 8`. -/
theorem pair_two (x : ℕ) : pair 2 (3 ^ 2 - 1) x = 9 * x + 8 := by
  unfold pair; norm_num

/-- Composing an `a = 1` block after an `a = 2` block (and vice versa)
gives exponent `3` with the transported special offset. -/
theorem pair_two_then_one (x : ℕ) :
    pair 1 (3 ^ 1 - 1) (pair 2 (3 ^ 2 - 1) x) = 27 * x + 26 := by
  rw [pair_two, pair_one]; ring

theorem pair_one_then_two (x : ℕ) :
    pair 2 (3 ^ 2 - 1) (pair 1 (3 ^ 1 - 1) x) = 27 * x + 26 := by
  rw [pair_one, pair_two]; ring

/-- Leaf receipt identity rearranged: `C = 9A + Q - N` iff
`C + N = 9A + Q` over the integers. -/
theorem receipt_iff (A C N Q : ℤ) :
    C = 9 * A + Q - N ↔ C + N = 9 * A + Q := by
  constructor <;> intro h <;> omega

/-- Receipt congruence: `D ≡ 2098 (mod 2304)` implies `D ≡ 1 (mod 9)`,
since `2098 = 9 * 233 + 1` and `9 ∣ 2304`. -/
theorem receipt_mod9 {D : ℕ} (h : D % 2304 = 2098) : D % 9 = 1 := by
  omega

/-- Parametric form: every `D = 2098 + 2304 * k` has both congruences. -/
theorem receipt_family (k : ℕ) :
    (2098 + 2304 * k) % 2304 = 2098 ∧ (2098 + 2304 * k) % 9 = 1 := by
  constructor <;> omega

/-- Old-price comparison: `D < B` and a common positive factor `K`
give `K * D < K * B`. -/
theorem old_lt {K D B : ℕ} (hK : 0 < K) (h : D < B) : K * D < K * B :=
  (Nat.mul_lt_mul_left hK).mpr h

/-- Combined receipt package: congruence, `D < B`, and the old-price
strict inequality, from the stated hypotheses only. -/
theorem receipt_package {K D B : ℕ} (hK : 0 < K) (hDB : D < B)
    (hmod : D % 2304 = 2098) :
    D % 9 = 1 ∧ D % 2304 = 2098 ∧ K * D < K * B :=
  ⟨receipt_mod9 hmod, hmod, old_lt hK hDB⟩

end CollatzConjecture.ParametricWordComposition
