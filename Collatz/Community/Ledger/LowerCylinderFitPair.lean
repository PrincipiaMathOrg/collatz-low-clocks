import Mathlib

/-!
# Lower cylinder wallet: affine Fit-pair arithmetic core

For `b(u) = 5022802 + 37748736 u` and
`c(u) = 758417776742962 + 5699868278390784 u` (exact arithmetic):
slope ratio `5699868278390784 = 150994944 * 37748736` with
`150994944 = 9 * 2^24`, hence `c(u) = 150994944 * b(u) + 70029874`
for all `u`; `b(u) ≡ 1 (mod 9)`, `b(u)` even, slope divisible by
`2^16`; `9 * b(0) - 1 = 45205217`; and
`5699868278390784 = 2^24 * 339738624`.

Explicitly NOT established: `Fit (b u) (c u)`, the `old(b(u))`
formula, donor payment, or either open step. Those remain inputs
for the Remaining assembly.
-/

namespace CollatzConjecture.LowerCylinderFitPair

def b (u : ℕ) : ℕ := 5022802 + 37748736 * u

def c (u : ℕ) : ℕ := 758417776742962 + 5699868278390784 * u

/-- Exact affine relation between the pair, for all `u`. -/
theorem c_eq (u : ℕ) : c u = 150994944 * b u + 70029874 := by
  unfold b c; ring

/-- Slope ratio factorization. -/
theorem slope_ratio :
    5699868278390784 = 150994944 * 37748736 ∧ 150994944 = 9 * 2 ^ 24 ∧
    5699868278390784 = 2 ^ 24 * 339738624 := by
  norm_num

/-- `b(u) ≡ 1 (mod 9)` for all `u` (slope divisible by 9). -/
theorem b_mod9 (u : ℕ) : b u % 9 = 1 := by
  unfold b; omega

/-- `b(u)` is even and its slope is divisible by `2^16`. -/
theorem b_even (u : ℕ) : b u % 2 = 0 ∧ 37748736 % 65536 = 0 := by
  unfold b; constructor <;> omega

/-- Base values and `9 * b(0) - 1`. -/
theorem base_values :
    b 0 = 5022802 ∧ c 0 = 758417776742962 ∧ 9 * b 0 - 1 = 45205217 := by
  unfold b c; norm_num

/-- `c(u) > b(u)` for all `u`, with explicit gap. -/
theorem c_gt_b (u : ℕ) : b u < c u := by
  rw [c_eq]
  have hb : 0 < b u := by unfold b; omega
  omega

/-- Old-price comparison form: if `old(b u) = K * 2^30 * b u` with
`K > 0` then `b u < old(b u)`; stated as pure arithmetic. -/
theorem old_gt {K u : ℕ} (hK : 0 < K) : b u < K * 2 ^ 30 * b u := by
  have hb : 0 < b u := by unfold b; omega
  have h1 : 1 < K * 2 ^ 30 := by
    calc 1 < 2 ^ 30 := by norm_num
    _ ≤ K * 2 ^ 30 := Nat.le_mul_of_pos_left _ hK
  calc b u = 1 * b u := (one_mul _).symm
  _ < (K * 2 ^ 30) * b u := (Nat.mul_lt_mul_right hb).mpr h1
  _ = K * 2 ^ 30 * b u := by ring

end CollatzConjecture.LowerCylinderFitPair
