import Mathlib

/-!
[lean-b] Scaled coordinate + AJ orbit budget arithmetic for
lean-ebf5b419232d (thinking-c n-496f5d6ee5; consumer: StepOnS Q(B)
at (2;1,4) word search, which must respect the u-coordinate cell
and the AJ budget obstruction).

Arithmetic only: no Q(B), grammar-letter, or covered-density claim.
Statement hygiene: the `n ≥ 2` budget bound is stated with the
explicit hypothesis `0 ≤ B` from the parent context; without it
the bound is false (at `B = -1`, `n = 2`: `-30 > -27` fails).
-/

namespace CollatzConjecture.ScaledCoordAJArithmetic

/-- Scaled coordinate: `u = 243k + 17` and `B = 10 + 144k` give the
exact integer relations behind `B = (16u - 2) / 27` and
`9B - 1 = (16u - 5) / 3`, and pin `u ≡ 17 (mod 243)`, `u ≡ 2 (mod 3)`. -/
theorem scaled_coord {k u B : ℤ} (hu : u = 243 * k + 17)
    (hB : B = 10 + 144 * k) :
    27 * B = 16 * u - 2 ∧ 3 * (9 * B - 1) = 16 * u - 5 ∧
      u % 243 = 17 ∧ u % 3 = 2 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Rational form: `B = (16u - 2) / 27`. -/
theorem scaled_coord_B {k u B : ℤ} (hu : u = 243 * k + 17)
    (hB : B = 10 + 144 * k) :
    (B : ℚ) = (16 * (u : ℚ) - 2) / 27 := by
  have h : 27 * B = 16 * u - 2 := (scaled_coord hu hB).1
  have hq : (27 : ℚ) * (B : ℚ) = 16 * (u : ℚ) - 2 := by
    exact_mod_cast h
  linarith

/-- Rational form: `9B - 1 = (16u - 5) / 3`. -/
theorem scaled_coord_nineB {k u B : ℤ} (hu : u = 243 * k + 17)
    (hB : B = 10 + 144 * k) :
    9 * (B : ℚ) - 1 = (16 * (u : ℚ) - 5) / 3 := by
  have h : 3 * (9 * B - 1) = 16 * u - 5 := (scaled_coord hu hB).2.1
  have hq : (3 : ℚ) * (9 * (B : ℚ) - 1) = 16 * (u : ℚ) - 5 := by
    exact_mod_cast h
  linarith

/-- Parents never enter the `u ≡ 0 (mod 3)` cell: `u % 3 = 2 ≠ 0`,
so the mixed point cell `u = 0` is separated from every parent
already mod 3. -/
theorem parent_separated_mod_three {k u : ℤ} (hu : u = 243 * k + 17) :
    u % 3 ≠ 0 := by
  omega

/-- The mixed point: at `u = 0` the scaled formula gives `B = -2 / 27`
(equivalently `k* = -17 / 243`). -/
theorem mixed_point : ((16 : ℚ) * 0 - 2) / 27 = -2 / 27 := by
  norm_num

/-- AJ orbit, `n = 1` obstruction: if `B ≡ 1 (mod 9)` then
`12B + 6 ≡ 18 (mod 27)`, in particular `27 ∤ 12B + 6`. -/
theorem aj_n1_mod {B : ℤ} (hB : B % 9 = 1) :
    (12 * B + 6) % 27 = 18 ∧ ¬ (27 : ℤ) ∣ 12 * B + 6 := by
  constructor <;> omega

/-- AJ orbit, `n = 1` gate form: no integer `c` satisfies
`27c = 12B + 6` when `B ≡ 1 (mod 9)`. -/
theorem aj_n1_no_gate {B c : ℤ} (hB : B % 9 = 1) :
    27 * c ≠ 12 * B + 6 := by
  intro h
  omega

/-- AJ orbit budget, `n ≥ 2`: for a nonnegative parent `B`,
`4^n (3B + 1) + 2 > 27B`.  The hypothesis `0 ≤ B` is essential. -/
theorem aj_budget {B : ℤ} (hB : 0 ≤ B) {n : ℕ} (hn : 2 ≤ n) :
    27 * B < (4 : ℤ) ^ n * (3 * B + 1) + 2 := by
  have hpow : (16 : ℤ) ≤ (4 : ℤ) ^ n := by
    calc (16 : ℤ) = (4 : ℤ) ^ 2 := by norm_num
      _ ≤ (4 : ℤ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hn
  have h1 : (0 : ℤ) ≤ ((4 : ℤ) ^ n - 16) * (3 * B + 1) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- AJ orbit budget, gate form: if `27c = 4^n (3B + 1) + 2` with
`n ≥ 2` and `0 ≤ B`, then `c > B`; no gate endpoint with `c < B`
is reached. -/
theorem aj_no_gate_lt {B c : ℤ} (hB : 0 ≤ B) {n : ℕ} (hn : 2 ≤ n)
    (hc : 27 * c = (4 : ℤ) ^ n * (3 * B + 1) + 2) :
    B < c := by
  have h := aj_budget hB hn
  omega

/-- Gate equation equivalence (integer form of `x_n = 9c - 1` where
`x_n = 4^n B + (4^n - 1) / 3 = (4^n (3B + 1) - 1) / 3`):
`3(9c - 1) = 4^n (3B + 1) - 1` iff `27c = 4^n (3B + 1) + 2`. -/
theorem aj_gate_iff {B c : ℤ} {n : ℕ} :
    3 * (9 * c - 1) = (4 : ℤ) ^ n * (3 * B + 1) - 1 ↔
      27 * c = (4 : ℤ) ^ n * (3 * B + 1) + 2 := by
  constructor <;> intro h <;> omega

/-- AJ orbit points exceed the parent: for `n ≥ 1` and `0 ≤ B`,
`x_n = 4^n B + (4^n - 1) / 3 > B`, so `x_n = c < B` is impossible. -/
theorem aj_orbit_gt {B : ℤ} (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    (B : ℚ) < (4 : ℚ) ^ n * (B : ℚ) + ((4 : ℚ) ^ n - 1) / 3 := by
  have hpow : (4 : ℚ) ≤ (4 : ℚ) ^ n := by
    calc (4 : ℚ) = (4 : ℚ) ^ 1 := by norm_num
      _ ≤ (4 : ℚ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hn
  have hBq : (0 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  nlinarith

end CollatzConjecture.ScaledCoordAJArithmetic
