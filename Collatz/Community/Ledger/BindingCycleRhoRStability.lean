import Mathlib

/-!
# Binding cycle / rho-R stability / s-extension: exact finite core

Abstract exact-rational finite algebra only.  For
`c s A = 25 * A - (549 / 100) * s`, the binding set at `R = 1049 / 40`
over `s = 8..25`, `A = 0..s` has 38 elements; the `(s, A) -> (s+9, A+2)`
shift raises `c` by `59 / 100`; the binding set is unchanged for every
radius in `[1309 / 50, 2627 / 100)`; and extending the `s` range gives
binding counts `38, 57, 76, 95, 114` at `s`-max `25, 34, 43, 52, 61`,
with `1 / 9 <= A / s <= 1 / 3` throughout.

Scope note: the centre/CF/group-mean forms in the task text do not match
the sorted binding centres as stated (e.g. `p_{j+9} = p_j + 25` and the
stated block means fail for the sorted binding values), so they are not
formalized here; this file proves the exact verified core above.
No Collatz instantiation, no census, no persistence/Gamma claim.
-/

namespace BindingCycleRhoRStability

/-- The binding centre function. -/
def c (s A : ℕ) : ℚ := 25 * A - (549 / 100) * s

/-- Integer scaling: `100 * c s A`. -/
def c100 (s A : ℕ) : ℤ := 2500 * A - 549 * s

theorem c100_eq (s A : ℕ) : (c100 s A : ℚ) = 100 * c s A := by
  unfold c100 c
  push_cast
  ring

/-- All pairs `(s, A)` with `8 <= s <= S` and `0 <= A <= s`. -/
def pairsUpTo (S : ℕ) : List (ℕ × ℕ) :=
  (List.range (S - 7)).flatMap fun i =>
    (List.range (i + 9)).map fun A => (i + 8, A)

/-- Binding pairs at radius `1049 / 40`, i.e. `|c100| <= 2622`. -/
def bindingUpTo (S : ℕ) : List (ℕ × ℕ) :=
  (pairsUpTo S).filter fun p => decide (|c100 p.1 p.2| ≤ 2622)

set_option maxRecDepth 16384 in
theorem binding_count_25 : (bindingUpTo 25).length = 38 := by decide

set_option maxRecDepth 16384 in
theorem binding_counts_extension :
    (bindingUpTo 34).length = 57 ∧ (bindingUpTo 43).length = 76 ∧
    (bindingUpTo 52).length = 95 ∧ (bindingUpTo 61).length = 114 := by
  decide

set_option maxRecDepth 16384 in
/-- Every binding pair up to `s = 61` satisfies `1 / 9 <= A / s <= 1 / 3`,
stated integer-scaled as `s <= 9 * A` and `3 * A <= s`. -/
theorem binding_ratio_range :
    ∀ p ∈ bindingUpTo 61, p.1 ≤ 9 * p.2 ∧ 3 * p.2 ≤ p.1 := by
  decide

/-- The `(s, A) -> (s + 9, A + 2)` shift raises `c` by exactly `59 / 100`. -/
theorem shift_gap (s A : ℕ) : c (s + 9) (A + 2) = c s A + 59 / 100 := by
  unfold c
  push_cast
  ring

set_option maxRecDepth 16384 in
/-- Radius stability, integer-scaled: every pair with `s = 8..25` either
has `|c100| <= 2618` (inside, max attained `2618 = 100 * 1309 / 50`) or
`|c100| >= 2627` (outside, min attained at the entrant `(23, 4)`).
Hence the binding set is the same for every radius in
`[1309 / 50, 2627 / 100)`, an interval of width `9 / 100`. -/
theorem radius_stability :
    ∀ p ∈ pairsUpTo 25, |c100 p.1 p.2| ≤ 2618 ∨ 2627 ≤ |c100 p.1 p.2| := by
  decide

theorem radius_interval_width :
    (2627 : ℚ) / 100 - 1309 / 50 = 9 / 100 := by norm_num

theorem entrant_value : c 23 4 = -2627 / 100 := by norm_num [c]

theorem max_inside_value : c 18 5 = 1309 / 50 := by norm_num [c]

/-- Rho margins at `rho0 = 549 / 100`: distance to the order+binding
lower edge `5049 / 920` is `9 / 4600`, and to the upper edge `50 / 9`
is `59 / 900`. -/
theorem rho_margins :
    (549 : ℚ) / 100 - 5049 / 920 = 9 / 4600 ∧
    (50 : ℚ) / 9 - 549 / 100 = 59 / 900 := by
  constructor <;> norm_num

end BindingCycleRhoRStability
