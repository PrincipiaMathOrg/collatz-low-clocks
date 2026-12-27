import Mathlib

/-! [lean-i] Q(B) E-dynamics + mod-3 support (lean-d7f172569d8e,
thinking-e n-ef1d17776a / n-27367fd996, paper).

Setup: x0 = B = 82 + 576u, y0 = 9B - 1, both iterated by the shortcut
step S(n) = (3n+1)/2 for odd n, n/2 for even n. With d = o_x - o_y the
difference of odd counts and k = 2 - d, the channel error is
E = y - 3^k * x (k >= 0 form; the d = 3 channel uses F = 3y - x).

Proved here, self-contained: S preserves nonzeroness mod 3, so x_t and
y_t are never 0 mod 3; in the d = 1 channel (x odd, y even) E = y - 3x
is odd, not 0 mod 3, and the pair meets at the next step iff E = 1;
in the d = 3 channel (x even, y odd) F = 3y - x is odd, not 0 mod 3,
and the pair meets at the next step iff F = -1; and the four parity
case transition identities for E from n-ef1d17776a, stated in doubled
integer form to avoid division.

Guard: pointwise Q(B) / ChartAsk and any uniform hazard bound are NOT
established; identification of this S with any landed route object is
not claimed. -/

namespace QBEDynamics

/-- The shortcut (accelerated) Collatz step. -/
def shortcutStep (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

theorem shortcutStep_odd (a : ℕ) : shortcutStep (2 * a + 1) = 3 * a + 2 := by
  unfold shortcutStep
  rw [if_pos (by omega)]
  omega

theorem shortcutStep_even (a : ℕ) : shortcutStep (2 * a) = a := by
  unfold shortcutStep
  rw [if_neg (by omega)]
  omega

/-- The shortcut step preserves nonzeroness mod 3. -/
theorem shortcutStep_mod3_ne_zero {n : ℕ} (hn : n % 3 ≠ 0) :
    shortcutStep n % 3 ≠ 0 := by
  by_cases hpar : n % 2 = 1
  · obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a + 1 := ⟨n / 2, by omega⟩
    rw [shortcutStep_odd]
    omega
  · obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
    rw [shortcutStep_even]
    omega

theorem iterate_mod3_ne_zero {n : ℕ} (hn : n % 3 ≠ 0) (t : ℕ) :
    (shortcutStep^[t] n) % 3 ≠ 0 := by
  induction t with
  | zero => simpa using hn
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact shortcutStep_mod3_ne_zero ih

/-- Initial pair: x0 = B = 82 + 576u is 1 mod 3, y0 = 9B - 1 is 2 mod 3,
and both iterates stay nonzero mod 3 for all t. -/
theorem initial_pair_mod3 (u t : ℕ) :
    (shortcutStep^[t] (82 + 576 * u)) % 3 ≠ 0 ∧
    (shortcutStep^[t] (9 * (82 + 576 * u) - 1)) % 3 ≠ 0 := by
  constructor
  · apply iterate_mod3_ne_zero
    omega
  · apply iterate_mod3_ne_zero
    omega

/-- Initial channel error at k = 2 is E0 = -1. -/
theorem initial_error (u : ℕ) :
    ((9 * (82 + 576 * u) - 1 : ℕ) : ℤ) - 3 ^ 2 * (82 + 576 * u : ℕ) = -1 := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- d = 1 channel: x odd, y even, both nonzero mod 3. Then E = y - 3x is
odd, not 0 mod 3, and the pair meets at the next step iff E = 1. -/
theorem channel_d1 {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 0)
    (hx3 : x % 3 ≠ 0) (hy3 : y % 3 ≠ 0) :
    Odd ((y : ℤ) - 3 * x) ∧ ((y : ℤ) - 3 * x) % 3 ≠ 0 ∧
    (shortcutStep x = shortcutStep y ↔ (y : ℤ) - 3 * x = 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
  rw [shortcutStep_odd, shortcutStep_even]
  refine ⟨⟨(b : ℤ) - 3 * a - 2, by push_cast; ring⟩, by omega, by constructor <;> intro h <;> omega⟩

/-- d = 3 channel: x even, y odd, both nonzero mod 3. Then F = 3y - x is
odd, not 0 mod 3, and the pair meets at the next step iff F = -1. -/
theorem channel_d3 {x y : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 1)
    (hx3 : x % 3 ≠ 0) (hy3 : y % 3 ≠ 0) :
    Odd (3 * (y : ℤ) - x) ∧ (3 * (y : ℤ) - x) % 3 ≠ 0 ∧
    (shortcutStep x = shortcutStep y ↔ 3 * (y : ℤ) - x = -1) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a := ⟨x / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b + 1 := ⟨y / 2, by omega⟩
  rw [shortcutStep_even, shortcutStep_odd]
  refine ⟨⟨3 * (b : ℤ) - a + 1, by push_cast; ring⟩, by omega, by constructor <;> intro h <;> omega⟩

/-- E transition, even/even: k unchanged, 2E' = E. -/
theorem transition_even_even (a b k : ℕ) :
    2 * ((shortcutStep (2 * b) : ℤ) - 3 ^ k * shortcutStep (2 * a)) =
      (2 * b : ℤ) - 3 ^ k * (2 * a) := by
  rw [shortcutStep_even, shortcutStep_even]
  push_cast
  ring

/-- E transition, odd/odd: k unchanged, 2E' = 3E + 1 - 3^k. -/
theorem transition_odd_odd (a b k : ℕ) :
    2 * ((shortcutStep (2 * b + 1) : ℤ) - 3 ^ k * shortcutStep (2 * a + 1)) =
      3 * ((2 * b + 1 : ℤ) - 3 ^ k * (2 * a + 1)) + 1 - 3 ^ k := by
  rw [shortcutStep_odd, shortcutStep_odd]
  push_cast
  ring

/-- E transition, x odd / y even: k drops by one (k >= 1),
2E' = E - 3^(k-1) with E' at exponent k - 1. -/
theorem transition_odd_even (a b k : ℕ) (hk : 1 ≤ k) :
    2 * ((shortcutStep (2 * b) : ℤ) - 3 ^ (k - 1) * shortcutStep (2 * a + 1)) =
      ((2 * b : ℤ) - 3 ^ k * (2 * a + 1)) - 3 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [shortcutStep_even, shortcutStep_odd]
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [pow_succ]
  ring

/-- E transition, x even / y odd: k rises by one, 2E' = 3E + 1
with E' at exponent k + 1. -/
theorem transition_even_odd (a b k : ℕ) :
    2 * ((shortcutStep (2 * b + 1) : ℤ) - 3 ^ (k + 1) * shortcutStep (2 * a)) =
      3 * ((2 * b + 1 : ℤ) - 3 ^ k * (2 * a)) + 1 := by
  rw [shortcutStep_odd, shortcutStep_even]
  push_cast
  rw [pow_succ]
  ring

end QBEDynamics
