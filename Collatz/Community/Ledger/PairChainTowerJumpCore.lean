import Collatz.Community.Ledger.ExactPrefixCashCore

/- Pair-chain absorption tower-jump, arithmetic and
   descent-interface slice (lean-7fc5e44b7429):
   the exact arithmetic relations among B, x, x1 and
   the exponents, and the abstract conclusion that a
   tower-jump identity landing at a strictly smaller
   positive value excludes component minimality.
   NOT established: the six-case pair-chain rule,
   absorption, shortcut-map identification, StepOnS.
   Collatz is not proved; remainder released open. -/

namespace PairChainTowerJumpCore

/-- The parent value in closed form. -/
theorem fourB_sub_one (k : ℕ) :
    4 * (10 + 144 * k) - 1 = 39 + 576 * k := by
  omega

/-- The parent is 1 mod 12, in fact 3 mod 36. -/
theorem fourB_sub_one_mod (k : ℕ) :
    (4 * (10 + 144 * k) - 1) % 36 = 3 := by
  have h : 4 * (10 + 144 * k) - 1 = 39 + 576 * k :=
    fourB_sub_one k
  rw [h]
  omega

/-- x = 3 * x1 + 2 for E = h + 2, as integers, where
    x = 3^E w - 1 and x1 = 3^(h+1) w - 1. -/
theorem x_eq_three_x1_add_two (h w : ℕ) :
    (3 : ℤ) ^ (h + 2) * w - 1 =
      3 * ((3 : ℤ) ^ (h + 1) * w - 1) + 2 := by
  ring

/-- Exponent split for the tower jump: the two sides
    differ by exactly five shortcut steps. -/
theorem exponent_split (E b : ℕ) (hE : 1 ≤ E) :
    4 + E + b = (E - 1 + b) + 5 := by
  omega

/-- Abstract descent: if an iterate of a value equals
    an iterate of a strictly smaller positive value,
    the larger value is not minimal in its forward
    orbit closure under the stated interface. -/
theorem not_minimal_of_tower_jump {α : Type}
    {T : α → α} {le : α → α → Prop}
    (hle : ∀ a b : ℕ, ∀ x y : α, T^[a] x = T^[b] y →
      le y x)
    {a b : ℕ} {x y : α}
    (hjump : T^[a] x = T^[b] y)
    (hlt : ¬ le y x) :
    ¬ ∀ z : α, le x z := by
  intro hmin
  exact hlt (hle a b x y hjump)

/-- Numeric form: a value whose orbit meets the orbit
    of a strictly smaller positive value is not a
    component minimum, where minimality means no
    smaller positive value has a meeting orbit. -/
theorem not_component_minimum {T : ℕ → ℕ} {a b x y : ℕ}
    (hjump : T^[a] x = T^[b] y)
    (hy : 0 < y) (hlt : y < x) :
    ¬ ∀ z : ℕ, 0 < z → z < x →
      ∀ i j : ℕ, T^[i] x ≠ T^[j] z := by
  intro hmin
  exact hmin y hy hlt a b hjump

/-- The descent target bound shape: if
    2^(E-1) * w ≤ 4B - 1 and w ≥ 1, E ≥ 1, then the
    target 2^(E-1) * w - 1 is positive and below
    4B - 1 whenever the inequality is strict. -/
theorem target_bounds {E w B : ℕ} (hw : 1 ≤ w)
    (hE : 1 ≤ E) (h2 : 2 ≤ 2 ^ (E - 1) * w) (hlt : 2 ^ (E - 1) * w < 4 * B) :
    0 < 2 ^ (E - 1) * w - 1 ∧ 2 ^ (E - 1) * w - 1 < 4 * B - 1 := by
  have hpos : 1 ≤ 2 ^ (E - 1) * w := by
    calc 1 ≤ 2 ^ (E - 1) := Nat.one_le_two_pow
      _ = 2 ^ (E - 1) * 1 := by ring
      _ ≤ 2 ^ (E - 1) * w := by
          exact Nat.mul_le_mul_left _ hw
  omega

end PairChainTowerJumpCore
