import Collatz.Community.Ledger.ContactCutoff1958Core

/- All-height 11-phase switch from -41 (lean-14ff40d8e78b),
   staged core. The -41 shortcut cycle, the 11-row phase table
   relations, and the switch composition interface. NOT
   established here: the forced cycle inductions, positivity
   0 < z, the price bound 196609 * z < 10 + 144 * k, the
   meeting identity, or the H -> H + 11 step. Collatz is not
   proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.Neg41PhaseSwitchCore

/-- Shortcut map on integers. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The -41 cycle has period 11:
    -41, -61, -91, -136, -68, -34, -17, -25, -37, -55, -82. -/
theorem neg41_cycle :
    T (-41) = -61 ∧ T (-61) = -91 ∧ T (-91) = -136 ∧
    T (-136) = -68 ∧ T (-68) = -34 ∧ T (-34) = -17 ∧
    T (-17) = -25 ∧ T (-25) = -37 ∧ T (-37) = -55 ∧
    T (-55) = -82 ∧ T (-82) = -41 := by
  unfold T
  norm_num

/-- Hence T^[11] fixes -41. -/
theorem neg41_period : T^[11] (-41) = -41 := by
  have h := neg41_cycle
  simp only [Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply]
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2]
  rfl

/-- Phase table columns (C, a, h, D, j, t, m) for r = 0..10.
    C is the absolute cycle value at phase r; D = C when h = 0
    and D = 3C - 1 when h = 1. -/
def row : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (41, 0, 0, 41, 5, 2, 7)
  | 1 => (61, 1, 0, 61, 6, 3, 5)
  | 2 => (91, 2, 0, 91, 6, 3, 7)
  | 3 => (136, 3, 1, 407, 9, 4, 10)
  | 4 => (68, 3, 1, 203, 7, 4, 5)
  | 5 => (34, 3, 1, 101, 7, 3, 10)
  | 6 => (17, 3, 0, 17, 3, 1, 7)
  | 7 => (25, 4, 0, 25, 4, 2, 5)
  | 8 => (37, 5, 0, 37, 6, 3, 5)
  | 9 => (55, 6, 0, 55, 6, 2, 10)
  | 10 => (82, 7, 1, 245, 9, 5, 5)
  | _ => (0, 0, 0, 0, 0, 0, 0)

/-- Every phase row satisfies D = C + h * (2C - 1), t ≤ j,
    a ≤ 7, and m ∈ {5, 7, 10}. -/
theorem row_relations : ∀ r < 11,
    (row r).2.2.2.1 = (row r).1 + (row r).2.2.1 * (2 * (row r).1 - 1) ∧
    (row r).2.2.2.2.2.1 ≤ (row r).2.2.2.2.1 ∧
    (row r).2.1 ≤ 7 ∧
    ((row r).2.2.2.2.2.2 = 5 ∨ (row r).2.2.2.2.2.2 = 7 ∨
      (row r).2.2.2.2.2.2 = 10) := by
  intro r hr
  interval_cases r <;> decide

/-- Price constant factorisation. -/
theorem price_constant : 196609 = 3 * 65536 + 1 := by norm_num

/-- Switch composition interface: positivity, price bound and
    meeting identity for the constructed z, as caller
    hypotheses, package into the switch conclusion. -/
theorem switch_package {z k H d j w : ℕ}
    (hz : 0 < z) (hprice : 196609 * z < 10 + 144 * k)
    (hmeet : T^[3 * d + j] (z : ℤ) =
      T^[H + 2 + j] (27 * 2 ^ (H + 2) * (w : ℤ) - 41)) :
    0 < z ∧ 196609 * z < 10 + 144 * k ∧
      T^[3 * d + j] (z : ℤ) =
        T^[H + 2 + j] (27 * 2 ^ (H + 2) * (w : ℤ) - 41) :=
  ⟨hz, hprice, hmeet⟩

end CollatzConjecture.Neg41PhaseSwitchCore
