import Mathlib.Tactic

-- X=66 physical comparison, third staged slice
-- (lean-04fd6091017d; X66PhysicalComparisonCore and
-- X66BudgetCore already landed).
-- Distinct exact residue / monotonicity arithmetic and the
-- comparison-chain interface with hypotheses explicit.
-- NOT established: arms/old/K/d identification, Paid
-- construction. Collatz not proved;
-- noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.X66ResidueCore

def X (w : ℕ) : ℕ := 66 + 2 ^ 2089 * w

theorem X_mod_four (w : ℕ) : X w % 4 = 2 := by
  unfold X
  omega

theorem X_mod_nine_form (w : ℕ) :
    X w % 9 = (3 + 2 * w) % 9 := by
  have h : (2 : ℕ) ^ 2089 % 9 = 2 := by
    have h6 : (2 : ℕ) ^ 6 % 9 = 1 := by norm_num
    have hpow : ((2 : ℕ) ^ 6) ^ 348 % 9 = 1 := by
      rw [Nat.pow_mod, h6]
      norm_num
    rw [show 2089 = 6 * 348 + 1 by norm_num, pow_add, pow_mul,
      Nat.mul_mod, hpow]
    norm_num
  have hmul : (2 ^ 2089 * w) % 9 = (2 * w) % 9 := by
    rw [Nat.mul_mod, Nat.mul_mod 2 w 9, h]
  unfold X
  omega

theorem X_strictMono : StrictMono X := by
  intro a b hab
  unfold X
  have hpos : 0 < 2 ^ 2089 := pow_pos (by norm_num) _
  omega

theorem X_injective : Function.Injective X :=
  X_strictMono.injective

/-- Comparison-chain interface: the stated old(d) bound, a
    strict middle comparison, and B ≤ old(B) give
    old(d) < old(B). All identifications are hypotheses. -/
theorem old_chain {oldD oldB K d B : ℕ}
    (h1 : oldD ≤ K * 2 ^ 65 * d)
    (h2 : K * 2 ^ 65 * d < B)
    (h3 : B ≤ oldB) :
    oldD < oldB := by
  omega

theorem exponent_gaps :
    2139 - 2089 = 50 ∧ 2089 - 65 = 2024 ∧
    222 - 65 = 157 ∧ 928 - 222 = 706 := by
  norm_num

end CollatzConjecture.X66ResidueCore
