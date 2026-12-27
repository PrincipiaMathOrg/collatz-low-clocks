import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-!
# First crossing and ternary coverage for the expanding paired map

This module proves the two arguments that are independent of the Collatz row checker.
-/

namespace CollatzConjecture.WindowPairThreshold

/-- First crossing of `H` under a relation-preserving, bounded, expanding move.
The input bound also admits an initial point already inside the window. -/
theorem first_crossing {S : ℕ → Prop} {R : ℕ → ℕ → Prop}
    (pos : ∀ x, S x → 0 < x)
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (grow : ∀ x, S x → ∃ y, S y ∧ 2 * x ≤ y ∧ y ≤ 2 ^ 28 * x ∧ R y x)
    (H B : ℕ) (hB : S B) (hcap : B ≤ 2 ^ 28 * H) :
    ∃ x, S x ∧ H ≤ x ∧ x ≤ 2 ^ 28 * H ∧ R x B := by
  by_cases crossed : H ≤ B
  · exact ⟨B, hB, crossed, hcap, refl B⟩
  · obtain ⟨y, hy, lower, upper, related⟩ := grow B hB
    obtain ⟨z, hz, lo, hi, rel⟩ := first_crossing pos refl trans grow H y hy
      (upper.trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_ge crossed))))
    exact ⟨z, hz, lo, hi, trans rel related⟩
termination_by H - B
decreasing_by
  have hpos := pos B hB
  omega

end CollatzConjecture.WindowPairThreshold

namespace CollatzConjecture.WindowPairPartition

/-- A leaf stores the target affine coefficients and clock. Child order is by the low
ternary digit of the parameter in the current progression. -/
inductive Tree where
  | leaf (base stride clock : ℕ)
  | split (zero one two : Tree)

def Covered (P : ℕ → Prop) (x modulus : ℕ) : Prop :=
  ∀ t, P (x + modulus * t)

def Tree.check (row : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Tree → ℕ → ℕ → Bool
  | .leaf a s i, x, m => row x m a s i
  | .split zero one two, x, m =>
    zero.check row x (3 * m) &&
      one.check row (x + m) (3 * m) &&
      two.check row (x + 2 * m) (3 * m)

/-- Splitting the parameter by its remainder modulo three covers the full progression. -/
theorem covered_split {P : ℕ → Prop} {x m : ℕ}
    (zero : Covered P x (3 * m)) (one : Covered P (x + m) (3 * m))
    (two : Covered P (x + 2 * m) (3 * m)) : Covered P x m := by
  intro t
  rw [show x + m * t = x + m * (t % 3) + (3 * m) * (t / 3) from calc
    x + m * t = x + m * (t % 3 + 3 * (t / 3)) :=
      congrArg (fun q => x + m * q) (Nat.mod_add_div t 3).symm
    _ = _ := by ring]
  have digit : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases digit with h | h | h
  · simpa only [h, Nat.mul_zero, Nat.add_zero] using zero (t / 3)
  · simpa only [h, Nat.mul_one] using one (t / 3)
  · simpa only [h, Nat.mul_comm m 2] using two (t / 3)

/-- Checking every leaf of a ternary tree proves its root progression is covered. -/
theorem Tree.check_sound {P : ℕ → Prop} {row : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (leaf_sound : ∀ {x m a s i}, row x m a s i = true → Covered P x m)
    {tree : Tree} {x m} (h : tree.check row x m = true) : Covered P x m := by
  induction tree generalizing x m with
  | leaf a s i => exact leaf_sound h
  | split zero one two iz io it =>
    simp only [check, Bool.and_eq_true] at h
    exact covered_split (iz h.1.1) (io h.1.2) (it h.2)

end CollatzConjecture.WindowPairPartition

#print axioms CollatzConjecture.WindowPairThreshold.first_crossing
#print axioms CollatzConjecture.WindowPairPartition.covered_split
#print axioms CollatzConjecture.WindowPairPartition.Tree.check_sound
