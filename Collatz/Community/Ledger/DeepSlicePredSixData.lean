import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Basic

/-! # Depth-six predecessor words at `22517425489277 / 2^27`: definitions and kernel-checked data

Findings note n-d26a9c04b7 (part lean-c5d94db0ad5f). The definitions are those of the landed
depth-seven file `DeepSlicePredWitness` with the denominator `1024` replaced by
`2^27 = 134217728`: an integer `x` denotes the rational `x / 2^27`, and the dyadic point is
`beta = 22517425489277 / 2^27`.

This file holds the definitions and the facts that the kernel computes:

* `no_small_tower`: no pure tower `I^e`, `e < 6`, started at `beta` meets the tower congruence;
* `no_partial_tower`: none of the 5,252 values reached from `beta` by a legal word of fewer
  than 27 letters meets the depth-six tower congruence;
* `front_divisible`: every value reached by a legal word of exactly 27 letters is a positive
  multiple of `2^27`; the quotients are the 1,741 integers of `states`.

The theorems that use these facts are in `DeepSlicePredSix`. -/

namespace CollatzConjecture.DeepSlicePredSix

inductive Letter
  | double
  | inverse
  deriving DecidableEq

/-- `double` is `y ↦ 2y`; `inverse` is `y ↦ (2y-1)/3` when that is 3-adically integral. -/
def applyLetter (x : ℤ) : Letter → Option ℤ
  | .double => some (2 * x)
  | .inverse => if (2 * x - 134217728) % 3 = 0 then some ((2 * x - 134217728) / 3) else none

def run (x : ℤ) : List Letter → Option ℤ
  | [] => some x
  | l :: w => (applyLetter x l).bind fun y => run y w

def children (x : ℤ) : List ℤ :=
  ([Letter.double, Letter.inverse]).filterMap (applyLetter x)

def frontFrom : ℕ → ℤ → List ℤ
  | 0, x => [x]
  | n + 1, x => (children x).flatMap (frontFrom n)

/-- The end value is `67 mod 243`. -/
def target (y : ℤ) : Prop := (y - 67 * 134217728) % 243 = 0

def towerRemainder (x : ℤ) (e : ℕ) : ℤ :=
  (2 ^ e * (x + 134217728) - 68 * 134217728 * 3 ^ e) % 3 ^ (e + 5)

theorem no_small_tower : ∀ e < 6, towerRemainder 22517425489277 e ≠ 0 := by decide +kernel

theorem no_partial_tower :
    ∀ k < 27, ∀ x ∈ frontFrom k 22517425489277, towerRemainder x 6 ≠ 0 := by
  decide +kernel

/-- The states: the integers `n` such that `2^27 * n` is reached from `beta` by a legal word of
exactly 27 letters, in the order of `frontFrom`. There are 1,741 of them, the least is
`127111456` and the greatest is `22517425489277`. SHA-256 of the sorted decimal list, one per
line: `7a6e8ca65ac8b82eb69a6f8f4a7c8fc14a810f2a889aab3a4175f1b7104687b7`. -/
def states : List ℕ :=
  (frontFrom 27 22517425489277).map fun x => (x / 134217728).toNat

def bad (n : ℕ) : Bool := states.contains n

theorem front_divisible :
    ∀ x ∈ frontFrom 27 22517425489277, 0 < x ∧ x % 134217728 = 0 := by
  decide +kernel

theorem states_length : states.length = 1741 := by decide +kernel

theorem states_bounds : ∀ n ∈ states, 127111456 ≤ n ∧ n ≤ 22517425489277 := by
  decide +kernel

theorem states_extremes : bad 127111456 = true ∧ bad 22517425489277 = true := by
  decide +kernel

end CollatzConjecture.DeepSlicePredSix
