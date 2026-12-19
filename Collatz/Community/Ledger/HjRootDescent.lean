import Collatz.Ledger.BasinDensityBridge

/-!
# `H_j` roots are exactly non-descending `m` (n-8048dca9b1 §3)

`H j m : ∀ i, 1 ≤ i ≤ 5j → m ≤ T^i m` (n-3d0d8696de / n-5fa190cbf1).
* `not_H_of_drop`: a drop `T^i m < m` with `1 ≤ i ≤ 5j` excludes `H_j(m)`;
* `root_forever_iff`: `m` is an `H_j` root for every admissible `j` (`m^512 ≤ 2^j`) iff
  `m` never drops below itself (`τ(m) = ∞`). So a fixed root persists for all large `j` exactly
  when `m` is a counterexample to descent, and "no `H_j` root for large `j`" is descent with a
  uniform rate.

Item (1) of n-8048dca9b1 (the length-`5j` word determines `m mod 2^{5j}`) is the landed
`ParityWordResidue` (word/residue bijection) and is not repeated here.
-/

namespace CollatzConjecture.HjRootDescent

/-- `H_j(m)`: the shortcut orbit of `m` stays `≥ m` for steps `1..5j`. -/
def H (j m : ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ 5 * j → m ≤ shortcutStep^[i] m

theorem not_H_of_drop (j m i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ 5 * j)
    (hdrop : shortcutStep^[i] m < m) : ¬ H j m :=
  fun hH => absurd (hH i hi1 hi) (not_le.mpr hdrop)

theorem root_forever_iff (m : ℕ) :
    (∀ j, m ^ 512 ≤ 2 ^ j → H j m) ↔ ∀ i, 1 ≤ i → m ≤ shortcutStep^[i] m := by
  constructor
  · intro h i hi
    have h2 : m < 2 ^ m := by
      first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow m | exact Nat.lt_two_pow_self m
    have hj : m ^ 512 ≤ 2 ^ (512 * m + i) := by
      calc m ^ 512 ≤ (2 ^ m) ^ 512 := Nat.pow_le_pow_left h2.le 512
        _ = 2 ^ (m * 512) := (pow_mul 2 m 512).symm
        _ ≤ 2 ^ (512 * m + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact h _ hj i hi (by omega)
  · intro h j _ i hi _
    exact h i hi

end CollatzConjecture.HjRootDescent
