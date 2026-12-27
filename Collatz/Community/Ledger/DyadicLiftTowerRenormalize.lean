import Mathlib
import Collatz.Community.Ledger.DyadicLiftTowerCore

/-! # Self-similarity of the tower-core pair (m-7b2ee6b43fc2)

`DyadicLiftTowerCore.tower_core` reduces the power-window comparison on its core class to the pair
`(3^M U - 1, 9U - 7)`.  This pair renormalizes: when `U = 8^k s`, both arms run `3k` shortcut
steps in parallel and land on the same pair shape with `M ↦ M + k`, `U ↦ 9^k s`:

`T^(3k) (3^M 8^k s - 1) = 3^(M+k) (9^k s) - 1`,  `T^(3k) (9 · 8^k s - 7) = 9 (9^k s) - 7`.

So for an invariant `P`, `P(3^M U - 1) ↔ P(9U - 7)` at `U = 8^k s` is equivalent to the same
comparison at `(M + k, 9^k s)`: the 2-adic part of `U` in multiples of 3 bits is absorbed. -/

namespace CollatzConjecture.DyadicLiftTowerRenormalize


open CollatzConjecture DyadicLiftTowerCore

/-- The tower-core pair. -/
def pairL (M U : ℕ) : ℕ := 3 ^ M * U - 1
def pairR (U : ℕ) : ℕ := 9 * U - 7

theorem renorm_left (M k s : ℕ) (hs : 1 ≤ s) :
    shortcutStep^[3 * k] (pairL M (8 ^ k * s)) = pairL (M + k) (9 ^ k * s) := by
  have hs' : 1 ≤ 3 ^ M * s := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 3 ^ M * (8 ^ k * s) = 2 ^ (3 * k) * (3 ^ M * s) := by
    rw [show (8 : ℕ) ^ k = 2 ^ (3 * k) by rw [pow_mul]; norm_num]; ring
  unfold pairL
  rw [e, iterate_pow_two_sub_one _ _ hs',
    show (9 : ℕ) ^ k = 3 ^ (2 * k) by rw [pow_mul]; norm_num]
  congr 1
  rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
  ring_nf

theorem renorm_right (k s : ℕ) (hs : 1 ≤ s) :
    shortcutStep^[3 * k] (pairR (8 ^ k * s)) = pairR (9 ^ k * s) := by
  unfold pairR
  rw [show 9 * (8 ^ k * s) = 8 ^ k * (9 * s) by ring, iterate_cycle k (9 * s) (by omega),
    show 9 ^ k * (9 * s) = 9 * (9 ^ k * s) by ring]

/-- **Renormalization.** For `P` invariant under `T`, the tower-core comparison at
`(M, 8^k s)` is the comparison at `(M + k, 9^k s)`. -/
theorem compare_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (M k s : ℕ)
    (hs : 1 ≤ s) :
    (P (pairL M (8 ^ k * s)) ↔ P (pairR (8 ^ k * s))) ↔
      (P (pairL (M + k) (9 ^ k * s)) ↔ P (pairR (9 ^ k * s))) := by
  have it : ∀ j n, P n ↔ P (shortcutStep^[j] n) := by
    intro j
    induction j with
    | zero => intro n; simp
    | succ j ih => intro n; rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)
  rw [it (3 * k) (pairL M _), it (3 * k) (pairR _), renorm_left M k s hs, renorm_right k s hs]

end CollatzConjecture.DyadicLiftTowerRenormalize
