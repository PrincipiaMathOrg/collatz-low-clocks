import Mathlib.Tactic

/-!
Predecessor-chain ratio on `x + 1`: correct identities and a refutation
of the general formula claimed in note n-87c0901d1d
(part lean-ceeb467652e7).

The note claimed that a predecessor chain from `n` with `a` doubling
predecessors (`y ↦ 2y`) and `b` odd predecessors (`y ↦ (2y-1)/3`), in
any order, reaches `x` with `x + 1 = 2^(a+b) (n+1) / 3^b`, deducing
`b ≤ v₃(n+1)` and a predecessor-tree minimum of
`(2/3)^v₃(n+1) (n+1) - 1`.

That is false. Doubling sends `x + 1` to `2x + 1`, not to `2(x + 1)`.
Concrete counterexample: the chain `3 → 5 → 8 → 4` under the shortcut
step has `a = 1` doubling predecessor (`4 ↦ 8`) and `b = 2` odd
predecessors (`8 ↦ 5 ↦ 3`), yet `x + 1 = 4 ≠ 40/9 = 2^3 * 5 / 3^2`,
`b = 2 > v₃(5) = 0`, and the predecessor tree of `4` contains `3`,
below the claimed minimum `4`.

What is true, and proved here:
* the odd-predecessor identity `3 * (x + 1) = 2 * (y + 1)`;
* the doubling identity `(2y) + 1 = 2 * (y + 1) - 1`;
* the pure odd-predecessor shape-B attainment
  `4B - 1 → 6B - 1 → 9B - 1` for `B ≡ 1 [MOD 3]`
  (attainment only; the global tree minimum is NOT proved here).

Standalone Mathlib file restating `shortcutStep` with its landed
definition, to avoid the ledger import chain.
-/

namespace CollatzConjecture.PredecessorChainRatio

/-- The shortcut Collatz step, as landed in the ledger. -/
def shortcutStep (x : ℕ) : ℕ := if Even x then x / 2 else (3 * x + 1) / 2

/-- Doubling predecessor: `x + 1` maps to `2x + 1 = 2(x + 1) - 1`,
not to `2(x + 1)`. This is where the claimed ratio formula breaks. -/
theorem doubling_add_one (y : ℕ) : (2 * y) + 1 = 2 * (y + 1) - 1 := by
  omega

theorem doubling_add_one_ne (y : ℕ) : (2 * y) + 1 ≠ 2 * (y + 1) := by
  omega

/-- Odd predecessor: for `y % 3 = 2`, `x = (2y - 1) / 3` satisfies
`3 * (x + 1) = 2 * (y + 1)`, i.e. `x + 1 = (2/3) * (y + 1)`. -/
theorem odd_pred_add_one {y : ℕ} (hy : y % 3 = 2) :
    3 * (((2 * y - 1) / 3) + 1) = 2 * (y + 1) := by
  omega

/-- The counterexample chain, forward: `3 → 5 → 8 → 4`. -/
theorem chain_steps :
    shortcutStep 3 = 5 ∧ shortcutStep 5 = 8 ∧ shortcutStep 8 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold shortcutStep <;> norm_num

/-- So `3` lies in the predecessor tree of `4`, reached with one
doubling predecessor (`4 ↦ 8`) and two odd predecessors
(`8 ↦ 5 ↦ 3`). -/
theorem three_reaches_four :
    Relation.ReflTransGen (fun a b => shortcutStep a = b) 3 4 := by
  obtain ⟨h3, h5, h8⟩ := chain_steps
  exact (Relation.ReflTransGen.head h3
    (Relation.ReflTransGen.head h5
      (Relation.ReflTransGen.single h8)))

/-- The claimed ratio formula fails on this chain:
`3 + 1 = 4 ≠ 40 / 9 = 2^(1+2) * (4 + 1) / 3^2`. -/
theorem ratio_formula_counterexample :
    ((3 : ℚ) + 1) ≠ 2 ^ (1 + 2) * (4 + 1) / 3 ^ 2 := by
  norm_num

/-- The claimed bound `b ≤ v₃(n + 1)` fails on this chain:
`b = 2` but `v₃(4 + 1) = v₃(5) = 0`. Doublings do replenish the
3-adic valuation of `x + 1` (here `8 + 1 = 9`). -/
theorem odd_count_bound_counterexample :
    ¬ (3 ^ 2 ∣ (4 + 1)) := by
  decide

/-- The claimed predecessor-tree minimum fails for `n = 4`:
the formula gives `(2/3)^0 * 5 - 1 = 4`, but `3` is in the tree. -/
theorem tree_minimum_counterexample :
    Relation.ReflTransGen (fun a b => shortcutStep a = b) 3 4 ∧ 3 < 4 :=
  ⟨three_reaches_four, by norm_num⟩

/-- Pure odd-predecessor shape-B attainment: for `B ≡ 1 [MOD 3]`,
`4B - 1 → 6B - 1 → 9B - 1` by two odd-predecessor steps in reverse.
This shows `4B - 1` is attained in the predecessor tree of `9B - 1`;
it does not prove no smaller point exists. -/
theorem shapeB_pure_odd_chain {B : ℕ} (hB : B % 3 = 1) :
    shortcutStep (4 * B - 1) = 6 * B - 1 ∧
      shortcutStep (6 * B - 1) = 9 * B - 1 := by
  have h1 : ¬ Even (4 * B - 1) := by
    rintro ⟨k, hk⟩
    omega
  have h2 : ¬ Even (6 * B - 1) := by
    rintro ⟨k, hk⟩
    omega
  constructor <;> unfold shortcutStep
  · rw [ite_eq_right h1]; omega
  · rw [ite_eq_right h2]; omega

end CollatzConjecture.PredecessorChainRatio
