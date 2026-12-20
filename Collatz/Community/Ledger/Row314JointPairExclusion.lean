import Collatz.Community.Ledger.Row314JointPhysicalCharges
import Collatz.Community.Ledger.ShortcutBasics

/-!
# A Guarded issuer is excluded by one small preimage on each arm

Part lean-00a334b6242f, the uniform lemma behind the 484 incidence exclusions of n-33c656a2c6.

Under `Guard h`, `Base Extra h`, `h ≡ 7 mod 8` and `SparsePrior B`, suppose `x` meets the issuer
`parent h` and `y` meets `9 parent h - 1`, with `393218 x ≤ B` and `393218 y ≤ B`. Then
`Row314JointPhysicalCharges.interval_of_prior` makes `x` and `y` reach `1`. Meeting transports this
to both issuer arms (`ShortcutMeets.label`), which `Row314RelayCrown.block` forbids.

`ShortcutMeets a b` is `∃ i j, shortcutStep^[i] a = shortcutStep^[j] b`. It covers forced forward
steps on either side (`shortcutMeets_iterate`) and actual backward words (an inverse word from `z`
to `w` gives `shortcutStep^[k] w = z`).
-/

namespace CollatzConjecture.Row314JointPairExclusion

open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base)
open Row314JointPhysicalCharges (SparsePrior interval_of_prior)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- **Pair exclusion.** One small preimage on each issuer arm excludes the Guarded issuer under
`SparsePrior`. -/
theorem pair_excludes {h B x y : ℕ} (gd : Guard h) (res : Base Extra h) (ph : h % 8 = 7)
    (prior : SparsePrior B) (px : 0 < x) (py : 0 < y)
    (cx : 393218 * x ≤ B) (cy : 393218 * y ≤ B)
    (mx : ShortcutMeets x (parent h)) (my : ShortcutMeets y (9 * parent h - 1)) : False := by
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  exact Row314RelayCrown.block gd res ph ((mx.label inv).mp (interval_of_prior prior px cx))
    ((my.label inv).mp (interval_of_prior prior py cy))

/-- The forward form used by most incidences: both arms reach the interval after forced
shortcuts, at clocks `i` and `j`. -/
theorem forward_excludes {h B i j : ℕ} (gd : Guard h) (res : Base Extra h) (ph : h % 8 = 7)
    (prior : SparsePrior B)
    (px : 0 < shortcutStep^[i] (parent h)) (py : 0 < shortcutStep^[j] (9 * parent h - 1))
    (cx : 393218 * shortcutStep^[i] (parent h) ≤ B)
    (cy : 393218 * shortcutStep^[j] (9 * parent h - 1) ≤ B) : False :=
  pair_excludes gd res ph prior px py cx cy (shortcutMeets_iterate i (parent h)).symm
    (shortcutMeets_iterate j (9 * parent h - 1)).symm

#print axioms pair_excludes
#print axioms forward_excludes

end CollatzConjecture.Row314JointPairExclusion
