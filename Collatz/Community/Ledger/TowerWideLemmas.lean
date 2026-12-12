import Collatz.Community.Ledger.Row314TowerTwoHelper
import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Rank-free consequences: the tower links and the wide receipt builder

* `Row314TowerTwoHelper` links as label statements: for every shortcut-invariant `P`,
  `P B ↔ P c1`, `P (9c1−1) ↔ P c2`, `P (9c2−1) ↔ P (9B−1)` on the whole class
  `h ≡ −1 (mod 2^39)`; hence `Q c1 → Q c2 → Q B` (`tower_of_helpers`), with no rank.
* `receipt_wide`: a strong pure receipt from 256-step blocks (`PureStrongReceipt4096.run`)
  plus an 8-step tail, for any `t` and any lower clock `8(r + 32k) + exponent t`.
-/

namespace CollatzConjecture.TowerWideLemmas
open Function
open Row314TowerTwoHelper (BB c1 c2)

private theorem label_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, _ => Iff.rfl
  | k+1, x => by
    rw [iterate_succ_apply]
    exact (inv x).trans (label_iter inv k _)

private theorem meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a b i j : ℕ}
    (e : shortcutStep^[i] a = shortcutStep^[j] b) : P a ↔ P b :=
  (label_iter inv i a).trans (e ▸ (label_iter inv j b).symm)

theorem link1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    P (BB z) ↔ P (c1 z) := meet inv (Row314TowerTwoHelper.meet1 z)
theorem link2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    P (9 * c1 z - 1) ↔ P (c2 z) := meet inv (Row314TowerTwoHelper.meet2 z)
theorem link3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    P (9 * c2 z - 1) ↔ P (9 * BB z - 1) := meet inv (Row314TowerTwoHelper.meet3 z)

/-- Comparisons at both helpers give the comparison at the tower caller (no rank needed). -/
theorem tower_of_helpers {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (q1 : P (c1 z) ↔ P (9 * c1 z - 1)) (q2 : P (c2 z) ↔ P (9 * c2 z - 1)) :
    P (BB z) ↔ P (9 * BB z - 1) :=
  (link1 inv z).trans (q1.trans ((link2 inv z).trans (q2.trans (link3 inv z))))

open MixedLateSquare PureCurrentCylinder

/-- A strong pure receipt from `k` wide blocks of 256 steps and `r` packed blocks of 8. -/
theorem receipt_wide (t r k n : ℕ)
    (c : 2^500 * PurePackedSteps.steps r
      (PureStrongReceipt4096.run k (3^(11*MixedLateSquare.grade t+5)-1)) < source t)
    (d : 2^500 * PurePackedSteps.steps n (3^(7*MixedLateSquare.grade t+6)-17) < source t) :
    receipt t (8*(r + 32*k) + exponent t) (8*n + exponent t) := by
  apply PureStrongReceipt4096.receipt_of_arms
  · rw [show 8*(r + 32*k) = 8*r + 256*k by ring, iterate_add_apply,
      ← PureStrongReceipt4096.run_eq, ← PurePackedSteps.steps_eq]
    exact c
  · rw [← PurePackedSteps.steps_eq]
    exact d

#print axioms tower_of_helpers
#print axioms receipt_wide
end CollatzConjecture.TowerWideLemmas
