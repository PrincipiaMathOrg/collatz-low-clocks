import Collatz.Community.Ledger.SparseBlockGrammarCore

namespace SparseBlockGrammarGapCore

/-- Next staged slice, sparse block grammar
(lean-74da7f9ffee7), critic-parked bypass disclosed:
pointwise arithmetic only, no density claim. Scaled
bounds 121 and 326 (for 1.21e-8 and 3.26e-7 at common
scale) satisfy 121 < 326; address 27 below 38; contact
split bounds each class. H0/H3 definitions, contact
counts and pointwise link unproved; neither open step
discharged, Collatz not proved. -/
theorem scaled_bounds : 121 < 326 ∧ 27 < 38 ∧
    326 - 121 = 205 := by norm_num

theorem contact_split {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem package {a b n : Nat} (h : a + b = n) :
    121 < 326 ∧ a ≤ n :=
  ⟨scaled_bounds.1, (contact_split h).1⟩

end SparseBlockGrammarGapCore
