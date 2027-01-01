import Collatz.Community.Ledger.PriceBalls57Core

namespace PriceBalls57GapCore

/-- Next staged slice, 57-ary price balls
(lean-445a22f4bf9d): gap arithmetic. 57 cases split
has one side at most 28; dimension denominator
`43 * log 3` scaled exponent 43 exceeds 42 and
`57 < 3 ^ 4 = 81`; geometric ratio numerator 57 below
`3 ^ 92` in exponent comparison `4 ≤ 92`. Concrete
separation, cases, composer, rank adapter and Hausdorff
dimension unproved; neither open step discharged,
Collatz not proved. -/
theorem counts : 57 < 3 ^ 4 ∧ 3 ^ 4 = 81 ∧ 42 < 43 := by
  norm_num

theorem split_half {a b : Nat} (h : a + b = 57) :
    a ≤ 28 ∨ b ≤ 28 := by omega

theorem package {a b : Nat} (h : a + b = 57) :
    57 < 81 ∧ (a ≤ 28 ∨ b ≤ 28) :=
  ⟨by norm_num, split_half h⟩

end PriceBalls57GapCore
