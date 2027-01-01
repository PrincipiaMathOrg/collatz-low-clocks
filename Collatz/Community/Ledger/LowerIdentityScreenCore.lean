import Mathlib

/-!
e ≤ 6 lower-identity predecessor screen: exact residue-lift and
assembly core (explicit hypotheses).

Source part `lean-c02b44684f20`. The part states: at the original
unit-price owner, the bounded inverse scan for denominator
exponents `0` through `6` is complete; exactly one upper/lower row
has `c = 82 mod 288`, it gives `946 mod 4608`, and every other row
is off; the original price lemma and strict leading slope
comparison then rule out all these statics on sufficiently large
inputs.

This file proves only the exact residue arithmetic and assembly:
* `946 % 288 = 82` and `946 % 4608 = 946` (exact-verified), so the
  stated row is consistent: `946 = 82 + 288 * 3`;
* the lifts of `82 mod 288` to `mod 4608` are exactly the `16`
  residues `82 + 288 * k` for `k < 16` (kernel `decide`), and
  exactly one of them equals `946`;
* assembly: if the scan completeness input holds (exactly one row
  on, giving `946 mod 4608`, all others off — explicit hypothesis)
  and the price/slope input rules out on-row statics for large
  inputs (explicit hypothesis), then no scanned static survives
  on sufficiently large inputs.

NOT established here: the bounded inverse scan or its
completeness for exponents `0..6`, the original price lemma, the
strict leading slope comparison, or the identification of rows
with actual statics. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.LowerIdentityScreenCore

/-- Exact anchors: the on-row residue is consistent. -/
theorem anchors : 946 % 288 = 82 ∧ 946 = 82 + 288 * 3 ∧
    4608 = 288 * 16 := by norm_num

set_option maxRecDepth 10000 in
/-- Exactly 16 lifts of `82 mod 288` to `mod 4608`, exactly one
equal to `946`. -/
theorem lifts_card :
    ((Finset.range 4608).filter (fun c => c % 288 = 82)).card = 16 ∧
    ((Finset.range 4608).filter
      (fun c => c % 288 = 82 ∧ c = 946)).card = 1 := by
  decide

/-- Assembly from scan completeness and price/slope exclusion
hypotheses. -/
theorem no_static_survives {α : Type*} (onRow : α → Prop)
    (survivesLarge : α → Prop)
    (hscan : ∀ r, onRow r → ¬ survivesLarge r)
    (hoff : ∀ r, ¬ onRow r → ¬ survivesLarge r)
    (r : α) : ¬ survivesLarge r := by
  by_cases h : onRow r
  · exact hscan r h
  · exact hoff r h

end CollatzConjecture.LowerIdentityScreenCore
