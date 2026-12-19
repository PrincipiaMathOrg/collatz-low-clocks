import Mathlib.Tactic

/-
The 15 `n = 24` receiver variants: table arithmetic.

Context (REPORT_RECVAR.md §2, part lean-d3fdf8d7240d): fifteen
receiver templates, all `a = 3, n = 24, o = 19`, slope
`alpha = 2^30 / 3^19 < 1`, safety min-ratio `3/4`, one address class
mod `3^19` each, pairwise disjoint and disjoint from the q=14 class
`89591314 mod 3^18`.  Fourteen have a uniform guard-`2^77`
`Small(c)` word certificate with clocks 47–97; one needs guard
`2^79`.  Together with q=14 and q=15 the address union is
`3^-18 + 16 * 3^-19 = 19 / 3^19`.

This file formalises the table arithmetic only; the bridge
verification, safety and word certificates are separate interfaces.
-/

namespace ReceiverVariants15

/-- The fifteen address residues `k0 mod 3^19`, in table order. -/
def residues : List ℕ :=
  [39780069, 76836730, 339609601, 377510323, 396055624, 555665071,
   639439133, 799942036, 946327423, 1043917681, 1052126770, 1064490304,
   1108977853, 1122692935, 1161494689]

/-- Guard-77 `Small(c)` clocks in table order; `0` marks the one
variant needing deeper guard `G = 79` (the 13th). -/
def clocks : List ℕ :=
  [94, 81, 67, 47, 81, 70, 67, 59, 81, 67, 59, 59, 0, 59, 97]

theorem residues_length : residues.length = 15 := by decide

theorem clocks_length : clocks.length = 15 := by decide

/-- Pairwise disjoint address classes: residues are distinct. -/
theorem residues_nodup : residues.Nodup := by decide

/-- Every residue is a genuine class mod `3^19`. -/
theorem residues_lt : ∀ k ∈ residues, k < 3 ^ 19 := by decide

/-- Disjoint from q=14: no residue reduces to `89591314 mod 3^18`. -/
theorem disjoint_q14 : ∀ k ∈ residues, k % 3 ^ 18 ≠ 89591314 := by
  decide

/-- Slope `alpha = 2^30 / 3^19 < 1`, cleared form. -/
theorem alpha_lt_one : 2 ^ 30 < 3 ^ 19 := by norm_num

/-- Fourteen guard-77 certificates with clocks in `[47, 97]`, and
exactly one deeper-guard variant. -/
theorem clocks_shape :
    (clocks.filter (· ≠ 0)).length = 14 ∧
    (clocks.filter (· = 0)).length = 1 ∧
    ∀ i ∈ clocks, i = 0 ∨ (47 ≤ i ∧ i ≤ 97) := by
  decide

/-- Address union with q=14 and q=15: `3^-18 + 16 * 3^-19 = 19 / 3^19`,
cleared form. -/
theorem union_density : 3 + 16 = 19 ∧ (19 : ℚ) / 3 ^ 19 =
    1 / 3 ^ 18 + 16 / 3 ^ 19 := by
  constructor
  · norm_num
  · norm_num

/-- The fifteen variants alone contribute address density `15 / 3^19`,
disjoint from q=14's `3 / 3^19`. -/
theorem variants_density : (15 : ℚ) / 3 ^ 19 + 3 / 3 ^ 19 = 18 / 3 ^ 19 := by
  norm_num

end ReceiverVariants15
