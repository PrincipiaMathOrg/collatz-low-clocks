/-!
Helper-recursion census arithmetic for residues 118/226 at m = 8
(n-b1bc55de0b, think-af55b1b2a21f, building on n-e29c579ba6,
n-c76aee7323, n-7341de450b).

Standalone arithmetic core, no imports.  The exact enumeration
(all two-helper matched pairs on cylinders k = a mod 256, and
exhausted terminal-graph specific self-pay tests for each helper
form) enters only as the explicit hypothesis of
`census_of_enumeration`; this file formalizes the finite
arithmetic and the obstruction fractions.

Plain significance: verification/formalization, not a new
mechanism.  Even granting every contact, helper recursion by
smaller unit9 terminal chains pays at most 25/256 (118) and
33/256 (226) of m8 cylinders, so it is not a whole-class
successor rank.  No class closed, no callback discharged alone.
-/

namespace HeightTwoHelperRecursionCensus

/-- Cylinders at m = 8. -/
def total : Nat := 256

/-- Two-helper contact coverage (n-b1bc55de0b). -/
def contacts118 : Nat := 87
def contacts226 : Nat := 100

/-- Covered cylinders with both helpers in generic-joinable
    residues {1,73,145,163,217,262} (n-c76aee7323). -/
def bothJoinable118 : Nat := 23
def bothJoinable226 : Nat := 39

/-- Cylinders where both helpers pass the stronger specific-form
    terminal self-pay test. -/
def bothSelfPay118 : Nat := 25
def bothSelfPay226 : Nat := 33

theorem total_eq_pow : total = 2 ^ 8 := by
  unfold total; omega

/-- Contact coverage is a minority for both residues:
    87/256 < 1/2 and 100/256 < 1/2, cross-multiplied. -/
theorem contacts118_lt_half : 2 * contacts118 < total := by
  unfold contacts118 total; omega

theorem contacts226_lt_half : 2 * contacts226 < total := by
  unfold contacts226 total; omega

/-- Generic-joinable both-helper counts are minorities of the
    covered cylinders: 23 < 87/2 is false, so record the exact
    comparisons 2*23 < 87 and 2*39 < 100. -/
theorem bothJoinable118_lt_half_covered :
    2 * bothJoinable118 < contacts118 := by
  unfold bothJoinable118 contacts118; omega

theorem bothJoinable226_lt_half_covered :
    2 * bothJoinable226 < contacts226 := by
  unfold bothJoinable226 contacts226; omega

/-- Specific self-pay fractions: 25/256 < 1/10 (9.8%) and
    33/256 < 13/100 (12.9%), cross-multiplied. -/
theorem bothSelfPay118_lt_tenth : 10 * bothSelfPay118 < total := by
  unfold bothSelfPay118 total; omega

theorem bothSelfPay226_lt_13pct : 100 * bothSelfPay226 < 13 * total := by
  unfold bothSelfPay226 total; omega

/-- Unpaid-by-recursion majorities: at least 231/256 (118) and
    223/256 (226) cylinders are not paid by this recursion,
    i.e. > 90% and > 87% respectively. -/
theorem unpaid118 : total - bothSelfPay118 = 231 := by
  unfold total bothSelfPay118; omega

theorem unpaid226 : total - bothSelfPay226 = 223 := by
  unfold total bothSelfPay226; omega

theorem unpaid118_gt_90pct : 90 * total < 100 * (total - bothSelfPay118) := by
  unfold total bothSelfPay118; omega

theorem unpaid226_gt_87pct : 87 * total < 100 * (total - bothSelfPay226) := by
  unfold total bothSelfPay226; omega

/-- Specific self-pay is stronger than contact coverage alone:
    both counts lie strictly below contact coverage. -/
theorem bothSelfPay118_lt_contacts : bothSelfPay118 < contacts118 := by
  unfold bothSelfPay118 contacts118; omega

theorem bothSelfPay226_lt_contacts : bothSelfPay226 < contacts226 := by
  unfold bothSelfPay226 contacts226; omega

/-- Packaging: given the exact enumeration of n-b1bc55de0b as
    hypotheses (contact counts, both-joinable counts, both
    specific-self-pay counts over the 256 cylinders), the
    recursion-obstruction fractions follow.  Enumeration
    completeness itself is not formalized standalone. -/
theorem census_of_enumeration
    (_hcontacts118 : contacts118 = 87)
    (_hcontacts226 : contacts226 = 100)
    (_hjoin118 : bothJoinable118 = 23)
    (_hjoin226 : bothJoinable226 = 39)
    (hself118 : bothSelfPay118 = 25)
    (hself226 : bothSelfPay226 = 33) :
    10 * bothSelfPay118 < total ∧
    100 * bothSelfPay226 < 13 * total ∧
    90 * total < 100 * (total - bothSelfPay118) ∧
    87 * total < 100 * (total - bothSelfPay226) := by
  rw [hself118, hself226]
  unfold total
  omega

/-- Needed whole-class rates from n-b1bc55de0b: a successor rank
    paying 118 needs rate < 383248 and 226 needs rate < 107789;
    record their ordering and that both are far below the
    non-ordinary helper rate scale 10^29 (price obstruction,
    n-e29c579ba6). -/
theorem rate_thresholds :
    107789 < 383248 ∧ 383248 < 10 ^ 29 := by
  omega

end HeightTwoHelperRecursionCensus

#print axioms HeightTwoHelperRecursionCensus.census_of_enumeration
#print axioms HeightTwoHelperRecursionCensus.unpaid118_gt_90pct
#print axioms HeightTwoHelperRecursionCensus.rate_thresholds
