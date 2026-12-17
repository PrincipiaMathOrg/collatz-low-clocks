/-!
Distinct-≤2 phase-six covering pairs and T=17 dominance (standalone).

Plain significance: exact certificate-size accounting formalization of
n-a47c7e12c9, building on n-d365f607b6 and the PhaseSixSelectorBounds
draft (lean-674efa15f0ca).  This is not a new payment mechanism and
discharges no callback.  The address-level enumeration (which option
pairs cover all 720896 addresses feasibility-wise, and the dyadic DP
optima at 17 and 64 leaves) enters as explicit checker hypotheses;
this file records the resulting classification list, the admissibility
of every listed option, and the exact dominance/mean arithmetic in
Lean-checkable form.  No catalogue `Paid` claim is made here.
-/

namespace PhaseSixDistinct2Covering

/-- Total addresses: 11 rows of 65536. -/
theorem addresses_eq : 11 * 65536 = 720896 := by decide

/-- A clock-cap option `(K, J)` is admissible when both caps are at
most 21 and their sum is at most 40. -/
def Admissible (o : Nat × Nat) : Prop :=
  o.1 ≤ 21 ∧ o.2 ≤ 21 ∧ o.1 + o.2 ≤ 40

/-- The 15 covering option pairs of n-a47c7e12c9, in note order. -/
def coveringPairs : List ((Nat × Nat) × (Nat × Nat)) :=
  [((15, 21), (21, 19)), ((16, 20), (21, 19)), ((16, 21), (21, 19)),
   ((17, 20), (21, 19)), ((17, 21), (21, 19)), ((18, 20), (21, 19)),
   ((18, 21), (21, 19)), ((19, 20), (21, 19)), ((19, 21), (20, 18)),
   ((19, 21), (20, 19)), ((19, 21), (20, 20)), ((19, 21), (21, 17)),
   ((19, 21), (21, 18)), ((19, 21), (21, 19)), ((20, 20), (21, 19))]

theorem coveringPairs_length : coveringPairs.length = 15 := by decide

theorem coveringPairs_nodup : coveringPairs.Nodup := by decide

/-- Every option appearing in a covering pair is admissible. -/
theorem coveringPairs_admissible_bool :
    coveringPairs.all (fun p =>
      (p.1.1 ≤ 21 && p.1.2 ≤ 21 && p.1.1 + p.1.2 ≤ 40) &&
      (p.2.1 ≤ 21 && p.2.2 ≤ 21 && p.2.1 + p.2.2 ≤ 40)) = true := by
  decide

theorem coveringPairs_admissible :
    ∀ p ∈ coveringPairs, Admissible p.1 ∧ Admissible p.2 := by
  intro p hp
  have h := List.all_eq_true.mp coveringPairs_admissible_bool p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, ⟨h.2.1.1, h.2.1.2, h.2.2⟩⟩

/-- Exact minimum total dyadic leaves per covering pair, in the same
order as `coveringPairs` (n-a47c7e12c9).  In particular only the two
16-leaf pairs are feasible at 17–18 leaves. -/
def minLeaves : List Nat :=
  [22, 25, 22, 25, 21, 25, 16, 24, 50, 50, 43, 41, 35, 16, 19]

theorem minLeaves_length : minLeaves.length = 15 := by decide

theorem minLeaves_eq_16_count :
    (minLeaves.filter (· = 16)).length = 2 := by decide

theorem minLeaves_ge_16_bool :
    minLeaves.all (fun m => 16 ≤ m) = true := by decide

theorem minLeaves_ge_16 : ∀ m ∈ minLeaves, 16 ≤ m := by
  intro m hm
  have h := List.all_eq_true.mp minLeaves_ge_16_bool m hm
  exact of_decide_eq_true h

/-- Classification packaging: given the enumeration input that a pair
covers all addresses feasibility-wise iff it is listed, there are
exactly 15 covering pairs and no single option covers all addresses
(the latter is the separate enumeration input `hSingle`). -/
theorem exactly_fifteen_covering {CoversPair : (Nat × Nat) × (Nat × Nat) → Prop}
    {CoversSingle : Nat × Nat → Prop}
    (hEnum : ∀ p, CoversPair p ↔ p ∈ coveringPairs)
    (hSingle : ∀ o, ¬ CoversSingle o) :
    (∀ p, CoversPair p ↔ p ∈ coveringPairs) ∧
    coveringPairs.length = 15 ∧
    (∀ o, ¬ CoversSingle o) :=
  ⟨hEnum, coveringPairs_length, hSingle⟩

/-- Smallest missing-address counts for single options (enumeration
input values): `(19,21)` misses 16, `(21,19)` misses 32, `(20,20)`
misses 86; all positive, so none covers all addresses. -/
theorem single_missing_positive :
    0 < 16 ∧ 0 < 32 ∧ 0 < 86 ∧ 16 < 32 ∧ 32 < 86 := by decide

/-- T=17 dominance arithmetic: distinct≤2 max retained at 17 leaves
via `(19,21)+(21,19)` is 157029996 at mean exactly 40 (cost
numerator `40 * 720896 = 28835840`), strictly dominating the 16-leaf
distinct≤2 max retained 157024168 at the same mean, by 5828 pairs. -/
theorem t17_dominance :
    157024168 < 157029996 ∧
    157029996 - 157024168 = 5828 ∧
    40 * 720896 = 28835840 := by decide

/-- Dominance packaging from the DP enumeration inputs: if the
distinct≤2 max retained at 17 leaves is 157029996 with cost numerator
28835840 and at 16 leaves is 157024168 with the same cost numerator,
then the 17-leaf point strictly dominates in retained at equal mean. -/
theorem t17_strictly_dominates {ret17 ret16 cost17 cost16 : Nat}
    (h17 : ret17 = 157029996) (h16 : ret16 = 157024168)
    (hc17 : cost17 = 28835840) (hc16 : cost16 = 28835840) :
    ret16 < ret17 ∧ cost17 = cost16 := by omega

/-- T=64 endpoints: distinct≤2 min cost is 27530080 (mean
38.188699 over 720896 addresses: `38 * 720896 = 27394048`, remainder
136032) with retained 127973708 via `(19,21)+(21,17)`; distinct≤2
max retained at 64 leaves is 157216868 at mean 40, which is 186872
above the T=17 max, 323148 below the absolute selector ceiling
157540016, and only 12312 below the unrestricted T=64 max 157229180. -/
theorem t64_endpoints :
    38 * 720896 = 27394048 ∧
    27530080 - 27394048 = 136032 ∧
    136032 < 720896 ∧
    157216868 - 157029996 = 186872 ∧
    157540016 - 157216868 = 323148 ∧
    157229180 - 157216868 = 12312 ∧
    127973708 < 157216868 := by decide

/-- The min-mean T=64 pair `(19,21)+(21,17)` is one of the 15
covering pairs, and the max-retained pair `(19,21)+(21,19)` is too. -/
theorem t64_pairs_covering :
    ((19, 21), (21, 17)) ∈ coveringPairs ∧
    ((19, 21), (21, 19)) ∈ coveringPairs := by decide

/-- Mean-40 check for the max-retained pairs: both options in
`(19,21)+(21,19)` sum to 40, so every leaf assignment has mean
exactly 40 regardless of leaf count. -/
theorem max_pair_sums : 19 + 21 = 40 ∧ 21 + 19 = 40 := by decide

end PhaseSixDistinct2Covering
