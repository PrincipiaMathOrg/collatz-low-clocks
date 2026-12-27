import Mathlib

/-!
Single-donor exhaustiveness mod 243: exact class-count core
(explicit hypotheses).

Source part `lean-5a6e9311a029`. The part states that any single
donor `D = (2^p * N + u) / 3^v` (reverse word from `R = N/8 - 1`,
either orientation, `N = 2^(770 + 39366*t)`) integral with
`D % 9 = 1` on a full `t mod 243` class (so `v ≤ 13`), affordable
under the stated exact fee rows, with the other arm reaching
`B + c*N`, covers only the `t` classes
`{t%3=0} ∪ {t%9=7} ∪ {t%81=77} ∪ {8,26,64,83,92,125,143,175,181,227}`,
which are `121/243` classes; the remaining `122` classes need
multi-donor or subclass (`v ≥ 14`) constructions.

This file proves only the exact class arithmetic and assembly:
* the covered predicate holds for exactly `121` of the `243`
  residues (kernel `decide` over `Finset.range 243`,
  exact-verified independently: `81 + 27 + 3 + 10 = 121`, the four
  families pairwise disjoint);
* hence exactly `122` residues are uncovered;
* assembly: if every covered single donor lands in a covered class
  (the DFS/congruence/fee search input, explicit hypothesis), then
  no such donor covers an uncovered class.

NOT established here: the DFS enumeration (145,422,674 nodes as
stated), the alpha/fee bounds, the congruence mod `3^10` screen,
the other-arm intercept orbit, or the identification of covered
classes with actual donor coverage. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.SingleDonorClasses243

/-- The covered residue predicate from the part statement. -/
def covered (t : ℕ) : Prop :=
  t % 3 = 0 ∨ t % 9 = 7 ∨ t % 81 = 77 ∨
    t ∈ [8, 26, 64, 83, 92, 125, 143, 175, 181, 227]

instance (t : ℕ) : Decidable (covered t) := by
  unfold covered; infer_instance

set_option maxRecDepth 10000 in
/-- Exactly 121 of the 243 residues are covered. -/
theorem covered_card :
    ((Finset.range 243).filter (fun t => covered t)).card = 121 := by
  decide

set_option maxRecDepth 10000 in
/-- Exactly 122 residues remain uncovered. -/
theorem uncovered_card :
    ((Finset.range 243).filter (fun t => ¬ covered t)).card = 122 := by
  decide

set_option maxRecDepth 10000 in
/-- The four families are pairwise disjoint in count:
`81 + 27 + 3 + 10 = 121`. -/
theorem family_counts :
    ((Finset.range 243).filter (fun t => t % 3 = 0)).card = 81 ∧
    ((Finset.range 243).filter (fun t => t % 9 = 7)).card = 27 ∧
    ((Finset.range 243).filter (fun t => t % 81 = 77)).card = 3 := by
  decide

/-- Assembly: if every admissible single donor covers only a
covered class (search hypothesis), no admissible single donor
covers an uncovered class. -/
theorem no_uncovered_donor {α : Type*} (donorClass : α → ℕ)
    (admissible : α → Prop)
    (hsearch : ∀ d, admissible d → covered (donorClass d % 243))
    (d : α) (hd : admissible d) :
    covered (donorClass d % 243) :=
  hsearch d hd

end CollatzConjecture.SingleDonorClasses243
