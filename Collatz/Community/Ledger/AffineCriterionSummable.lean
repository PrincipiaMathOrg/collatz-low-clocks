import Collatz.Community.Ledger.AffineCriterionBasin

/-!
# Summable adjacent label changes give both open steps
(delegate lean-97433e930739)

`collatz_of_summable_adjChanges`: if the adjacent-change densities
of `reachesOneBool` are summable across dyadic scales
(`SummableAdjChanges reachesOneBool`), then both open steps hold:
`NoNontrivialCycle ∧ NoDivergentOrbit`.

Proof: by contradiction. Failure of the conjunction gives both
colours positive upper density by landed
`reachesOneBool_both_pos_upper_density_of_not_collatz`; landed
`not_both_pos_upper_density_of_summable_adj` refutes that under
`HasFinDefects reachesOneBool` (witness `reachesOneBool_finDefect`
at defect bound `1`) plus the summability hypothesis.

The hypothesis `SummableAdjChanges reachesOneBool` is NOT proved
here; no density estimate for `reachesOneBool` adjacent changes is
claimed. The optional dyadic-octave rate statement from the
delegate is omitted: its passage lemma
`summableAdjChanges_of_dyadic_octaves` is `private` in
`AffineCriterionBasin.lean`, so that form would need the lemma
exposed or re-proved.
-/

namespace CollatzConjecture.AffineCriterion

/-- Summable adjacent label changes of `reachesOneBool` imply both
open steps. The summability hypothesis remains open; this lowers
the adjacent-pair criterion threshold from any fixed polynomial
rate to any summable rate, using only landed lemmas. -/
theorem collatz_of_summable_adjChanges
    (h : SummableAdjChanges reachesOneBool) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  by_contra hbad
  obtain ⟨h1, h0⟩ :=
    reachesOneBool_both_pos_upper_density_of_not_collatz hbad
  exact not_both_pos_upper_density_of_summable_adj
    ⟨1, reachesOneBool_finDefect⟩ h h1 h0

end CollatzConjecture.AffineCriterion
