import Mathlib

namespace CollatzConjecture.PrevEquivalenceTruthTable

/-- Bad-case predicate: certificate present but discriminant failing.
Explicit-predicate interface; identifying actual Disc/Cert values
with `cert`/`disc` is an unproved input. -/
def BadCase (cert disc : Prop) : Prop := cert ∧ ¬ disc

theorem truth_table (cert disc : Prop) :
    (cert → disc → ¬ BadCase cert disc) ∧
    (cert → ¬ disc → BadCase cert disc) ∧
    (¬ cert → disc → ¬ BadCase cert disc) ∧
    (¬ cert → ¬ disc → ¬ BadCase cert disc) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ hd hbad; exact hbad.2 hd
  · intro hc hd; exact ⟨hc, hd⟩
  · intro hc _ hbad; exact hc hbad.1
  · intro hc _ hbad; exact hc hbad.1

theorem not_badCase_iff (cert disc : Prop) :
    ¬ BadCase cert disc ↔ (cert → disc) := by
  constructor
  · intro h hc
    by_contra hd
    exact h ⟨hc, hd⟩
  · intro h hbad
    exact hbad.2 (h hbad.1)

end CollatzConjecture.PrevEquivalenceTruthTable
