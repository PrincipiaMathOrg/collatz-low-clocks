import Collatz.Community.Ledger.OneFamilyPaperSourceRule

namespace CollatzConjecture.RequestPathSelection
open TriplingOneFamilySparseRequests

/-- The ordinary steps and all comparisons requested by this particular source. -/
def Edge (rays : List RequestRay) (m a b : ℕ) : Prop :=
  b = shortcutStep a ∨
    ∃ r ∈ rays, ∃ t, source r t = m ∧ a = parent r t ∧ b = 9 * parent r t - 1

/-- Independent-clock reachability allowing these comparisons. -/
def Linked (rays : List RequestRay) (m : ℕ) : ℕ → ℕ → Prop :=
  Relation.EqvGen (Edge rays m)

/-- A source rule forces a finite path to a smaller positive integer using
only ordinary steps and comparisons requested by that very source. -/
theorem path_to_smaller {rays : List RequestRay} (raw : SourceRule rays)
    {m : ℕ} (hm : 1 < m) :
    ∃ y, 0 < y ∧ y < m ∧ Linked rays m m y := by
  let P : ℕ → Prop := Linked rays m m
  have eqv : Equivalence (Linked rays m) := Relation.EqvGen.is_equivalence _
  have move {a b : ℕ} (e : Edge rays m a b) : P a ↔ P b := by
    have ab : Linked rays m a b := Relation.EqvGen.rel _ _ e
    exact ⟨fun h => eqv.trans h ab, fun h => eqv.trans h (eqv.symm ab)⟩
  have hp : ∀ a, P a ↔ P (shortcutStep a) :=
    fun a => move (Or.inl rfl)
  have gates : ∀ r ∈ rays, ∀ t, source r t = m → Q P (parent r t) := by
    intro r hr t ht
    exact move (Or.inr ⟨r, hr, t, ht, rfl, rfl⟩)
  obtain ⟨y, py, lt, lab⟩ := raw P hp m hm gates
  exact ⟨y, py, lt, lab.mp (eqv.refl m)⟩

/-- The path theorem for the literal paper requests. -/
theorem paper_path {m : ℕ} (hm : 1 < m) :
    ∃ y, 0 < y ∧ y < m ∧ Linked TriplingMersenneSupport.paperRequests m m y :=
  path_to_smaller OneFamilyPaperSourceRule.sourceRule_paperRequests hm

end CollatzConjecture.RequestPathSelection
