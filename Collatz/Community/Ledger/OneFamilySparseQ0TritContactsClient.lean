import Collatz.Community.Ledger.OneFamilySparseQ0TritContacts
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

namespace CollatzConjecture.OneFamilySparseQ0TritContactsClient

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests)

/-- The first actual record in the unchanged original table. -/
def q0 : RequestRay := ⟨615,576,154,144⟩

theorem original_header : q0 ∈ paperRequests :=
  List.mem_append_left _ (List.mem_cons_self : q0 ∈ TriplingMersenneSupport.initialRequests)

/-- The retained cofactor cut is applied only at this precise q0 incidence. -/
def Removed (r : RequestRay) (v : ℕ) : Prop :=
  r = q0 ∧ ∃ c ∈ OneFamilySparseQ0TritContacts.table, ∃ t : ℕ, v = c.residue + 3^c.q * t

theorem literal_source_parent (v : ℕ) :
    source q0 v = OneFamilySparseQ0TritContacts.source v ∧ parent q0 v = 154+144*v := ⟨rfl,rfl⟩

theorem removed_descent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r : RequestRay} {v : ℕ} (cut : Removed r v) :
    ∃ a, 0<a ∧ a<source r v ∧ (P (source r v) ↔ P a) := by
  obtain ⟨rfl,c,mem,t,rfl⟩ := cut
  exact OneFamilySparseQ0TritContacts.source_descent inv c mem t

/-- All remaining incidences retain their original parent and original source. -/
def FilteredSourceRule : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ n, 1<n →
    (∀ r∈paperRequests, ∀ v, source r v=n → ¬Removed r v → Q P (parent r v)) →
    ∃ y, 0<y ∧ y<n ∧ (P n ↔ P y)

theorem exact_filter : FilteredSourceRule ↔ SourceRule paperRequests := by
  constructor
  · intro narrow P inv n large all
    exact narrow P inv n large (fun r mem v atSource _ => all r mem v atSource)
  · intro original P inv n large remaining
    by_cases cut : ∃ r∈paperRequests, ∃ v, source r v=n ∧ Removed r v
    · obtain ⟨r,_,v,rfl,removed⟩ := cut
      exact removed_descent inv removed
    · apply original P inv n large
      intro r mem v atSource
      exact remaining r mem v atSource (fun h => cut ⟨r,mem,v,atSource,h⟩)

theorem filtered_original : FilteredSourceRule :=
  exact_filter.mpr OneFamilyPaperSourceRule.sourceRule_paperRequests

/-- At a genuine least opposite, every original incidence on this source
necessarily avoids the removed q0 cofactors, whether or not q0 was exclusive. -/
theorem every_incidence_survives {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {n : ℕ} (opposite : ¬(P n ↔ P 1))
    (smaller : ∀ a, 0<a → a<n → (P a ↔ P 1))
    (r : RequestRay) (v : ℕ) (atSource : source r v=n) : ¬Removed r v := by
  intro cut
  obtain ⟨a,pos,lt,same⟩ := removed_descent inv cut
  rw [atSource] at lt same
  exact opposite (same.trans (smaller a pos lt))

#print axioms original_header
#print axioms literal_source_parent
#print axioms removed_descent
#print axioms exact_filter
#print axioms filtered_original
#print axioms every_incidence_survives

end CollatzConjecture.OneFamilySparseQ0TritContactsClient
