import Collatz.Community.Ledger.TriplingOneFamilySourceExcision

/-!
Ordinary labels strictly below a source may be used while proving its
descent.  This assumption can then be discharged: if two smaller points
have opposite labels, one of them has the same label as the source.

The interface below preserves the existing SourceStep and Smaller
definitions.  It does not assert that a raw table supplies SourceStep,
or that any particular collection of calls can be eliminated.
-/
namespace CollatzConjecture.TriplingOneFamilySourceContextElimination
open TriplingOneFamilySourceExcision

def LabelsBelow (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ x, 0 < x → x < n → (P x ↔ P 1)

/-- Context labels are dispensable when the output is ordinary descent. -/
theorem smaller_of_context {P : ℕ → Prop} {n : ℕ} (hn : 1 < n)
    (step : LabelsBelow P n → Smaller P n) : Smaller P n := by
  classical
  by_cases same : P n ↔ P 1
  · exact ⟨1, by decide, hn, same⟩
  by_cases labels : LabelsBelow P n
  · exact step labels
  · have witness : ∃ x, ∃ (_ : 0 < x) (_ : x < n), ¬(P x ↔ P 1) := by
      simpa only [LabelsBelow, not_forall, not_imp] using labels
    obtain ⟨x, pos, smaller, different⟩ := witness
    refine ⟨x, pos, smaller, ?_⟩
    tauto

/-- Source-context proofs produce the existing, context-free source API. -/
theorem sourceStep_of_context {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (step : ∀ n, 1 < n → LabelsBelow P n →
      (∀ c, useAt n c → Comparison P c) → Smaller P n) :
    SourceStep P useAt := by
  intro n hn gates
  exact smaller_of_context hn (fun labels => step n hn labels gates)

/-- Remove source-indexed calls whose comparisons follow from that same
source's ordinary labels.  The raw source certificate remains an input. -/
theorem sourceStep_erase {P : ℕ → Prop} {useAt erase : ℕ → ℕ → Prop}
    (step : SourceStep P useAt)
    (eliminate : ∀ n, 1 < n → LabelsBelow P n →
      ∀ c, useAt n c → erase n c → Comparison P c) :
    SourceStep P (fun n c => useAt n c ∧ ¬erase n c) := by
  classical
  apply sourceStep_of_context
  intro n hn labels gates
  apply step n hn
  intro c used
  by_cases erased : erase n c
  · exact eliminate n hn labels c used erased
  · exact gates c ⟨used, erased⟩

/-- Specialization for deletion guards that depend only on the parent. -/
theorem sourceStep_erase_parents {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    {erase : ℕ → Prop} (step : SourceStep P useAt)
    (eliminate : ∀ n, 1 < n → LabelsBelow P n →
      ∀ c, useAt n c → erase c → Comparison P c) :
    SourceStep P (fun n c => useAt n c ∧ ¬erase c) :=
  sourceStep_erase step eliminate

#print axioms smaller_of_context
#print axioms sourceStep_of_context
#print axioms sourceStep_erase
#print axioms sourceStep_erase_parents
end CollatzConjecture.TriplingOneFamilySourceContextElimination
