import Collatz.Community.Ledger.CollatzCompletionExponent
import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314CompletionExponentCriterion
open CoefficientForms (Hits hits_step)
open CollatzCompletionExponent (Model ones)
open Row314RayFirstFailureCriteria (Goals)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)

private theorem sameStep (n : ℕ) : CoefficientForms.shortcut n = shortcutStep n := by
  simp only [CoefficientForms.shortcut,shortcutStep,Nat.even_iff]

private theorem hits_iff (n : ℕ) : Hits n ↔ ReachesOne n := by
  constructor
  · intro h
    induction h with
    | one => exact (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩
    | @before n _ ih =>
      apply (reachesOne_shortcut_invariant n).mpr
      simpa only [sameStep] using ih
  · intro h
    obtain ⟨k,e⟩ := (reachesOne_iff_shortcut n).mp h
    have inv (x : ℕ) : Hits x ↔ Hits (shortcutStep x) := by
      simpa only [sameStep] using hits_step x
    apply (label_iterate inv k n).mpr
    rw [e]
    exact Hits.one

private theorem start (t : ℕ) : CollatzSequentialRay.ray29 t ≠ 1 := by
  unfold CollatzSequentialRay.ray29
  omega

theorem goals_iff_no_exponent :
    Goals ↔ ¬∃ E, Model CollatzSequentialRay.ray29 E := by
  rw [Row314RayFirstFailureCriteria.ray29,CollatzCompletionExponent.exists_iff _ start]
  constructor
  · rintro all ⟨i,bad⟩
    exact bad ((hits_iff _).mpr (all i))
  · intro none i
    apply (hits_iff _).mp
    exact Classical.byContradiction (fun bad => none ⟨i,bad⟩)

theorem first_nonreaching {E : ℕ} (model : Model CollatzSequentialRay.ray29 E) :
    (∀ i < ones E, ReachesOne (Row314Ray29Ordinary.ray29 i)) ∧
      ¬ ReachesOne (Row314Ray29Ordinary.ray29 (ones E)) := by
  obtain ⟨early,bad⟩ := CollatzCompletionExponent.first _ start model
  exact ⟨fun i hi => (hits_iff _).mp (early i hi),fun reaches => bad ((hits_iff _).mpr reaches)⟩

/-- Finite candidates, with one observed mismatching digit per candidate. -/
theorem by_finite_list (candidates : List ℕ)
    (exhaust : ∀ E, Model CollatzSequentialRay.ray29 E → E ∈ candidates)
    (discrepancy : ∀ E ∈ candidates, E.testBit 0 = true ∨ ∃ h,
      ¬(E.testBit (h+1) = true ↔ CollatzSequentialRay.event CollatzSequentialRay.ray29 h)) :
    Goals := by
  apply goals_iff_no_exponent.mpr
  rintro ⟨E,m⟩
  rcases discrepancy E (exhaust E m) with one | ⟨h,mismatch⟩
  · have zero := m.1
    rw [one] at zero
    contradiction
  · exact mismatch (m.2 h)

/-- This test has no bound on the positions of the occupied bits. -/
theorem by_bit_count (M : ℕ) (verified : ∀ i < M, ReachesOne (Row314Ray29Ordinary.ray29 i))
    (bound : ∀ E, Model CollatzSequentialRay.ray29 E → ones E < M) : Goals := by
  apply goals_iff_no_exponent.mpr
  rintro ⟨E,m⟩
  exact (first_nonreaching m).2 (verified _ (bound E m))

#print axioms goals_iff_no_exponent
#print axioms first_nonreaching
#print axioms by_finite_list
#print axioms by_bit_count
end CollatzConjecture.Row314CompletionExponentCriterion
