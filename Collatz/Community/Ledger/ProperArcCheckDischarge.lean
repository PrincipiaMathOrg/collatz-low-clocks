import Collatz.Community.Routes.ProperArcCheck
import Collatz.Community.Ledger.ProperArcCheck

namespace CollatzConjecture.ProperArcCheckDischarge

/-- Exhaustive forward-pair search is equivalent to an actual proper split witness. -/
theorem proper_arc_check_spec (w : List ℕ) (m : ℕ) :
    ((List.range w.length).any fun i =>
      (List.range w.length).any fun j =>
        decide (i < j ∧
          ¬ (m ∣ wordNumerator ((w.drop i).take (j - i)) ↔
            m ∣ wordNumerator (w.drop j ++ w.take i)))) = true ↔
      ∃ a u v : List ℕ, w = a ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
        ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ a)) := by
  exact CollatzConjecture.ProperArcCheck.arcCheck_spec w m

#print axioms proper_arc_check_spec

end CollatzConjecture.ProperArcCheckDischarge
