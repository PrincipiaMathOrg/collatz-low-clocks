import Collatz.Community.Routes.ProperArcThreshold
import Collatz.Community.Ledger.ProperArcThreshold

namespace CollatzConjecture.ProperArcThresholdDischarge

/-- Exact discharge of the proper complementary-arc extraction target. -/
theorem exists_proper_arc_mismatch (w : List ℕ) (m : ℕ)
    (hmpos : 0 < m) (hd : 0 < cycleDenominator w)
    (hm : m ∣ cycleDenominatorNat w) (hnot : ¬ m ∣ wordNumerator w)
    (hlarge : m - Nat.gcd m (wordNumerator w) < w.length) :
    ∃ p u v : List ℕ, w = p ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ p)) := by
  exact CollatzConjecture.ProperArcThreshold.exists_proper_arc_mismatch
    w m hmpos hd hm hnot hlarge

#print axioms exists_proper_arc_mismatch

end CollatzConjecture.ProperArcThresholdDischarge
