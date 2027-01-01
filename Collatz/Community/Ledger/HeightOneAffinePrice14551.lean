import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.HeightOneAffinePrice14551

open Function

abbrev buyer (j : ℕ) := 943689610 + 4947802324992*j
abbrev lower (j : ℕ) := 2737 + 14348907*j
abbrev upperSender (j : ℕ) := 913 + 4782969*j

theorem paths (j : ℕ) :
    shortcutStep^[39] (buyer j) = lower j ∧
      shortcutStep^[39] (9*buyer j-1) = upperSender j := by
  constructor
  · exact Row314AffineWordReplay.sound 39 943689610 4947802324992 2737 14348907 (by decide +kernel) j
  · have eq : 9*buyer j-1 = 8493206489 + 44530220924928*j := by unfold buyer; omega
    rw [eq]
    exact Row314AffineWordReplay.sound 39 8493206489 44530220924928 913 4782969 (by decide +kernel) j

theorem cost (j : ℕ) : 196609*lower j ≤ buyer j ∧ 196609*upperSender j ≤ buyer j := by
  unfold buyer lower upperSender
  omega

theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (buyer j)) :
    TriplingOneFamilySparseRequests.Q P (buyer j) := by
  have floor : buyer j ≤ OneFamilyChainEndToEnd.V (buyer j) := by
    unfold OneFamilyChainEndToEnd.V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have buy (y : ℕ) (pos : 0 < y) (paid : 196609*y ≤ buyer j) : P y ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (paid.trans floor)
  obtain ⟨lo,hi⟩ := paths j
  have left := OneFamilyComponentMinimum.label_iterate inv 39 (buyer j)
  have right := OneFamilyComponentMinimum.label_iterate inv 39 (9*buyer j-1)
  rw [lo] at left
  rw [hi] at right
  exact (left.trans (buy _ (by unfold lower; omega) (cost j).1)).trans
    (right.trans (buy _ (by unfold upperSender; omega) (cost j).2)).symm

#print axioms paths
#print axioms cost
#print axioms original

end CollatzConjecture.HeightOneAffinePrice14551
