import Collatz.Community.Ledger.OneFamilySparseMaximumIssuersCatalogue
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice

namespace CollatzConjecture.OneFamilySparseMaximumFirstDrop
open Function OneFamilyChainEndToEnd TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilySparseMaximumIssuers
open private label from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

private theorem absent {B : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P B) (pos : 0<B) (dead : ¬ S B) : Q P B := by
  have off : sparse Nat.size paperRequests B=false := by
    change ¬ sparse Nat.size paperRequests B = true at dead
    cases value : sparse Nat.size paperRequests B with
    | false => rfl
    | true => exact False.elim (dead value)
  have wallet : rank Nat.size paperRequests 196609 B=9*196609*B := by simp [rank,off]
  have lo := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (by rw [wallet]; omega)
  have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0<9*B-1 by omega) (by rw [wallet]; omega)
  exact lo.trans hi.symm

private theorem iterate_pos (h n : ℕ) (hn : 0 < n) : 0 < shortcutStep^[h] n := by
  induction h generalizing n with
  | zero => exact hn
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    by_cases unit : n=1
    · subst n
      decide
    · unfold shortcutStep
      split <;> omega

/-- Any later ordinary descent pays the two actual ports, including beyond the owner's own horizon. -/
theorem original18717 (u h : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (22412235390346+21134460321792*u))
    (drop : shortcutStep^[h] (113994523+107495424*u) < (113994523+107495424*u)) : Q P (22412235390346+21134460321792*u) := by
  by_cases live : S (22412235390346+21134460321792*u)
  · apply (comparison18717 OneFamilySparseMaximumIssuersCatalogue.catalogue u inv below).mpr
    apply (label inv h _).trans
    apply OriginalSparseSourceWallet.label_of_sourceWallet inv live below (iterate_pos _ _ (by omega))
    apply OriginalSparseSharpSourcePrice.sourceWallet_of_affine_fee
    omega
  · exact absent inv below (by omega) live
#print axioms original18717

/-- Any later ordinary descent pays the two actual ports, including beyond the owner's own horizon. -/
theorem original18808 (u h : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*u))
    (drop : shortcutStep^[h] (1661904667+1289945088*u) < (1661904667+1289945088*u)) : Q P (326743752981898+253613523861504*u) := by
  by_cases live : S (326743752981898+253613523861504*u)
  · apply (comparison18808 OneFamilySparseMaximumIssuersCatalogue.catalogue u inv below).mpr
    apply (label inv h _).trans
    apply OriginalSparseSourceWallet.label_of_sourceWallet inv live below (iterate_pos _ _ (by omega))
    apply OriginalSparseSharpSourcePrice.sourceWallet_of_affine_fee
    omega
  · exact absent inv below (by omega) live
#print axioms original18808
end CollatzConjecture.OneFamilySparseMaximumFirstDrop
