import Collatz.Community.Ledger.OneFamilySparseBinaryJacobi
import Collatz.Community.Ledger.OneFamilySparseExactIssuer

namespace CollatzConjecture.OneFamilySparseBinaryJacobiClient
open OneFamilySparseBinaryJacobi (Hits Row rows base period)
open TriplingOneFamilySparseRequests (source parent drops)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)

/-- This buyer independently passes the original finite guard in the physical
receipt. Here its two-anchor certificate is read at the literal buyer degree. -/
def exampleRow : Row := ⟨12375288,⟨7647,41472,3,24⟩,⟨4839,26244,2,30⟩⟩

theorem concrete_charge :
    ∃ w : Fin 8 → ℤ, HeightOneSparseJacobiOriginal.OnShell w (base exampleRow) ∧
      HeightOneSparseJacobiOriginal.Accepts 163593074851171210 (base exampleRow) period ∧
      exampleRow ∈ rows := by
  obtain ⟨w,charge⟩ := HeightOneSparseJacobiOriginal.lattice_charge (base exampleRow)
  refine ⟨w,charge,(OneFamilySparseBinaryJacobi.read_row _ _).mpr ⟨16928658,by decide +kernel⟩,?_⟩
  decide +kernel

theorem concrete_anchors {P : ℕ → Prop} (inv : ∀ b,P b ↔ P (shortcutStep b))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P 163593074851171210) :
    (P 163593074851171210 ↔ P 1) ∧ (P (9*163593074851171210-1) ↔ P 1) := by
  obtain ⟨_,_,seen,mem⟩ := concrete_charge
  exact OneFamilySparseBinaryJacobi.pay inv ⟨exampleRow,mem,seen⟩ below

/-- The least positive nonreacher's actual failing fourth-residual request
misses the 285 coefficient tests without assuming Below at that request. -/
theorem missing_has_unread_issuer {Z : ℕ} (missing : ∃ n, 0<n ∧ n≤Z ∧ ¬ReachesOne n) :
    ∃ m, 0 < m ∧ m≤Z ∧ ¬ReachesOne m ∧
      ∃ r ∈ paperRequests, ∃ t, source r t=m ∧ (∀ h,drops m h m=false) ∧
        let b := parent r t
        S b ∧ Residual4 b ∧ b<196609*m ∧ b≤196608*m+212362 ∧
          ¬(ReachesOne b ↔ ReachesOne (9*b-1)) ∧ ¬Hits b := by
  obtain ⟨m,pm,cap,missingM,prior,r,mem,t,src,live,_,sparse,residual,_,price,sharp,diff⟩ :=
    OneFamilySparseExactIssuer.request_from_missing_through missing
  exact ⟨m,pm,cap,missingM,r,mem,t,src,live,sparse,residual,price,sharp,diff,
    OneFamilySparseBinaryJacobi.missed_at_least_source
      OneFamilyChainEndToEnd.reachesOne_shortcut_invariant prior price diff⟩

#print axioms concrete_charge
#print axioms concrete_anchors
#print axioms missing_has_unread_issuer
end CollatzConjecture.OneFamilySparseBinaryJacobiClient
