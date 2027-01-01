import Collatz.Community.Ledger.PureHybridBoundaryCRTLinearNow
import Collatz.Community.Ledger.PureOriginalNarrowSevenMeshNow

namespace CollatzConjecture.PureHybridBoundarySevenMeshNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open EvenCoverActualParent (W cost)
open PureHybridLowerTightBandNow (tightDepth)
open PureHybridBoundaryCRTLinearNow (cofinal_from_narrow)

/-- Combine the sharper checked actual narrow compiler with the generic
deterministic CRT integration; no new grade or parity certificate search. -/
theorem cofinal_seven_mesh (d m q N0 r : ℕ) (hd : 2≤d) (hN : 0<N0)
    (hc2 : Nat.Coprime N0 2) (hc3 : Nat.Coprime N0 3) :
    ∃ r' h H I D : ℕ, d+100≤D ∧ D≤d+102 ∧
      r≤r' ∧ r'≡r [MOD 3^q] ∧ r'% (2^m*N0)=r%(2^m*N0) ∧
      q≤h ∧ h≤3*q+2*D+488 ∧ I≤5*q+2*D+770 ∧
      2*H≤29*m+23*d+519 ∧ 2*(m+3+H)≤31*m+23*d+525 ∧
      r'<r+3^q*(d+84)+3^h*(2^m*N0*2^H+1) ∧
      ∀ v : ℕ,
        let t := r'+3^h*N0*2^(m+H)*v
        let e := a t-tightDepth d
        I<a t ∧ ∃ U j : ℕ,
          0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
          2^d*C e<B t ∧ B t<2^(d+3)*C e ∧
          0<U ∧ W U=81000*U ∧ B t<2^(D+1)*U ∧
          32*(2^D*U)<17*B t ∧ cost*U<W (C e) ∧
          W U<W (C e) ∧ W (C e)<W (B t) ∧ shortcutStep^[I] U=9*B t-1 ∧
          j+d≤a t+(m+3+H) ∧ shortcutStep^[j] (C e)=shortcutStep^[a t+(m+3+H)] (B t) ∧
          (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
            TriplingAgreementBelowWith W P (B t) → (P (B t)↔P (9*B t-1))) :=
  cofinal_from_narrow (fun q D => 3*q+2*D+488) (fun q D => 5*q+2*D+770)
    (fun D q r => PureOriginalNarrowSevenMeshNow.narrow_arm true true D q r) d m q N0 r hd hN hc2 hc3

#print axioms cofinal_seven_mesh
end CollatzConjecture.PureHybridBoundarySevenMeshNow
