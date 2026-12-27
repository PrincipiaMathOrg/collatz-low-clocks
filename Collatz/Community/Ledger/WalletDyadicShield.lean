import Collatz.Community.Ledger.WalletDyadicShieldLocations
import Collatz.Community.Ledger.Row314NeighbourSources
namespace CollatzConjecture.WalletDyadicShield
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NeighbourSources (axis Live)
def B (v : ℕ) :=909405970+1073741824*v
theorem shield_iff (v : ℕ) : Shield (B v) ↔ ∃ z,v=5484+6561*z ∧ Live z :=by
  constructor
  · intro sh
    have here : WalletDyadicShieldLocations.dyadic (B v) :=by unfold WalletDyadicShieldLocations.dyadic B;omega
    obtain ⟨z,hz,live⟩:=(Row314NeighbourSources.slice_iff (WalletDyadicShieldLocations.confined here sh)).mp sh
    exact ⟨z,by unfold B axis at hz;omega,live⟩
  · rintro ⟨z,rfl,live⟩
    rw [show B (5484+6561*z)=axis z by unfold B axis;ring]
    exact (Row314NeighbourSources.axis_iff z).mpr live
#print axioms shield_iff
end CollatzConjecture.WalletDyadicShield
