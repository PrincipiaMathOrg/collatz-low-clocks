import Collatz.Community.Ledger.WalletSingleDonorRow
import Collatz.Community.Ledger.WalletCalledSister
import Collatz.Community.Ledger.OriginalRetainedFirstPrice
namespace CollatzConjecture.WalletRowOriginalPrice
open WalletWholeCalledExit (B O)
open Row314TwoFamilyIndependentPointed (fee)
open Row314FootRank (high)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open OriginalMarkedOwner (tariff)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
set_option maxRecDepth 20000

theorem rates (c : ℕ) : 21*c≤tariff c ∨ c%576=370 :=
  WalletSingleDonorRow.coefficient (s:=high) (L:=scale) (fee:=fee) (by decide +kernel)
    (by decide +kernel) (fun b row=>(show 21≤2^30 by decide).trans (OriginalRetainedFirstPrice.floor row)) c

theorem physical (c : ℕ) : c≤tariff c :=
  WalletUniversalStockFloor.physical (s:=high) (L:=scale) (fee:=fee) (by decide +kernel)
    (by decide +kernel) positive c

private theorem live_h1 (x : ℕ) (row : x%576=82) : Live x := by
  have eq : x=82+576*(x/576) := by omega
  refine ⟨Or.inr (Or.inr ⟨2*(x/576),by omega,?_⟩),Or.inr (by omega)⟩
  rintro (⟨a,ha⟩|⟨a,ha⟩|⟨g,w,ha,_⟩)
  · omega
  · omega
  · have dv : 64∣4^(g+11)*w := dvd_mul_of_dvd_left
        (show (4:ℕ)^3∣4^(g+11) from Nat.pow_dvd_pow 4 (by omega)) _
    omega

theorem expensive (v : ℕ) (unit : tariff (O v)=O v) :
    ∃ c,Live c ∧ c%288=82 ∧ c<O v ∧ tariff (O v)≤tariff c :=by
  let c:=O v-288
  have row : c%576=82 :=by dsimp [c,O];omega
  have up : 21*c≤tariff c :=(rates c).resolve_right (by omega)
  exact ⟨c,live_h1 c row,by omega,by dsimp [c,O];omega,by rw [unit];exact (show O v≤21*c by dsimp [c,O];omega).trans up⟩

#print axioms rates
#print axioms physical
#print axioms expensive
end CollatzConjecture.WalletRowOriginalPrice
