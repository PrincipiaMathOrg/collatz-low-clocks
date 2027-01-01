import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData058

namespace CollatzConjecture.Row314Common13EvenCompactPrice058

open Row314Common13EvenCompactWallet (block of_block routed wallet)
open Row314Common13EvenData (page058 facts058)
open Row314Common13TicketData (Entry)
open Row314Common13PricedTable (Wallet Contacts)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (issuer)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem block0 : block page058 0 32 = true := by decide +kernel
private theorem block1 : block page058 32 32 = true := by decide +kernel
private theorem block2 : block page058 64 32 = true := by decide +kernel
private theorem block3 : block page058 96 32 = true := by decide +kernel
private theorem block4 : block page058 128 32 = true := by decide +kernel
private theorem block5 : block page058 160 32 = true := by decide +kernel
private theorem block6 : block page058 192 32 = true := by decide +kernel
private theorem block7 : block page058 224 32 = true := by decide +kernel

theorem all_prices : page058.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts058.1 ▸ hi
  by_cases h0 : i < 32
  · exact of_block block0 hi (by omega) (by omega)
  by_cases h1 : i < 64
  · exact of_block block1 hi (by omega) (by omega)
  by_cases h2 : i < 96
  · exact of_block block2 hi (by omega) (by omega)
  by_cases h3 : i < 128
  · exact of_block block3 hi (by omega) (by omega)
  by_cases h4 : i < 160
  · exact of_block block4 hi (by omega) (by omega)
  by_cases h5 : i < 192
  · exact of_block block5 hi (by omega) (by omega)
  by_cases h6 : i < 224
  · exact of_block block6 hi (by omega) (by omega)
  exact of_block block7 hi (by omega) (by omega)

abbrev A : ℕ := 39920627478251314
abbrev B : ℕ := 129850124217090048

theorem wallet058 (i : ℕ) (hi : i < page058.size) : Wallet A B (page058[i]'hi).toTicket :=
  wallet _ (Array.all_eq_true.mp facts058.2 i hi) (Array.all_eq_true.mp all_prices i hi)

theorem original_of_contacts (i : ℕ) (hi : i < page058.size) (k : ℕ)
    (physical : Contacts (page058[i]'hi).crossed
       (A+B*((page058[i]'hi).first+(page058[i]'hi).stride*k))
       ((page058[i]'hi).donorBase+(page058[i]'hi).donorStep*k)) :
    Witness (issuer (2*((page058[i]'hi).first+(page058[i]'hi).stride*k))) := by
  let e := page058[i]'hi
  have funded := Row314Common13PricedTable.funded (wallet058 i hi) k physical
  have address : issuer (2*(e.first+e.stride*k)) = A+B*(e.first+e.stride*k) := by
    unfold issuer A B
    ring
  rw [address]
  exact funded

#print axioms wallet058
#print axioms original_of_contacts
end CollatzConjecture.Row314Common13EvenCompactPrice058
