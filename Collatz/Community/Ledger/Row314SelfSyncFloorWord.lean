import Collatz.Community.Ledger.Row314FloorTowerTransfer
import Collatz.Community.Ledger.Row314AdjacentMerger
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314SelfSyncFloorWord

open Function
open Row314AdjacentMerger (Sync after)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private floor_ball_of_mods from Collatz.Community.Ledger.Row314FloorTowerTransfer

def resetInput (v : ℕ) : ℕ := 31113449556799153+2^58*v
def donorForm : Form := ⟨1624153789234,15045919506432⟩
def donor (v : ℕ) : ℕ := value donorForm v

/-- The 58-bit reset refines the existing 38-clock Floor word by
requiring its 48-bit cofactor to be 110 modulo 1024. -/
theorem reset (v : ℕ) : shortcutStep^[38] (resetInput v) = donor v := by
  have input : resetInput v = 19269807793+2^38*(550+1024*(110+1024*v)) := by
    change 31113449556799153+2^58*v = _
    ring
  rw [input,Row314FloorTowerTransfer.word_W0]
  change _ = 1624153789234+15045919506432*v
  ring

theorem donor_floor (v : ℕ) :
    0 < donor v ∧ donor v % 9 = 1 ∧ donor v % 2304 = 2098 ∧ donor v % 1024 = 818 ∧
    (∃ s : ℕ, donor v = 82+288*(127+288*s) ∧ s%3^11=95159) ∧
    ThreeRow224Price.Live (donor v) := by
  have bits : donor v % 1024 = 818 := by
    change (1624153789234+15045919506432*v)%1024=818
    omega
  have ternary : donor v % 14348907 = 1005904 := by
    change (1624153789234+15045919506432*v)%14348907=1005904
    omega
  obtain ⟨unit,comp,ball,live⟩ := floor_ball_of_mods (donor v) bits ternary
  refine ⟨?_,unit,comp,bits,ball,live⟩
  change 0 < 1624153789234+15045919506432*v
  omega

/-- Both donor arms have the same affine endpoint, at exactly 20 shortcut steps. -/
theorem donor_contact (v : ℕ) :
    shortcutStep^[20] (donor v) = shortcutStep^[20] (9*donor v-1) := by
  change shortcutStep^[20] (value donorForm v) = shortcutStep^[20] (9*value donorForm v-1)
  have eq : endpoint donorForm 20 = endpoint (upper donorForm) 20 := by decide +kernel
  rw [← upper_value donorForm v (by decide +kernel),
    endpoint_value donorForm 20 v (by decide +kernel),
    endpoint_value (upper donorForm) 20 v (by decide +kernel),eq]

/-- A synchronized caller and a lower contact to this donor give the
upper contact with the same clock gap, even for an input-dependent lower clock. -/
theorem upper_from_sync {B m v : ℕ} (sync : Sync B (9*B-1))
    (lower : shortcutStep^[m] B = donor v) :
    ∃ j : ℕ, shortcutStep^[j+m] (9*B-1) = shortcutStep^[j] (9*donor v-1) := by
  obtain ⟨j,eq⟩ := (after m B (9*B-1)).mp sync
  rw [lower] at eq
  refine ⟨20+j,?_⟩
  calc
    shortcutStep^[20+j+m] (9*B-1) = shortcutStep^[20] (shortcutStep^[j] (donor v)) := by
      rw [Nat.add_assoc,iterate_add_apply shortcutStep 20 (j+m),iterate_add_apply shortcutStep j m,←eq]
    _ = shortcutStep^[20+j] (donor v) := by rw [iterate_add_apply]
    _ = shortcutStep^[20+j] (9*donor v-1) := by
      rw [Nat.add_comm 20 j]
      simp only [iterate_add_apply,donor_contact]

#print axioms reset
#print axioms donor_floor
#print axioms donor_contact
#print axioms upper_from_sync

end CollatzConjecture.Row314SelfSyncFloorWord
