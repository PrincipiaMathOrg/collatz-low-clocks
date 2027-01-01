import Collatz.Community.Ledger.TriplingJoint224225Six
import Collatz.Community.Ledger.TriplingGatesKernelBridge
import Collatz.Community.Ledger.TriplingGatesLiteralForest
import Collatz.Community.Ledger.TriplingJoint224225SixLiteralPack02
import Collatz.Community.Ledger.TriplingJoint224225SixLiteralPack03
import Collatz.Community.Ledger.TriplingJoint224225SixLiteralPack04
import Collatz.Community.Ledger.TriplingJoint224225SixLiteralPack05
import Collatz.Community.Ledger.TriplingJoint224225SixLiteralPack06
import Collatz.Community.Ledger.TriplingJoint224225SixLiteralPack07

namespace CollatzConjecture.TriplingJoint224225SixLiteralInterval
open TriplingGatesLiteralForest
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev marks : List Coord := TriplingJoint224225BankCodec.mask ++ [(576,460)]

theorem literal_mask : marks = TriplingJoint224225Six.marks := by decide +kernel

private def layout : Layout :=
  (.two .slot (.two (.two (.two .slot (.three .slot (.three (.two (.three (.two .slot .slot) (.three (.three (.three .slot .slot (.three .slot .slot .slot)) .slot .slot) .slot .slot) (.two (.two .slot (.two .slot .slot)) .slot)) .slot) (.two .slot (.two .slot .slot)) (.three .slot (.two .slot (.two .slot (.two (.three .slot .slot .slot) .slot))) .slot)) (.three (.two .slot (.two .slot (.three .slot (.two (.three (.three (.three .slot .slot (.three .slot .slot .slot)) .slot .slot) .slot .slot) .slot) .slot))) .slot .slot))) (.two (.three (.three (.two (.two .slot (.two .slot .slot)) .slot) .slot .slot) .slot .slot) (.three (.two (.three (.two .slot (.three .slot (.two (.two .slot (.two (.three .slot .slot .slot) .slot)) .slot) .slot)) .slot (.two .slot (.two (.two (.three (.three .slot (.three .slot .slot .slot) .slot) .slot .slot) .slot) .slot))) (.two (.three (.two .slot (.two (.two (.three .slot .slot .slot) .slot) .slot)) (.two (.two .slot (.three .slot .slot (.two .slot (.two (.three (.three (.two (.three .slot (.three .slot .slot .slot) .slot) .slot) .slot .slot) .slot .slot) .slot)))) (.three (.two .slot (.two .slot .slot)) .slot .slot)) .slot) (.two (.three (.three .slot .slot .slot) (.three .slot .slot (.three (.three .slot .slot .slot) .slot .slot)) (.two (.two (.two .slot (.three .slot (.three .slot .slot .slot) .slot)) .slot) .slot)) .slot))) (.three .slot (.two (.two .slot (.two (.three .slot .slot .slot) .slot)) (.two (.two .slot (.three (.three .slot .slot (.three .slot (.three (.two (.two .slot .slot) .slot) .slot (.three .slot .slot .slot)) .slot)) (.three .slot .slot .slot) .slot)) (.two (.two .slot (.two (.three (.three .slot (.two (.two (.two (.two .slot (.two .slot (.three .slot .slot (.three .slot .slot (.three (.three .slot (.three .slot .slot .slot) .slot) .slot .slot))))) .slot) .slot) .slot) .slot) (.three .slot .slot (.two .slot (.three (.two .slot (.three .slot .slot (.two (.three .slot .slot (.two (.three .slot .slot (.three .slot .slot .slot)) .slot)) .slot))) .slot .slot))) (.three .slot (.two .slot .slot) .slot)) .slot)) (.two .slot (.two (.three .slot .slot .slot) (.three .slot (.two (.three (.two (.two .slot (.three (.two (.two .slot (.two (.two .slot (.two .slot (.two .slot (.two (.two .slot (.two .slot (.three .slot .slot (.two .slot .slot)))) .slot)))) .slot)) .slot) .slot .slot)) .slot) .slot .slot) (.two .slot .slot)) (.three .slot .slot (.two (.two .slot (.three .slot (.three .slot (.three .slot (.three .slot .slot (.three .slot .slot (.three (.three .slot .slot .slot) .slot .slot))) .slot) .slot) .slot)) .slot)))))))) (.three (.two (.two (.two (.three .slot .slot (.two (.two .slot (.three (.three .slot .slot .slot) .slot .slot)) .slot)) (.two .slot (.two .slot (.three (.two (.three (.three .slot (.three .slot .slot (.three .slot .slot (.three (.three (.three .slot .slot .slot) .slot .slot) .slot .slot))) .slot) .slot (.three .slot (.two (.two .slot (.three (.three (.three .slot (.three .slot .slot .slot) .slot) (.three .slot .slot .slot) .slot) (.three .slot .slot (.three (.three .slot .slot .slot) .slot .slot)) .slot)) .slot) .slot)) .slot) .slot .slot)))) (.two .slot (.two (.three .slot (.two .slot (.three .slot (.three .slot .slot (.three .slot .slot .slot)) .slot)) .slot) .slot))) .slot) (.two .slot (.two .slot (.two (.two .slot (.three .slot .slot .slot)) .slot))) (.three .slot (.two .slot (.two .slot (.two .slot .slot))) .slot))) .slot))) .slot))

private def certificates : List (Cell marks 38 38) := TriplingJoint224225SixLiteralPack01.cells ++ TriplingJoint224225SixLiteralPack02.cells ++ TriplingJoint224225SixLiteralPack03.cells ++ TriplingJoint224225SixLiteralPack04.cells ++ TriplingJoint224225SixLiteralPack05.cells ++ TriplingJoint224225SixLiteralPack06.cells ++ TriplingJoint224225SixLiteralPack07.cells

theorem exact_origins : layout.origins 2 1 = certificates.map Cell.origin := by decide +kernel

private def numericCover : TriplingGatesKernel.NCover := layout.fill (fun c => lookup c certificates) 2 1

private theorem numeric_checked : TriplingGatesKernel.gSafe marks 38 38 numericCover 2 1 = true := by
  apply Layout.checked
  intro c hc
  exact lookup_safe certificates c (exact_origins ▸ hc)

def cover : TriplingLowClockTree.NCover := TriplingGatesKernelBridge.toCanonical numericCover

theorem checked : TriplingChargedClassRank.gSafe TriplingJoint224225Six.marks 38 38 cover 2 1 = true := by
  rw [← literal_mask]
  exact TriplingGatesKernelBridge.canonical_accepts numeric_checked

theorem certified : TriplingJoint224225Six.Certified := ⟨cover,checked⟩

theorem original_interval {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : Nat}
    (below : TriplingAgreementBelowWith TriplingJoint224225Six.rank P B)
    (pos : 0 < n) (wallet : 38*n < TriplingJoint224225Six.rank B) : P n ↔ P 1 :=
  TriplingChargedClassRank.interval_of checked hp
    (TriplingChargedClassRank.prices TriplingJoint224225Six.marks) below pos wallet

theorem collatz (remaining : TriplingJoint224225Six.Remaining ReachesOne) (n : Nat)
    (positive : 0 < n) : ReachesOne n :=
  TriplingJoint224225Six.reachesOne_of_certificate_and_six certified remaining n positive

#print axioms literal_mask
#print axioms exact_origins
#print axioms checked
#print axioms certified
#print axioms original_interval
#print axioms collatz
end CollatzConjecture.TriplingJoint224225SixLiteralInterval
