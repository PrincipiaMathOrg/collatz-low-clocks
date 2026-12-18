import Collatz.Community.Ledger.TriplingEightCommonNumericGI
import Collatz.Community.Ledger.TriplingEightCommonKernelDataJ
import Collatz.Community.Ledger.TriplingEightCommonKernelDataK
import Collatz.Community.Ledger.TriplingEightCommonRawDataA
import Collatz.Community.Ledger.TriplingEightCommonRawDataB
import Collatz.Community.Ledger.TriplingEightCommonRawDataC
import Collatz.Community.Ledger.TriplingEightCommonRawDataD
import Collatz.Community.Ledger.TriplingEightCommonPackedCover
import Collatz.Community.Ledger.TriplingGatesKernelBridge
import Collatz.Community.Ledger.TriplingDyadic6847Receiver
import Collatz.Community.Ledger.TriplingClockThreeTwoFiveFrontierCloseP1
import Collatz.Community.Ledger.TriplingClockThreeTwoFiveFrontierCloseP2
import Collatz.Community.Ledger.TriplingClockThreeTwoFiveFrontierCloseP3
import Collatz.Community.Ledger.TriplingClockThreeTwoFiveFrontierCloseP4
import Collatz.Community.Ledger.TriplingClockThreeTwoFiveFrontierCloseP5
namespace CollatzConjecture.TriplingEightCommonIntervalData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
def inject : TriplingLowClockTree.NCover → TriplingGatesKernel.NCover
 | .word w => .word w
 | .fork p l r => .fork p l r
 | .two l r => .two (inject l) (inject r)
 | .three l m r => .three (inject l) (inject m) (inject r)
private theorem roundtrip (t : TriplingLowClockTree.NCover) :
    TriplingGatesKernelBridge.toCanonical (inject t)=t := by
  induction t with
  | word w => rfl
  | fork p l r => rfl
  | two l r hl hr =>
      change TriplingLowClockTree.NCover.two
        (TriplingGatesKernelBridge.toCanonical (inject l))
        (TriplingGatesKernelBridge.toCanonical (inject r)) = .two l r
      rw [hl,hr]
  | three l m r hl hm hr =>
      change TriplingLowClockTree.NCover.three
        (TriplingGatesKernelBridge.toCanonical (inject l))
        (TriplingGatesKernelBridge.toCanonical (inject m))
        (TriplingGatesKernelBridge.toCanonical (inject r)) = .three l m r
      rw [hl,hm,hr]
private theorem injection_accepts {t : TriplingLowClockTree.NCover} {a s : Nat}
    (h : TriplingChargedClassRank.gSafe TriplingDyadic6847Receiver.marks 38 38 t a s=true) :
    TriplingGatesKernel.gSafe mask 38 38 (inject t) a s=true := by
  have eq := TriplingGatesKernelBridge.canonical_eq mask 38 38 (inject t) a s
  rw [roundtrip] at eq
  exact eq.symm.trans h
noncomputable def cell0 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP1.patches.get ⟨0,by decide +kernel⟩).2.2
theorem cell0_checked : TriplingGatesKernel.gSafe mask 38 38 cell0 27775 41472=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP1.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP1.patches.get ⟨0,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP1.patches ⟨0,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell1 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP1.patches.get ⟨1,by decide +kernel⟩).2.2
theorem cell1_checked : TriplingGatesKernel.gSafe mask 38 38 cell1 30367 41472=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP1.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP1.patches.get ⟨1,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP1.patches ⟨1,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell2 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP1.patches.get ⟨2,by decide +kernel⟩).2.2
theorem cell2_checked : TriplingGatesKernel.gSafe mask 38 38 cell2 32383 41472=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP1.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP1.patches.get ⟨2,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP1.patches ⟨2,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell3 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨0,by decide +kernel⟩).2.2
theorem cell3_checked : TriplingGatesKernel.gSafe mask 38 38 cell3 32671 62208=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨0,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨0,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell4 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨1,by decide +kernel⟩).2.2
theorem cell4_checked : TriplingGatesKernel.gSafe mask 38 38 cell4 19707 124416=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨1,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨1,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell5 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨2,by decide +kernel⟩).2.2
theorem cell5_checked : TriplingGatesKernel.gSafe mask 38 38 cell5 7327 186624=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨2,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨2,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell6 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨3,by decide +kernel⟩).2.2
theorem cell6_checked : TriplingGatesKernel.gSafe mask 38 38 cell6 178111 248832=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨3,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨3,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell7 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨4,by decide +kernel⟩).2.2
theorem cell7_checked : TriplingGatesKernel.gSafe mask 38 38 cell7 170623 373248=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨4,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨4,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell8 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨5,by decide +kernel⟩).2.2
theorem cell8_checked : TriplingGatesKernel.gSafe mask 38 38 cell8 225439 497664=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨5,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨5,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell9 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨6,by decide +kernel⟩).2.2
theorem cell9_checked : TriplingGatesKernel.gSafe mask 38 38 cell9 411759 497664=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨6,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨6,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell10 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨7,by decide +kernel⟩).2.2
theorem cell10_checked : TriplingGatesKernel.gSafe mask 38 38 cell10 495039 497664=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨7,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨7,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell11 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨8,by decide +kernel⟩).2.2
theorem cell11_checked : TriplingGatesKernel.gSafe mask 38 38 cell11 79387 559872=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨8,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨8,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell12 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨9,by decide +kernel⟩).2.2
theorem cell12_checked : TriplingGatesKernel.gSafe mask 38 38 cell12 509599 559872=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨9,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨9,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell13 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨10,by decide +kernel⟩).2.2
theorem cell13_checked : TriplingGatesKernel.gSafe mask 38 38 cell13 615103 663552=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨10,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨10,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell14 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨11,by decide +kernel⟩).2.2
theorem cell14_checked : TriplingGatesKernel.gSafe mask 38 38 cell14 105243 995328=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨11,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨11,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell15 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨12,by decide +kernel⟩).2.2
theorem cell15_checked : TriplingGatesKernel.gSafe mask 38 38 cell15 501183 995328=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP2.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP2.patches.get ⟨12,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP2.patches ⟨12,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell16 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨0,by decide +kernel⟩).2.2
theorem cell16_checked : TriplingGatesKernel.gSafe mask 38 38 cell16 291867 1492992=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP3.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨0,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP3.patches ⟨0,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell17 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨1,by decide +kernel⟩).2.2
theorem cell17_checked : TriplingGatesKernel.gSafe mask 38 38 cell17 478491 1492992=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP3.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨1,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP3.patches ⟨1,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell18 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨2,by decide +kernel⟩).2.2
theorem cell18_checked : TriplingGatesKernel.gSafe mask 38 38 cell18 1754047 2239488=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP3.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨2,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP3.patches ⟨2,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell19 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨3,by decide +kernel⟩).2.2
theorem cell19_checked : TriplingGatesKernel.gSafe mask 38 38 cell19 2039839 2519424=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP3.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨3,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP3.patches ⟨3,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell20 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨4,by decide +kernel⟩).2.2
theorem cell20_checked : TriplingGatesKernel.gSafe mask 38 38 cell20 2630815 2985984=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP3.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨4,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP3.patches ⟨4,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell21 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨5,by decide +kernel⟩).2.2
theorem cell21_checked : TriplingGatesKernel.gSafe mask 38 38 cell21 1721023 4478976=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP3.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨5,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP3.patches ⟨5,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell22 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨6,by decide +kernel⟩).2.2
theorem cell22_checked : TriplingGatesKernel.gSafe mask 38 38 cell22 1884319 4478976=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP3.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP3.patches.get ⟨6,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP3.patches ⟨6,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell23 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨0,by decide +kernel⟩).2.2
theorem cell23_checked : TriplingGatesKernel.gSafe mask 38 38 cell23 2280895 4478976=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP4.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨0,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP4.patches ⟨0,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell24 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨1,by decide +kernel⟩).2.2
theorem cell24_checked : TriplingGatesKernel.gSafe mask 38 38 cell24 3659167 5308416=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP4.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨1,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP4.patches ⟨1,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell25 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨2,by decide +kernel⟩).2.2
theorem cell25_checked : TriplingGatesKernel.gSafe mask 38 38 cell25 1791007 6718464=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP4.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨2,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP4.patches ⟨2,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell26 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨3,by decide +kernel⟩).2.2
theorem cell26_checked : TriplingGatesKernel.gSafe mask 38 38 cell26 4310431 6718464=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP4.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨3,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP4.patches ⟨3,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell27 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨4,by decide +kernel⟩).2.2
theorem cell27_checked : TriplingGatesKernel.gSafe mask 38 38 cell27 5832127 8957952=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP4.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨4,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP4.patches ⟨4,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell28 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨5,by decide +kernel⟩).2.2
theorem cell28_checked : TriplingGatesKernel.gSafe mask 38 38 cell28 6313375 10616832=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP4.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP4.patches.get ⟨5,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP4.patches ⟨5,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell29 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨0,by decide +kernel⟩).2.2
theorem cell29_checked : TriplingGatesKernel.gSafe mask 38 38 cell29 6946495 11943936=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨0,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨0,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell30 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨1,by decide +kernel⟩).2.2
theorem cell30_checked : TriplingGatesKernel.gSafe mask 38 38 cell30 9349279 13436928=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨1,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨1,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell31 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨2,by decide +kernel⟩).2.2
theorem cell31_checked : TriplingGatesKernel.gSafe mask 38 38 cell31 6269983 20155392=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨2,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨2,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell32 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨3,by decide +kernel⟩).2.2
theorem cell32_checked : TriplingGatesKernel.gSafe mask 38 38 cell32 19699135 47775744=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨3,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨3,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell33 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨4,by decide +kernel⟩).2.2
theorem cell33_checked : TriplingGatesKernel.gSafe mask 38 38 cell33 22905471 71663616=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨4,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨4,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell34 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨5,by decide +kernel⟩).2.2
theorem cell34_checked : TriplingGatesKernel.gSafe mask 38 38 cell34 46793343 71663616=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨5,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨5,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell35 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨6,by decide +kernel⟩).2.2
theorem cell35_checked : TriplingGatesKernel.gSafe mask 38 38 cell35 7755199 95551488=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨6,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨6,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell36 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨7,by decide +kernel⟩).2.2
theorem cell36_checked : TriplingGatesKernel.gSafe mask 38 38 cell36 59053471 107495424=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨7,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨7,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell37 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨8,by decide +kernel⟩).2.2
theorem cell37_checked : TriplingGatesKernel.gSafe mask 38 38 cell37 70681215 214990848=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨8,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨8,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell38 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨9,by decide +kernel⟩).2.2
theorem cell38_checked : TriplingGatesKernel.gSafe mask 38 38 cell38 37019071 322486272=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨9,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨9,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell39 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨10,by decide +kernel⟩).2.2
theorem cell39_checked : TriplingGatesKernel.gSafe mask 38 38 cell39 144514495 322486272=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨10,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨10,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell40 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨11,by decide +kernel⟩).2.2
theorem cell40_checked : TriplingGatesKernel.gSafe mask 38 38 cell40 280972735 429981696=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨11,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨11,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell41 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨12,by decide +kernel⟩).2.2
theorem cell41_checked : TriplingGatesKernel.gSafe mask 38 38 cell41 638197183 967458816=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨12,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨12,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell42 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨13,by decide +kernel⟩).2.2
theorem cell42_checked : TriplingGatesKernel.gSafe mask 38 38 cell42 915494335 1528823808=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨13,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨13,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell43 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨14,by decide +kernel⟩).2.2
theorem cell43_checked : TriplingGatesKernel.gSafe mask 38 38 cell43 1050262975 2176782336=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨14,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨14,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def cell44 : TriplingGatesKernel.NCover := inject (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨15,by decide +kernel⟩).2.2
theorem cell44_checked : TriplingGatesKernel.gSafe mask 38 38 cell44 6371286463 8707129344=true := by
  have h := List.all_eq_true.mp TriplingClockThreeTwoFiveFrontierCloseP5.patches_checked (TriplingClockThreeTwoFiveFrontierCloseP5.patches.get ⟨15,by decide +kernel⟩)
    (List.get_mem TriplingClockThreeTwoFiveFrontierCloseP5.patches ⟨15,by decide +kernel⟩)
  exact injection_accepts h
noncomputable def tn4 : NCover := .three tn5 tn6 tn7
theorem cn4 : gSafe mask 38 38 tn4 4287 13824=true := triple cn5 cn6 cn7
noncomputable def tn11 : NCover := .three tn12 tn13 tn14
theorem cn11 : gSafe mask 38 38 tn11 25023 82944=true := triple cn12 cn13 cn14
noncomputable def tn10 : NCover := .two tn11 tn15
theorem cn10 : gSafe mask 38 38 tn10 25023 41472=true := pair cn11 cn15
noncomputable def tn23 : NCover := cell10
theorem cn23 : gSafe mask 38 38 tn23 495039 497664=true := cell10_checked
noncomputable def tn20 : NCover := .three tn21 tn22 tn23
theorem cn20 : gSafe mask 38 38 tn20 163263 165888=true := triple cn21 cn22 cn23
noncomputable def tn18 : NCover := .two tn19 tn20
theorem cn18 : gSafe mask 38 38 tn18 80319 82944=true := pair cn19 cn20
noncomputable def tn16 : NCover := .two tn17 tn18
theorem cn16 : gSafe mask 38 38 tn16 38847 41472=true := pair cn17 cn18
noncomputable def tn8 : NCover := .three tn9 tn10 tn16
theorem cn8 : gSafe mask 38 38 tn8 11199 13824=true := triple cn9 cn10 cn16
noncomputable def tn3 : NCover := .two tn4 tn8
theorem cn3 : gSafe mask 38 38 tn3 4287 6912=true := pair cn4 cn8
noncomputable def tn1 : NCover := .two tn2 tn3
theorem cn1 : gSafe mask 38 38 tn1 831 3456=true := pair cn2 cn3
noncomputable def tn32 : NCover := .three tn33 tn34 tn35
theorem cn32 : gSafe mask 38 38 tn32 78591 82944=true := triple cn33 cn34 cn35
noncomputable def tn30 : NCover := .two tn31 tn32
theorem cn30 : gSafe mask 38 38 tn30 37119 41472=true := pair cn31 cn32
noncomputable def tn27 : NCover := .three tn28 tn29 tn30
theorem cn27 : gSafe mask 38 38 tn27 9471 13824=true := triple cn28 cn29 cn30
noncomputable def tn25 : NCover := .two tn26 tn27
theorem cn25 : gSafe mask 38 38 tn25 2559 6912=true := pair cn26 cn27
noncomputable def tn50 : NCover := .two tn51 tn52
theorem cn50 : gSafe mask 38 38 tn50 54258303 80621568=true := pair cn51 cn52
noncomputable def tn47 : NCover := .three tn48 tn49 tn50
theorem cn47 : gSafe mask 38 38 tn47 510591 26873856=true := triple cn48 cn49 cn50
noncomputable def tn46 : NCover := .three tn47 tn53 tn54
theorem cn46 : gSafe mask 38 38 tn46 510591 8957952=true := triple cn47 cn53 cn54
noncomputable def tn62 : NCover := .two tn63 tn64
theorem cn62 : gSafe mask 38 38 tn62 219980415 286654464=true := pair cn63 cn64
noncomputable def tn60 : NCover := .two tn61 tn62
theorem cn60 : gSafe mask 38 38 tn60 76653183 143327232=true := pair cn61 cn62
noncomputable def tn58 : NCover := .two tn59 tn60
theorem cn58 : gSafe mask 38 38 tn58 4989567 71663616=true := pair cn59 cn60
noncomputable def tn57 : NCover := .two tn58 tn65
theorem cn57 : gSafe mask 38 38 tn57 4989567 35831808=true := pair cn58 cn65
noncomputable def tn67 : NCover := cell33
theorem cn67 : gSafe mask 38 38 tn67 22905471 71663616=true := cell33_checked
noncomputable def tn66 : NCover := .two tn67 tn68
theorem cn66 : gSafe mask 38 38 tn66 22905471 35831808=true := pair cn67 cn68
noncomputable def tn56 : NCover := .two tn57 tn66
theorem cn56 : gSafe mask 38 38 tn56 4989567 17915904=true := pair cn57 cn66
noncomputable def tn55 : NCover := .two tn56 tn69
theorem cn55 : gSafe mask 38 38 tn55 4989567 8957952=true := pair cn56 cn69
noncomputable def tn45 : NCover := .two tn46 tn55
theorem cn45 : gSafe mask 38 38 tn45 510591 4478976=true := pair cn46 cn55
noncomputable def tn76 : NCover := cell34
theorem cn76 : gSafe mask 38 38 tn76 46793343 71663616=true := cell34_checked
noncomputable def tn74 : NCover := .two tn75 tn76
theorem cn74 : gSafe mask 38 38 tn74 10961535 35831808=true := pair cn75 cn76
noncomputable def tn80 : NCover := .two tn81 tn82
theorem cn80 : gSafe mask 38 38 tn80 28877439 286654464=true := pair cn81 cn82
noncomputable def tn79 : NCover := .two tn80 tn83
theorem cn79 : gSafe mask 38 38 tn79 28877439 143327232=true := pair cn80 cn83
noncomputable def tn78 : NCover := .two tn79 tn84
theorem cn78 : gSafe mask 38 38 tn78 28877439 71663616=true := pair cn79 cn84
noncomputable def tn77 : NCover := .two tn78 tn85
theorem cn77 : gSafe mask 38 38 tn77 28877439 35831808=true := pair cn78 cn85
noncomputable def tn73 : NCover := .two tn74 tn77
theorem cn73 : gSafe mask 38 38 tn73 10961535 17915904=true := pair cn74 cn77
noncomputable def tn71 : NCover := .two tn72 tn73
theorem cn71 : gSafe mask 38 38 tn71 2003583 8957952=true := pair cn72 cn73
noncomputable def tn70 : NCover := .two tn71 tn86
theorem cn70 : gSafe mask 38 38 tn70 2003583 4478976=true := pair cn71 cn86
noncomputable def tn96 : NCover := .three tn97 tn98 tn99
theorem cn96 : gSafe mask 38 38 tn96 997829247 1451188224=true := triple cn97 cn98 cn99
noncomputable def tn94 : NCover := .two tn95 tn96
theorem cn94 : gSafe mask 38 38 tn94 272235135 725594112=true := pair cn95 cn96
noncomputable def tn92 : NCover := .three tn93 tn94 tn100
theorem cn92 : gSafe mask 38 38 tn92 30370431 241864704=true := triple cn93 cn94 cn100
noncomputable def tn91 : NCover := .three tn92 tn101 tn102
theorem cn91 : gSafe mask 38 38 tn91 30370431 80621568=true := triple cn92 cn101 cn102
noncomputable def tn89 : NCover := .three tn90 tn91 tn103
theorem cn89 : gSafe mask 38 38 tn89 3496575 26873856=true := triple cn90 cn91 cn103
noncomputable def tn110 : NCover := .two tn111 tn112
theorem cn110 : gSafe mask 38 38 tn110 124428927 859963392=true := pair cn111 cn112
noncomputable def tn109 : NCover := .two tn110 tn113
theorem cn109 : gSafe mask 38 38 tn109 124428927 429981696=true := pair cn110 cn113
noncomputable def tn108 : NCover := .two tn109 tn114
theorem cn108 : gSafe mask 38 38 tn108 124428927 214990848=true := pair cn109 cn114
noncomputable def tn106 : NCover := .two tn107 tn108
theorem cn106 : gSafe mask 38 38 tn106 16933503 107495424=true := pair cn107 cn108
noncomputable def tn116 : NCover := cell37
theorem cn116 : gSafe mask 38 38 tn116 70681215 214990848=true := cell37_checked
noncomputable def tn115 : NCover := .two tn116 tn117
theorem cn115 : gSafe mask 38 38 tn115 70681215 107495424=true := pair cn116 cn117
noncomputable def tn105 : NCover := .two tn106 tn115
theorem cn105 : gSafe mask 38 38 tn105 16933503 53747712=true := pair cn106 cn115
noncomputable def tn104 : NCover := .two tn105 tn118
theorem cn104 : gSafe mask 38 38 tn104 16933503 26873856=true := pair cn105 cn118
noncomputable def tn88 : NCover := .two tn89 tn104
theorem cn88 : gSafe mask 38 38 tn88 3496575 13436928=true := pair cn89 cn104
noncomputable def tn87 : NCover := .three tn88 tn119 tn120
theorem cn87 : gSafe mask 38 38 tn87 3496575 4478976=true := triple cn88 cn119 cn120
noncomputable def tn44 : NCover := .three tn45 tn70 tn87
theorem cn44 : gSafe mask 38 38 tn44 510591 1492992=true := triple cn45 cn70 cn87
noncomputable def tn42 : NCover := .three tn43 tn44 tn121
theorem cn42 : gSafe mask 38 38 tn42 12927 497664=true := triple cn43 cn44 cn121
noncomputable def tn142 : NCover := .three tn143 tn144 tn145
theorem cn142 : gSafe mask 38 38 tn142 7709574783 11609505792=true := triple cn143 cn144 cn145
noncomputable def tn140 : NCover := .two tn141 tn142
theorem cn140 : gSafe mask 38 38 tn140 1904821887 5804752896=true := pair cn141 cn142
noncomputable def tn139 : NCover := .two tn140 tn146
theorem cn139 : gSafe mask 38 38 tn139 1904821887 2902376448=true := pair cn140 cn146
noncomputable def tn137 : NCover := .two tn138 tn139
theorem cn137 : gSafe mask 38 38 tn137 453633663 1451188224=true := pair cn138 cn139
noncomputable def tn136 : NCover := .two tn137 tn147
theorem cn136 : gSafe mask 38 38 tn136 453633663 725594112=true := pair cn137 cn147
noncomputable def tn134 : NCover := .two tn135 tn136
theorem cn134 : gSafe mask 38 38 tn134 90836607 362797056=true := pair cn135 cn136
noncomputable def tn133 : NCover := .three tn134 tn148 tn149
theorem cn133 : gSafe mask 38 38 tn133 90836607 120932352=true := triple cn134 cn148 cn149
noncomputable def tn130 : NCover := .three tn131 tn132 tn133
theorem cn130 : gSafe mask 38 38 tn130 10215039 40310784=true := triple cn131 cn132 cn133
noncomputable def tn129 : NCover := .three tn130 tn150 tn151
theorem cn129 : gSafe mask 38 38 tn129 10215039 13436928=true := triple cn130 cn150 cn151
noncomputable def tn126 : NCover := .three tn127 tn128 tn129
theorem cn126 : gSafe mask 38 38 tn126 1257087 4478976=true := triple cn127 cn128 cn129
noncomputable def tn172 : NCover := .three tn173 tn174 tn175
theorem cn172 : gSafe mask 38 38 tn172 14828160639 34828517376=true := triple cn173 cn174 cn175
noncomputable def tn170 : NCover := .three tn171 tn172 tn176
theorem cn170 : gSafe mask 38 38 tn170 3218654847 11609505792=true := triple cn171 cn172 cn176
noncomputable def tn169 : NCover := .three tn170 tn177 tn178
theorem cn169 : gSafe mask 38 38 tn169 3218654847 3869835264=true := triple cn170 cn177 cn178
noncomputable def tn166 : NCover := .three tn167 tn168 tn169
theorem cn166 : gSafe mask 38 38 tn166 638764671 1289945088=true := triple cn167 cn168 cn169
noncomputable def tn165 : NCover := .two tn166 tn179
theorem cn165 : gSafe mask 38 38 tn165 638764671 644972544=true := pair cn166 cn179
noncomputable def tn163 : NCover := .two tn164 tn165
theorem cn163 : gSafe mask 38 38 tn163 316278399 322486272=true := pair cn164 cn165
noncomputable def tn161 : NCover := .two tn162 tn163
theorem cn161 : gSafe mask 38 38 tn161 155035263 161243136=true := pair cn162 cn163
noncomputable def tn159 : NCover := .two tn160 tn161
theorem cn159 : gSafe mask 38 38 tn159 74413695 80621568=true := pair cn160 cn161
noncomputable def tn157 : NCover := .two tn158 tn159
theorem cn157 : gSafe mask 38 38 tn157 34102911 40310784=true := pair cn158 cn159
noncomputable def tn154 : NCover := .three tn155 tn156 tn157
theorem cn154 : gSafe mask 38 38 tn154 7229055 13436928=true := triple cn155 cn156 cn157
noncomputable def tn152 : NCover := .three tn153 tn154 tn180
theorem cn152 : gSafe mask 38 38 tn152 2750079 4478976=true := triple cn153 cn154 cn180
noncomputable def tn195 : NCover := .three tn196 tn197 tn198
theorem cn195 : gSafe mask 38 38 tn195 3457533567 3869835264=true := triple cn196 cn197 cn198
noncomputable def tn193 : NCover := .two tn194 tn195
theorem cn193 : gSafe mask 38 38 tn193 1522615935 1934917632=true := pair cn194 cn195
noncomputable def tn191 : NCover := .two tn192 tn193
theorem cn191 : gSafe mask 38 38 tn191 555157119 967458816=true := pair cn192 cn193
noncomputable def tn189 : NCover := .two tn190 tn191
theorem cn189 : gSafe mask 38 38 tn189 71427711 483729408=true := pair cn190 cn191
noncomputable def tn188 : NCover := .two tn189 tn199
theorem cn188 : gSafe mask 38 38 tn188 71427711 241864704=true := pair cn189 cn199
noncomputable def tn187 : NCover := .two tn188 tn200
theorem cn187 : gSafe mask 38 38 tn187 71427711 120932352=true := pair cn188 cn200
noncomputable def tn185 : NCover := .three tn186 tn187 tn201
theorem cn185 : gSafe mask 38 38 tn185 31116927 40310784=true := triple cn186 cn187 cn201
noncomputable def tn182 : NCover := .three tn183 tn184 tn185
theorem cn182 : gSafe mask 38 38 tn182 4243071 13436928=true := triple cn183 cn184 cn185
noncomputable def tn181 : NCover := .three tn182 tn202 tn203
theorem cn181 : gSafe mask 38 38 tn181 4243071 4478976=true := triple cn182 cn202 cn203
noncomputable def tn125 : NCover := .three tn126 tn152 tn181
theorem cn125 : gSafe mask 38 38 tn125 1257087 1492992=true := triple cn126 cn152 cn181
noncomputable def tn122 : NCover := .three tn123 tn124 tn125
theorem cn122 : gSafe mask 38 38 tn122 261759 497664=true := triple cn123 cn124 cn125
noncomputable def tn41 : NCover := .two tn42 tn122
theorem cn41 : gSafe mask 38 38 tn41 12927 248832=true := pair cn42 cn122
noncomputable def tn206 : NCover := .three tn207 tn208 tn209
theorem cn206 : gSafe mask 38 38 tn206 178815 746496=true := triple cn207 cn208 cn209
noncomputable def tn211 : NCover := .two tn212 tn213
theorem cn211 : gSafe mask 38 38 tn211 676479 746496=true := pair cn212 cn213
noncomputable def tn205 : NCover := .three tn206 tn210 tn211
theorem cn205 : gSafe mask 38 38 tn205 178815 248832=true := triple cn206 cn210 cn211
noncomputable def tn40 : NCover := .three tn41 tn204 tn205
theorem cn40 : gSafe mask 38 38 tn40 12927 82944=true := triple cn41 cn204 cn205
noncomputable def tn215 : NCover := .two tn216 tn217
theorem cn215 : gSafe mask 38 38 tn215 40575 165888=true := pair cn216 cn217
noncomputable def tn220 : NCover := .two tn221 tn222
theorem cn220 : gSafe mask 38 38 tn220 289407 331776=true := pair cn221 cn222
noncomputable def tn218 : NCover := .two tn219 tn220
theorem cn218 : gSafe mask 38 38 tn218 123519 165888=true := pair cn219 cn220
noncomputable def tn214 : NCover := .two tn215 tn218
theorem cn214 : gSafe mask 38 38 tn214 40575 82944=true := pair cn215 cn218
noncomputable def tn224 : NCover := .two tn225 tn226
theorem cn224 : gSafe mask 38 38 tn224 68223 165888=true := pair cn225 cn226
noncomputable def tn223 : NCover := .two tn224 tn227
theorem cn223 : gSafe mask 38 38 tn223 68223 82944=true := pair cn224 cn227
noncomputable def tn39 : NCover := .three tn40 tn214 tn223
theorem cn39 : gSafe mask 38 38 tn39 12927 27648=true := triple cn40 cn214 cn223
noncomputable def tn38 : NCover := .two tn39 tn228
theorem cn38 : gSafe mask 38 38 tn38 12927 13824=true := pair cn39 cn228
noncomputable def tn36 : NCover := .two tn37 tn38
theorem cn36 : gSafe mask 38 38 tn36 6015 6912=true := pair cn37 cn38
noncomputable def tn24 : NCover := .two tn25 tn36
theorem cn24 : gSafe mask 38 38 tn24 2559 3456=true := pair cn25 cn36
noncomputable def tn0 : NCover := .two tn1 tn24
theorem cn0 : gSafe mask 38 38 tn0 831 1728=true := pair cn1 cn24
noncomputable def tn236 : NCover := .two tn237 tn238
theorem cn236 : gSafe mask 38 38 tn236 63903 82944=true := pair cn237 cn238
noncomputable def tn234 : NCover := .two tn235 tn236
theorem cn234 : gSafe mask 38 38 tn234 22431 41472=true := pair cn235 cn236
noncomputable def tn232 : NCover := .two tn233 tn234
theorem cn232 : gSafe mask 38 38 tn232 1695 20736=true := pair cn233 cn234
noncomputable def tn243 : NCover := .two tn244 tn245
theorem cn243 : gSafe mask 38 38 tn243 36255 82944=true := pair cn244 cn245
noncomputable def tn242 : NCover := .two tn243 tn246
theorem cn242 : gSafe mask 38 38 tn242 36255 41472=true := pair cn243 cn246
noncomputable def tn240 : NCover := .two tn241 tn242
theorem cn240 : gSafe mask 38 38 tn240 15519 20736=true := pair cn241 cn242
noncomputable def tn231 : NCover := .three tn232 tn239 tn240
theorem cn231 : gSafe mask 38 38 tn231 1695 6912=true := triple cn232 cn239 cn240
noncomputable def tn256 : NCover := .two tn257 tn258
theorem cn256 : gSafe mask 38 38 tn256 779295 1327104=true := pair cn257 cn258
noncomputable def tn254 : NCover := .two tn255 tn256
theorem cn254 : gSafe mask 38 38 tn254 115743 663552=true := pair cn255 cn256
noncomputable def tn253 : NCover := .three tn254 tn259 tn260
theorem cn253 : gSafe mask 38 38 tn253 115743 221184=true := triple cn254 cn259 cn260
noncomputable def tn251 : NCover := .two tn252 tn253
theorem cn251 : gSafe mask 38 38 tn251 5151 110592=true := pair cn252 cn253
noncomputable def tn250 : NCover := .two tn251 tn261
theorem cn250 : gSafe mask 38 38 tn250 5151 55296=true := pair cn251 cn261
noncomputable def tn249 : NCover := .two tn250 tn262
theorem cn249 : gSafe mask 38 38 tn249 5151 27648=true := pair cn250 cn262
noncomputable def tn248 : NCover := .two tn249 tn263
theorem cn248 : gSafe mask 38 38 tn248 5151 13824=true := pair cn249 cn263
noncomputable def tn247 : NCover := .two tn248 tn264
theorem cn247 : gSafe mask 38 38 tn247 5151 6912=true := pair cn248 cn264
noncomputable def tn230 : NCover := .two tn231 tn247
theorem cn230 : gSafe mask 38 38 tn230 1695 3456=true := pair cn231 cn247
noncomputable def tn229 : NCover := .two tn230 tn265
theorem cn229 : gSafe mask 38 38 tn229 1695 1728=true := pair cn230 cn265
noncomputable def t95 : NCover := .two tn0 tn229
theorem c95 : gSafe mask 38 38 t95 831 864=true := pair cn0 cn229
noncomputable def tn284 : NCover := .three tn285 tn286 tn287
theorem cn284 : gSafe mask 38 38 tn284 24925599 107495424=true := triple cn285 cn286 cn287
noncomputable def tn283 : NCover := .three tn284 tn288 tn289
theorem cn283 : gSafe mask 38 38 tn283 24925599 35831808=true := triple cn284 cn288 cn289
noncomputable def tn280 : NCover := .three tn281 tn282 tn283
theorem cn280 : gSafe mask 38 38 tn280 1037727 11943936=true := triple cn281 cn282 cn283
noncomputable def tn279 : NCover := .two tn280 tn290
theorem cn279 : gSafe mask 38 38 tn279 1037727 5971968=true := pair cn280 cn290
noncomputable def tn293 : NCover := .three tn294 tn295 tn296
theorem cn293 : gSafe mask 38 38 tn293 9000351 11943936=true := triple cn294 cn295 cn296
noncomputable def tn291 : NCover := .two tn292 tn293
theorem cn291 : gSafe mask 38 38 tn291 3028383 5971968=true := pair cn292 cn293
noncomputable def tn309 : NCover := .three tn310 tn311 tn312
theorem cn309 : gSafe mask 38 38 tn309 853038495 1934917632=true := triple cn310 cn311 cn312
noncomputable def tn307 : NCover := .three tn308 tn309 tn313
theorem cn307 : gSafe mask 38 38 tn307 208065951 644972544=true := triple cn308 cn309 cn313
noncomputable def tn315 : NCover := .three tn316 tn317 tn318
theorem cn315 : gSafe mask 38 38 tn315 638047647 644972544=true := triple cn316 cn317 cn318
noncomputable def tn306 : NCover := .three tn307 tn314 tn315
theorem cn306 : gSafe mask 38 38 tn306 208065951 214990848=true := triple cn307 cn314 cn315
noncomputable def tn304 : NCover := .two tn305 tn306
theorem cn304 : gSafe mask 38 38 tn304 100570527 107495424=true := pair cn305 cn306
noncomputable def tn302 : NCover := .two tn303 tn304
theorem cn302 : gSafe mask 38 38 tn302 46822815 53747712=true := pair cn303 cn304
noncomputable def tn299 : NCover := .three tn300 tn301 tn302
theorem cn299 : gSafe mask 38 38 tn299 10991007 17915904=true := triple cn300 cn301 cn302
noncomputable def tn297 : NCover := .three tn298 tn299 tn319
theorem cn297 : gSafe mask 38 38 tn297 5019039 5971968=true := triple cn298 cn299 cn319
noncomputable def tn278 : NCover := .three tn279 tn291 tn297
theorem cn278 : gSafe mask 38 38 tn278 1037727 1990656=true := triple cn279 cn291 cn297
noncomputable def tn320 : NCover := .three tn321 tn322 tn323
theorem cn320 : gSafe mask 38 38 tn320 1701279 1990656=true := triple cn321 cn322 cn323
noncomputable def tn276 : NCover := .three tn277 tn278 tn320
theorem cn276 : gSafe mask 38 38 tn276 374175 663552=true := triple cn277 cn278 cn320
noncomputable def tn274 : NCover := .two tn275 tn276
theorem cn274 : gSafe mask 38 38 tn274 42399 331776=true := pair cn275 cn276
noncomputable def tn324 : NCover := .three tn325 tn326 tn327
theorem cn324 : gSafe mask 38 38 tn324 208287 331776=true := triple cn325 cn326 cn327
noncomputable def tn273 : NCover := .two tn274 tn324
theorem cn273 : gSafe mask 38 38 tn273 42399 165888=true := pair cn274 cn324
noncomputable def tn331 : NCover := .three tn332 tn333 tn334
theorem cn331 : gSafe mask 38 38 tn331 291231 663552=true := triple cn332 cn333 cn334
noncomputable def tn330 : NCover := .two tn331 tn335
theorem cn330 : gSafe mask 38 38 tn330 291231 331776=true := pair cn331 cn335
noncomputable def tn328 : NCover := .two tn329 tn330
theorem cn328 : gSafe mask 38 38 tn328 125343 165888=true := pair cn329 cn330
noncomputable def tn272 : NCover := .two tn273 tn328
theorem cn272 : gSafe mask 38 38 tn272 42399 82944=true := pair cn273 cn328
noncomputable def tn270 : NCover := .two tn271 tn272
theorem cn270 : gSafe mask 38 38 tn270 927 41472=true := pair cn271 cn272
noncomputable def tn269 : NCover := .two tn270 tn336
theorem cn269 : gSafe mask 38 38 tn269 927 20736=true := pair cn270 cn336
noncomputable def tn341 : NCover := .three tn342 tn343 tn344
theorem cn341 : gSafe mask 38 38 tn341 11295 497664=true := triple cn342 cn343 cn344
noncomputable def tn347 : NCover := .three tn348 tn349 tn350
theorem cn347 : gSafe mask 38 38 tn347 674847 1492992=true := triple cn348 cn349 cn350
noncomputable def tn345 : NCover := .three tn346 tn347 tn351
theorem cn345 : gSafe mask 38 38 tn345 177183 497664=true := triple cn346 cn347 cn351
noncomputable def tn340 : NCover := .three tn341 tn345 tn352
theorem cn340 : gSafe mask 38 38 tn340 11295 165888=true := triple cn341 cn345 cn352
noncomputable def tn339 : NCover := .two tn340 tn353
theorem cn339 : gSafe mask 38 38 tn339 11295 82944=true := pair cn340 cn353
noncomputable def tn338 : NCover := .two tn339 tn354
theorem cn338 : gSafe mask 38 38 tn338 11295 41472=true := pair cn339 cn354
noncomputable def tn337 : NCover := .two tn338 tn355
theorem cn337 : gSafe mask 38 38 tn337 11295 20736=true := pair cn338 cn355
noncomputable def tn268 : NCover := .two tn269 tn337
theorem cn268 : gSafe mask 38 38 tn268 927 10368=true := pair cn269 cn337
noncomputable def tn267 : NCover := .two tn268 tn356
theorem cn267 : gSafe mask 38 38 tn267 927 5184=true := pair cn268 cn356
noncomputable def tn365 : NCover := cell15
theorem cn365 : gSafe mask 38 38 tn365 501183 995328=true := cell15_checked
noncomputable def tn363 : NCover := .two tn364 tn365
theorem cn363 : gSafe mask 38 38 tn363 3519 497664=true := pair cn364 cn365
noncomputable def tn362 : NCover := .two tn363 tn366
theorem cn362 : gSafe mask 38 38 tn362 3519 248832=true := pair cn363 cn366
noncomputable def tn361 : NCover := .three tn362 tn367 tn368
theorem cn361 : gSafe mask 38 38 tn361 3519 82944=true := triple cn362 cn367 cn368
noncomputable def tn360 : NCover := .two tn361 tn369
theorem cn360 : gSafe mask 38 38 tn360 3519 41472=true := pair cn361 cn369
noncomputable def tn359 : NCover := .two tn360 tn370
theorem cn359 : gSafe mask 38 38 tn359 3519 20736=true := pair cn360 cn370
noncomputable def tn358 : NCover := .two tn359 tn371
theorem cn358 : gSafe mask 38 38 tn358 3519 10368=true := pair cn359 cn371
noncomputable def tn377 : NCover := .three tn378 tn379 tn380
theorem cn377 : gSafe mask 38 38 tn377 29439 248832=true := triple cn378 cn379 cn380
noncomputable def tn376 : NCover := .two tn377 tn381
theorem cn376 : gSafe mask 38 38 tn376 29439 124416=true := pair cn377 cn381
noncomputable def tn375 : NCover := .two tn376 tn382
theorem cn375 : gSafe mask 38 38 tn375 29439 62208=true := pair cn376 cn382
noncomputable def tn384 : NCover := .three tn385 tn386 tn387
theorem cn384 : gSafe mask 38 38 tn384 50175 186624=true := triple cn385 cn386 cn387
noncomputable def tn393 : NCover := .three tn394 tn395 tn396
theorem cn393 : gSafe mask 38 38 tn393 361215 1492992=true := triple cn394 cn395 cn396
noncomputable def tn392 : NCover := .two tn393 tn397
theorem cn392 : gSafe mask 38 38 tn392 361215 746496=true := pair cn393 cn397
noncomputable def tn391 : NCover := .two tn392 tn398
theorem cn391 : gSafe mask 38 38 tn391 361215 373248=true := pair cn392 cn398
noncomputable def tn389 : NCover := .two tn390 tn391
theorem cn389 : gSafe mask 38 38 tn389 174591 186624=true := pair cn390 cn391
noncomputable def tn383 : NCover := .three tn384 tn388 tn389
theorem cn383 : gSafe mask 38 38 tn383 50175 62208=true := triple cn384 cn388 cn389
noncomputable def tn373 : NCover := .three tn374 tn375 tn383
theorem cn373 : gSafe mask 38 38 tn373 8703 20736=true := triple cn374 cn375 cn383
noncomputable def tn415 : NCover := .two tn416 tn417
theorem cn415 : gSafe mask 38 38 tn415 50449023 362797056=true := pair cn416 cn417
noncomputable def tn418 : NCover := .two tn419 tn420
theorem cn418 : gSafe mask 38 38 tn418 171381375 362797056=true := pair cn419 cn420
noncomputable def tn414 : NCover := .three tn415 tn418 tn421
theorem cn414 : gSafe mask 38 38 tn414 50449023 120932352=true := triple cn415 cn418 cn421
noncomputable def tn424 : NCover := .two tn425 tn426
theorem cn424 : gSafe mask 38 38 tn424 90759807 1088391168=true := pair cn425 cn426
noncomputable def tn423 : NCover := .three tn424 tn427 tn428
theorem cn423 : gSafe mask 38 38 tn423 90759807 362797056=true := triple cn424 cn427 cn428
noncomputable def tn430 : NCover := .two tn431 tn432
theorem cn430 : gSafe mask 38 38 tn430 332624511 362797056=true := pair cn431 cn432
noncomputable def tn422 : NCover := .three tn423 tn429 tn430
theorem cn422 : gSafe mask 38 38 tn422 90759807 120932352=true := triple cn423 cn429 cn430
noncomputable def tn412 : NCover := .three tn413 tn414 tn422
theorem cn412 : gSafe mask 38 38 tn412 10138239 40310784=true := triple cn413 cn414 cn422
noncomputable def tn411 : NCover := .three tn412 tn433 tn434
theorem cn411 : gSafe mask 38 38 tn411 10138239 13436928=true := triple cn412 cn433 cn434
noncomputable def tn408 : NCover := .three tn409 tn410 tn411
theorem cn408 : gSafe mask 38 38 tn408 1180287 4478976=true := triple cn409 cn410 cn411
noncomputable def tn407 : NCover := .three tn408 tn435 tn436
theorem cn407 : gSafe mask 38 38 tn407 1180287 1492992=true := triple cn408 cn435 cn436
noncomputable def tn404 : NCover := .three tn405 tn406 tn407
theorem cn404 : gSafe mask 38 38 tn404 184959 497664=true := triple cn405 cn406 cn407
noncomputable def tn402 : NCover := .three tn403 tn404 tn437
theorem cn402 : gSafe mask 38 38 tn402 19071 165888=true := triple cn403 cn404 cn437
noncomputable def tn438 : NCover := .two tn439 tn440
theorem cn438 : gSafe mask 38 38 tn438 102015 165888=true := pair cn439 cn440
noncomputable def tn401 : NCover := .two tn402 tn438
theorem cn401 : gSafe mask 38 38 tn401 19071 82944=true := pair cn402 cn438
noncomputable def tn442 : NCover := .three tn443 tn444 tn445
theorem cn442 : gSafe mask 38 38 tn442 60543 248832=true := triple cn443 cn444 cn445
noncomputable def tn441 : NCover := .three tn442 tn446 tn447
theorem cn441 : gSafe mask 38 38 tn441 60543 82944=true := triple cn442 cn446 cn447
noncomputable def tn400 : NCover := .two tn401 tn441
theorem cn400 : gSafe mask 38 38 tn400 19071 41472=true := pair cn401 cn441
noncomputable def tn399 : NCover := .two tn400 tn448
theorem cn399 : gSafe mask 38 38 tn399 19071 20736=true := pair cn400 cn448
noncomputable def tn372 : NCover := .two tn373 tn399
theorem cn372 : gSafe mask 38 38 tn372 8703 10368=true := pair cn373 cn399
noncomputable def tn357 : NCover := .two tn358 tn372
theorem cn357 : gSafe mask 38 38 tn357 3519 5184=true := pair cn358 cn372
noncomputable def tn266 : NCover := .two tn267 tn357
theorem cn266 : gSafe mask 38 38 tn266 927 2592=true := pair cn267 cn357
noncomputable def tn455 : NCover := .three tn456 tn457 tn458
theorem cn455 : gSafe mask 38 38 tn455 7407 186624=true := triple cn456 cn457 cn458
noncomputable def tn454 : NCover := .three tn455 tn459 tn460
theorem cn454 : gSafe mask 38 38 tn454 7407 62208=true := triple cn455 cn459 cn460
noncomputable def tn453 : NCover := .three tn454 tn461 tn462
theorem cn453 : gSafe mask 38 38 tn453 7407 20736=true := triple cn454 cn461 cn462
noncomputable def tn471 : NCover := cell9
theorem cn471 : gSafe mask 38 38 tn471 411759 497664=true := cell9_checked
noncomputable def tn468 : NCover := .three tn469 tn470 tn471
theorem cn468 : gSafe mask 38 38 tn468 79983 165888=true := triple cn469 cn470 cn471
noncomputable def tn467 : NCover := .two tn468 tn472
theorem cn467 : gSafe mask 38 38 tn467 79983 82944=true := pair cn468 cn472
noncomputable def tn465 : NCover := .two tn466 tn467
theorem cn465 : gSafe mask 38 38 tn465 38511 41472=true := pair cn466 cn467
noncomputable def tn463 : NCover := .two tn464 tn465
theorem cn463 : gSafe mask 38 38 tn463 17775 20736=true := pair cn464 cn465
noncomputable def tn452 : NCover := .two tn453 tn463
theorem cn452 : gSafe mask 38 38 tn452 7407 10368=true := pair cn453 cn463
noncomputable def tn450 : NCover := .two tn451 tn452
theorem cn450 : gSafe mask 38 38 tn450 2223 5184=true := pair cn451 cn452
noncomputable def tn449 : NCover := .two tn450 tn473
theorem cn449 : gSafe mask 38 38 tn449 2223 2592=true := pair cn450 cn473
noncomputable def t76 : NCover := .two tn266 tn449
theorem c76 : gSafe mask 38 38 t76 927 1296=true := pair cn266 cn449
noncomputable def tn479 : NCover := .two tn480 tn481
theorem cn479 : gSafe mask 38 38 tn479 70299 93312=true := pair cn480 cn481
noncomputable def tn477 : NCover := .two tn478 tn479
theorem cn477 : gSafe mask 38 38 tn477 23643 46656=true := pair cn478 cn479
noncomputable def tn475 : NCover := .two tn476 tn477
theorem cn475 : gSafe mask 38 38 tn475 315 23328=true := pair cn476 cn477
noncomputable def tn485 : NCover := .three tn486 tn487 tn488
theorem cn485 : gSafe mask 38 38 tn485 78075 209952=true := triple cn486 cn487 cn488
noncomputable def tn483 : NCover := .three tn484 tn485 tn489
theorem cn483 : gSafe mask 38 38 tn483 8091 69984=true := triple cn484 cn485 cn489
noncomputable def tn491 : NCover := .three tn492 tn493 tn494
theorem cn491 : gSafe mask 38 38 tn491 54747 69984=true := triple cn492 cn493 cn494
noncomputable def tn482 : NCover := .three tn483 tn490 tn491
theorem cn482 : gSafe mask 38 38 tn482 8091 23328=true := triple cn483 cn490 cn491
noncomputable def tn498 : NCover := .three tn499 tn500 tn501
theorem cn498 : gSafe mask 38 38 tn498 15867 629856=true := triple cn499 cn500 cn501
noncomputable def tn497 : NCover := .three tn498 tn502 tn503
theorem cn497 : gSafe mask 38 38 tn497 15867 209952=true := triple cn498 cn502 cn503
noncomputable def tn506 : NCover := .two tn507 tn508
theorem cn506 : gSafe mask 38 38 tn506 85851 1889568=true := pair cn507 cn508
noncomputable def tn510 : NCover := .two tn511 tn512
theorem cn510 : gSafe mask 38 38 tn510 715707 5668704=true := pair cn511 cn512
noncomputable def tn513 : NCover := .two tn514 tn515
theorem cn513 : gSafe mask 38 38 tn513 2605275 5668704=true := pair cn514 cn515
noncomputable def tn516 : NCover := .two tn517 tn518
theorem cn516 : gSafe mask 38 38 tn516 4494843 5668704=true := pair cn517 cn518
noncomputable def tn509 : NCover := .three tn510 tn513 tn516
theorem cn509 : gSafe mask 38 38 tn509 715707 1889568=true := triple cn510 cn513 cn516
noncomputable def tn519 : NCover := .two tn520 tn521
theorem cn519 : gSafe mask 38 38 tn519 1345563 1889568=true := pair cn520 cn521
noncomputable def tn505 : NCover := .three tn506 tn509 tn519
theorem cn505 : gSafe mask 38 38 tn505 85851 629856=true := triple cn506 cn509 cn519
noncomputable def tn522 : NCover := .two tn523 tn524
theorem cn522 : gSafe mask 38 38 tn522 295803 629856=true := pair cn523 cn524
noncomputable def tn525 : NCover := .two tn526 tn527
theorem cn525 : gSafe mask 38 38 tn525 505755 629856=true := pair cn526 cn527
noncomputable def tn504 : NCover := .three tn505 tn522 tn525
theorem cn504 : gSafe mask 38 38 tn504 85851 209952=true := triple cn505 cn522 cn525
noncomputable def tn528 : NCover := .two tn529 tn530
theorem cn528 : gSafe mask 38 38 tn528 155835 209952=true := pair cn529 cn530
noncomputable def tn496 : NCover := .three tn497 tn504 tn528
theorem cn496 : gSafe mask 38 38 tn496 15867 69984=true := triple cn497 cn504 cn528
noncomputable def tn532 : NCover := .two tn533 tn534
theorem cn532 : gSafe mask 38 38 tn532 39195 209952=true := pair cn533 cn534
noncomputable def tn531 : NCover := .three tn532 tn535 tn536
theorem cn531 : gSafe mask 38 38 tn531 39195 69984=true := triple cn532 cn535 cn536
noncomputable def tn495 : NCover := .three tn496 tn531 tn537
theorem cn495 : gSafe mask 38 38 tn495 15867 23328=true := triple cn496 cn531 cn537
noncomputable def tn474 : NCover := .three tn475 tn482 tn495
theorem cn474 : gSafe mask 38 38 tn474 315 7776=true := triple cn475 cn482 cn495
noncomputable def tn538 : NCover := .three tn539 tn540 tn541
theorem cn538 : gSafe mask 38 38 tn538 2907 7776=true := triple cn539 cn540 cn541
noncomputable def t14 : NCover := .three tn474 tn538 tn542
theorem c14 : gSafe mask 38 38 t14 315 2592=true := triple cn474 cn538 cn542
noncomputable def tn552 : NCover := cell5
theorem cn552 : gSafe mask 38 38 tn552 7327 186624=true := cell5_checked
noncomputable def tn554 : NCover := .three tn555 tn556 tn557
theorem cn554 : gSafe mask 38 38 tn554 131743 186624=true := triple cn555 cn556 cn557
noncomputable def tn551 : NCover := .three tn552 tn553 tn554
theorem cn551 : gSafe mask 38 38 tn551 7327 62208=true := triple cn552 cn553 cn554
noncomputable def tn550 : NCover := .three tn551 tn558 tn559
theorem cn550 : gSafe mask 38 38 tn550 7327 20736=true := triple cn551 cn558 cn559
noncomputable def tn549 : NCover := .two tn550 tn560
theorem cn549 : gSafe mask 38 38 tn549 7327 10368=true := pair cn550 cn560
noncomputable def tn547 : NCover := .two tn548 tn549
theorem cn547 : gSafe mask 38 38 tn547 2143 5184=true := pair cn548 cn549
noncomputable def tn568 : NCover := cell7
theorem cn568 : gSafe mask 38 38 tn568 170623 373248=true := cell7_checked
noncomputable def tn566 : NCover := .three tn567 tn568 tn569
theorem cn566 : gSafe mask 38 38 tn566 46207 124416=true := triple cn567 cn568 cn569
noncomputable def tn564 : NCover := .three tn565 tn566 tn570
theorem cn564 : gSafe mask 38 38 tn564 4735 41472=true := triple cn565 cn566 cn570
noncomputable def tn563 : NCover := .two tn564 tn571
theorem cn563 : gSafe mask 38 38 tn563 4735 20736=true := pair cn564 cn571
noncomputable def tn575 : NCover := .three tn576 tn577 tn578
theorem cn575 : gSafe mask 38 38 tn575 35839 82944=true := triple cn576 cn577 cn578
noncomputable def tn574 : NCover := .two tn575 tn579
theorem cn574 : gSafe mask 38 38 tn574 35839 41472=true := pair cn575 cn579
noncomputable def tn572 : NCover := .two tn573 tn574
theorem cn572 : gSafe mask 38 38 tn572 15103 20736=true := pair cn573 cn574
noncomputable def tn562 : NCover := .two tn563 tn572
theorem cn562 : gSafe mask 38 38 tn562 4735 10368=true := pair cn563 cn572
noncomputable def tn593 : NCover := .three tn594 tn595 tn596
theorem cn593 : gSafe mask 38 38 tn593 3099583 5308416=true := triple cn594 cn595 cn596
noncomputable def tn591 : NCover := .two tn592 tn593
theorem cn591 : gSafe mask 38 38 tn591 445375 2654208=true := pair cn592 cn593
noncomputable def tn597 : NCover := .two tn598 tn599
theorem cn597 : gSafe mask 38 38 tn597 1772479 2654208=true := pair cn598 cn599
noncomputable def tn590 : NCover := .two tn591 tn597
theorem cn590 : gSafe mask 38 38 tn590 445375 1327104=true := pair cn591 cn597
noncomputable def tn589 : NCover := .two tn590 tn600
theorem cn589 : gSafe mask 38 38 tn589 445375 663552=true := pair cn590 cn600
noncomputable def tn587 : NCover := .two tn588 tn589
theorem cn587 : gSafe mask 38 38 tn587 113599 331776=true := pair cn588 cn589
noncomputable def tn586 : NCover := .two tn587 tn601
theorem cn586 : gSafe mask 38 38 tn586 113599 165888=true := pair cn587 cn601
noncomputable def tn584 : NCover := .two tn585 tn586
theorem cn584 : gSafe mask 38 38 tn584 30655 82944=true := pair cn585 cn586
noncomputable def tn607 : NCover := .two tn608 tn609
theorem cn607 : gSafe mask 38 38 tn607 320959 663552=true := pair cn608 cn609
noncomputable def tn614 : NCover := .two tn615 tn616
theorem cn614 : gSafe mask 38 38 tn614 1979839 7962624=true := pair cn615 cn616
noncomputable def tn613 : NCover := .three tn614 tn617 tn618
theorem cn613 : gSafe mask 38 38 tn613 1979839 2654208=true := triple cn614 cn617 cn618
noncomputable def tn611 : NCover := .two tn612 tn613
theorem cn611 : gSafe mask 38 38 tn611 652735 1327104=true := pair cn612 cn613
noncomputable def tn619 : NCover := .two tn620 tn621
theorem cn619 : gSafe mask 38 38 tn619 1316287 1327104=true := pair cn620 cn621
noncomputable def tn610 : NCover := .two tn611 tn619
theorem cn610 : gSafe mask 38 38 tn610 652735 663552=true := pair cn611 cn619
noncomputable def tn606 : NCover := .two tn607 tn610
theorem cn606 : gSafe mask 38 38 tn606 320959 331776=true := pair cn607 cn610
noncomputable def tn604 : NCover := .two tn605 tn606
theorem cn604 : gSafe mask 38 38 tn604 155071 165888=true := pair cn605 cn606
noncomputable def tn602 : NCover := .two tn603 tn604
theorem cn602 : gSafe mask 38 38 tn602 72127 82944=true := pair cn603 cn604
noncomputable def tn583 : NCover := .two tn584 tn602
theorem cn583 : gSafe mask 38 38 tn583 30655 41472=true := pair cn584 cn602
noncomputable def tn581 : NCover := .two tn582 tn583
theorem cn581 : gSafe mask 38 38 tn581 9919 20736=true := pair cn582 cn583
noncomputable def tn580 : NCover := .two tn581 tn622
theorem cn580 : gSafe mask 38 38 tn580 9919 10368=true := pair cn581 cn622
noncomputable def tn561 : NCover := .two tn562 tn580
theorem cn561 : gSafe mask 38 38 tn561 4735 5184=true := pair cn562 cn580
noncomputable def tn546 : NCover := .two tn547 tn561
theorem cn546 : gSafe mask 38 38 tn546 2143 2592=true := pair cn547 cn561
noncomputable def tn544 : NCover := .two tn545 tn546
theorem cn544 : gSafe mask 38 38 tn544 847 1296=true := pair cn545 cn546
noncomputable def tn631 : NCover := .three tn632 tn633 tn634
theorem cn631 : gSafe mask 38 38 tn631 63487 82944=true := triple cn632 cn633 cn634
noncomputable def tn629 : NCover := .two tn630 tn631
theorem cn629 : gSafe mask 38 38 tn629 22015 41472=true := pair cn630 cn631
noncomputable def tn627 : NCover := .two tn628 tn629
theorem cn627 : gSafe mask 38 38 tn627 1279 20736=true := pair cn628 cn629
noncomputable def tn637 : NCover := cell2
theorem cn637 : gSafe mask 38 38 tn637 32383 41472=true := cell2_checked
noncomputable def tn635 : NCover := .two tn636 tn637
theorem cn635 : gSafe mask 38 38 tn635 11647 20736=true := pair cn636 cn637
noncomputable def tn626 : NCover := .two tn627 tn635
theorem cn626 : gSafe mask 38 38 tn626 1279 10368=true := pair cn627 cn635
noncomputable def tn657 : NCover := .two tn658 tn659
theorem cn657 : gSafe mask 38 38 tn657 30084031 35831808=true := pair cn658 cn659
noncomputable def tn655 : NCover := .two tn656 tn657
theorem cn655 : gSafe mask 38 38 tn655 12168127 17915904=true := pair cn656 cn657
noncomputable def tn653 : NCover := .two tn654 tn655
theorem cn653 : gSafe mask 38 38 tn653 3210175 8957952=true := pair cn654 cn655
noncomputable def tn652 : NCover := .two tn653 tn660
theorem cn652 : gSafe mask 38 38 tn652 3210175 4478976=true := pair cn653 cn660
noncomputable def tn650 : NCover := .two tn651 tn652
theorem cn650 : gSafe mask 38 38 tn650 970687 2239488=true := pair cn651 cn652
noncomputable def tn675 : NCover := .two tn676 tn677
theorem cn675 : gSafe mask 38 38 tn675 638105023 2293235712=true := pair cn676 cn677
noncomputable def tn674 : NCover := .two tn675 tn678
theorem cn674 : gSafe mask 38 38 tn674 638105023 1146617856=true := pair cn675 cn678
noncomputable def tn672 : NCover := .two tn673 tn674
theorem cn672 : gSafe mask 38 38 tn672 64796095 573308928=true := pair cn673 cn674
noncomputable def tn671 : NCover := .two tn672 tn679
theorem cn671 : gSafe mask 38 38 tn671 64796095 286654464=true := pair cn672 cn679
noncomputable def tn670 : NCover := .two tn671 tn680
theorem cn670 : gSafe mask 38 38 tn670 64796095 143327232=true := pair cn671 cn680
noncomputable def tn669 : NCover := .two tn670 tn681
theorem cn669 : gSafe mask 38 38 tn669 64796095 71663616=true := pair cn670 cn681
noncomputable def tn667 : NCover := .two tn668 tn669
theorem cn667 : gSafe mask 38 38 tn667 28964287 35831808=true := pair cn668 cn669
noncomputable def tn665 : NCover := .two tn666 tn667
theorem cn665 : gSafe mask 38 38 tn665 11048383 17915904=true := pair cn666 cn667
noncomputable def tn663 : NCover := .two tn664 tn665
theorem cn663 : gSafe mask 38 38 tn663 2090431 8957952=true := pair cn664 cn665
noncomputable def tn662 : NCover := .two tn663 tn682
theorem cn662 : gSafe mask 38 38 tn662 2090431 4478976=true := pair cn663 cn682
noncomputable def tn661 : NCover := .two tn662 tn683
theorem cn661 : gSafe mask 38 38 tn661 2090431 2239488=true := pair cn662 cn683
noncomputable def tn649 : NCover := .two tn650 tn661
theorem cn649 : gSafe mask 38 38 tn649 970687 1119744=true := pair cn650 cn661
noncomputable def tn646 : NCover := .three tn647 tn648 tn649
theorem cn646 : gSafe mask 38 38 tn646 224191 373248=true := triple cn647 cn648 cn649
noncomputable def tn644 : NCover := .three tn645 tn646 tn684
theorem cn644 : gSafe mask 38 38 tn644 99775 124416=true := triple cn645 cn646 cn684
noncomputable def tn641 : NCover := .three tn642 tn643 tn644
theorem cn641 : gSafe mask 38 38 tn641 16831 41472=true := triple cn642 cn643 cn644
noncomputable def tn640 : NCover := .two tn641 tn685
theorem cn640 : gSafe mask 38 38 tn640 16831 20736=true := pair cn641 cn685
noncomputable def tn638 : NCover := .two tn639 tn640
theorem cn638 : gSafe mask 38 38 tn638 6463 10368=true := pair cn639 cn640
noncomputable def tn625 : NCover := .two tn626 tn638
theorem cn625 : gSafe mask 38 38 tn625 1279 5184=true := pair cn626 cn638
noncomputable def tn624 : NCover := .two tn625 tn686
theorem cn624 : gSafe mask 38 38 tn624 1279 2592=true := pair cn625 cn686
noncomputable def tn623 : NCover := .two tn624 tn687
theorem cn623 : gSafe mask 38 38 tn623 1279 1296=true := pair cn624 cn687
noncomputable def t156 : NCover := .three tn543 tn544 tn623
theorem c156 : gSafe mask 38 38 t156 415 432=true := triple cn543 cn544 cn623
noncomputable def tn692 : NCover := .two tn693 tn694
theorem cn692 : gSafe mask 38 38 tn692 7711 124416=true := pair cn693 cn694
noncomputable def tn691 : NCover := .two tn692 tn695
theorem cn691 : gSafe mask 38 38 tn691 7711 62208=true := pair cn692 cn695
noncomputable def tn701 : NCover := cell8
theorem cn701 : gSafe mask 38 38 tn701 225439 497664=true := cell8_checked
noncomputable def tn700 : NCover := .two tn701 tn702
theorem cn700 : gSafe mask 38 38 tn700 225439 248832=true := pair cn701 cn702
noncomputable def tn698 : NCover := .two tn699 tn700
theorem cn698 : gSafe mask 38 38 tn698 101023 124416=true := pair cn699 cn700
noncomputable def tn696 : NCover := .two tn697 tn698
theorem cn696 : gSafe mask 38 38 tn696 38815 62208=true := pair cn697 cn698
noncomputable def tn690 : NCover := .two tn691 tn696
theorem cn690 : gSafe mask 38 38 tn690 7711 31104=true := pair cn691 cn696
noncomputable def tn711 : NCover := .three tn712 tn713 tn714
theorem cn711 : gSafe mask 38 38 tn711 391327 13436928=true := triple cn712 cn713 cn714
noncomputable def tn716 : NCover := cell30
theorem cn716 : gSafe mask 38 38 tn716 9349279 13436928=true := cell30_checked
noncomputable def tn710 : NCover := .three tn711 tn715 tn716
theorem cn710 : gSafe mask 38 38 tn710 391327 4478976=true := triple cn711 cn715 cn716
noncomputable def tn717 : NCover := cell22
theorem cn717 : gSafe mask 38 38 tn717 1884319 4478976=true := cell22_checked
noncomputable def tn709 : NCover := .three tn710 tn717 tn718
theorem cn709 : gSafe mask 38 38 tn709 391327 1492992=true := triple cn710 cn717 cn718
noncomputable def tn720 : NCover := .two tn721 tn722
theorem cn720 : gSafe mask 38 38 tn720 1137823 2985984=true := pair cn721 cn722
noncomputable def tn723 : NCover := cell20
theorem cn723 : gSafe mask 38 38 tn723 2630815 2985984=true := cell20_checked
noncomputable def tn719 : NCover := .two tn720 tn723
theorem cn719 : gSafe mask 38 38 tn719 1137823 1492992=true := pair cn720 cn723
noncomputable def tn708 : NCover := .two tn709 tn719
theorem cn708 : gSafe mask 38 38 tn708 391327 746496=true := pair cn709 cn719
noncomputable def tn706 : NCover := .two tn707 tn708
theorem cn706 : gSafe mask 38 38 tn706 18079 373248=true := pair cn707 cn708
noncomputable def tn731 : NCover := cell26
theorem cn731 : gSafe mask 38 38 tn731 4310431 6718464=true := cell26_checked
noncomputable def tn729 : NCover := .three tn730 tn731 tn732
theorem cn729 : gSafe mask 38 38 tn729 2070943 2239488=true := triple cn730 cn731 cn732
noncomputable def tn726 : NCover := .three tn727 tn728 tn729
theorem cn726 : gSafe mask 38 38 tn726 577951 746496=true := triple cn727 cn728 cn729
noncomputable def tn724 : NCover := .two tn725 tn726
theorem cn724 : gSafe mask 38 38 tn724 204703 373248=true := pair cn725 cn726
noncomputable def tn705 : NCover := .two tn706 tn724
theorem cn705 : gSafe mask 38 38 tn705 18079 186624=true := pair cn706 cn724
noncomputable def tn740 : NCover := cell25
theorem cn740 : gSafe mask 38 38 tn740 1791007 6718464=true := cell25_checked
noncomputable def tn743 : NCover := cell31
theorem cn743 : gSafe mask 38 38 tn743 6269983 20155392=true := cell31_checked
noncomputable def tn742 : NCover := .three tn743 tn744 tn745
theorem cn742 : gSafe mask 38 38 tn742 6269983 6718464=true := triple cn743 cn744 cn745
noncomputable def tn739 : NCover := .three tn740 tn741 tn742
theorem cn739 : gSafe mask 38 38 tn739 1791007 2239488=true := triple cn740 cn741 cn742
noncomputable def tn736 : NCover := .three tn737 tn738 tn739
theorem cn736 : gSafe mask 38 38 tn736 298015 746496=true := triple cn737 cn738 cn739
noncomputable def tn735 : NCover := .two tn736 tn746
theorem cn735 : gSafe mask 38 38 tn735 298015 373248=true := pair cn736 cn746
noncomputable def tn733 : NCover := .two tn734 tn735
theorem cn733 : gSafe mask 38 38 tn733 111391 186624=true := pair cn734 cn735
noncomputable def tn704 : NCover := .two tn705 tn733
theorem cn704 : gSafe mask 38 38 tn704 18079 93312=true := pair cn705 cn733
noncomputable def tn754 : NCover := cell19
theorem cn754 : gSafe mask 38 38 tn754 2039839 2519424=true := cell19_checked
noncomputable def tn751 : NCover := .three tn752 tn753 tn754
theorem cn751 : gSafe mask 38 38 tn751 360223 839808=true := triple cn752 cn753 cn754
noncomputable def tn765 : NCover := .two tn766 tn767
theorem cn765 : gSafe mask 38 38 tn765 52708255 68024448=true := pair cn766 cn767
noncomputable def tn762 : NCover := .three tn763 tn764 tn765
theorem cn762 : gSafe mask 38 38 tn762 7358623 22674816=true := triple cn763 cn764 cn765
noncomputable def tn761 : NCover := .three tn762 tn768 tn769
theorem cn761 : gSafe mask 38 38 tn761 7358623 7558272=true := triple cn762 cn768 cn769
noncomputable def tn758 : NCover := .three tn759 tn760 tn761
theorem cn758 : gSafe mask 38 38 tn758 2319775 2519424=true := triple cn759 cn760 cn761
noncomputable def tn755 : NCover := .three tn756 tn757 tn758
theorem cn755 : gSafe mask 38 38 tn755 640159 839808=true := triple cn756 cn757 cn758
noncomputable def tn749 : NCover := .three tn750 tn751 tn755
theorem cn749 : gSafe mask 38 38 tn749 80287 279936=true := triple cn750 cn751 cn755
noncomputable def tn776 : NCover := .two tn777 tn778
theorem cn776 : gSafe mask 38 38 tn776 2506399 4478976=true := pair cn777 cn778
noncomputable def tn774 : NCover := .two tn775 tn776
theorem cn774 : gSafe mask 38 38 tn774 266911 2239488=true := pair cn775 cn776
noncomputable def tn773 : NCover := .two tn774 tn779
theorem cn773 : gSafe mask 38 38 tn773 266911 1119744=true := pair cn774 cn779
noncomputable def tn789 : NCover := cell36
theorem cn789 : gSafe mask 38 38 tn789 59053471 107495424=true := cell36_checked
noncomputable def tn787 : NCover := .three tn788 tn789 tn790
theorem cn787 : gSafe mask 38 38 tn787 23221663 35831808=true := triple cn788 cn789 cn790
noncomputable def tn785 : NCover := .two tn786 tn787
theorem cn785 : gSafe mask 38 38 tn785 5305759 17915904=true := pair cn786 cn787
noncomputable def tn784 : NCover := .two tn785 tn791
theorem cn784 : gSafe mask 38 38 tn784 5305759 8957952=true := pair cn785 cn791
noncomputable def tn782 : NCover := .two tn783 tn784
theorem cn782 : gSafe mask 38 38 tn782 826783 4478976=true := pair cn783 cn784
noncomputable def tn781 : NCover := .two tn782 tn792
theorem cn781 : gSafe mask 38 38 tn781 826783 2239488=true := pair cn782 cn792
noncomputable def tn780 : NCover := .two tn781 tn793
theorem cn780 : gSafe mask 38 38 tn780 826783 1119744=true := pair cn781 cn793
noncomputable def tn772 : NCover := .two tn773 tn780
theorem cn772 : gSafe mask 38 38 tn772 266911 559872=true := pair cn773 cn780
noncomputable def tn771 : NCover := .two tn772 tn794
theorem cn771 : gSafe mask 38 38 tn771 266911 279936=true := pair cn772 cn794
noncomputable def tn748 : NCover := .three tn749 tn770 tn771
theorem cn748 : gSafe mask 38 38 tn748 80287 93312=true := triple cn749 cn770 cn771
noncomputable def tn703 : NCover := .three tn704 tn747 tn748
theorem cn703 : gSafe mask 38 38 tn703 18079 31104=true := triple cn704 cn747 cn748
noncomputable def tn797 : NCover := .two tn798 tn799
theorem cn797 : gSafe mask 38 38 tn797 59551 62208=true := pair cn798 cn799
noncomputable def tn795 : NCover := .two tn796 tn797
theorem cn795 : gSafe mask 38 38 tn795 28447 31104=true := pair cn796 cn797
noncomputable def tn689 : NCover := .three tn690 tn703 tn795
theorem cn689 : gSafe mask 38 38 tn689 7711 10368=true := triple cn690 cn703 cn795
noncomputable def t125 : NCover := .two tn688 tn689
theorem c125 : gSafe mask 38 38 t125 2527 5184=true := pair cn688 cn689
noncomputable def tn808 : NCover := .three tn809 tn810 tn811
theorem cn808 : gSafe mask 38 38 tn808 7615 55296=true := triple cn809 cn810 cn811
noncomputable def tn807 : NCover := .two tn808 tn812
theorem cn807 : gSafe mask 38 38 tn807 7615 27648=true := pair cn808 cn812
noncomputable def tn819 : NCover := .three tn820 tn821 tn822
theorem cn819 : gSafe mask 38 38 tn819 297919 331776=true := triple cn820 cn821 cn822
noncomputable def tn817 : NCover := .two tn818 tn819
theorem cn817 : gSafe mask 38 38 tn817 132031 165888=true := pair cn818 cn819
noncomputable def tn815 : NCover := .two tn816 tn817
theorem cn815 : gSafe mask 38 38 tn815 49087 82944=true := pair cn816 cn817
noncomputable def tn826 : NCover := .three tn827 tn828 tn829
theorem cn826 : gSafe mask 38 38 tn826 76735 663552=true := triple cn827 cn828 cn829
noncomputable def tn825 : NCover := .two tn826 tn830
theorem cn825 : gSafe mask 38 38 tn825 76735 331776=true := pair cn826 cn830
noncomputable def tn824 : NCover := .two tn825 tn831
theorem cn824 : gSafe mask 38 38 tn824 76735 165888=true := pair cn825 cn831
noncomputable def tn823 : NCover := .two tn824 tn832
theorem cn823 : gSafe mask 38 38 tn823 76735 82944=true := pair cn824 cn832
noncomputable def tn813 : NCover := .three tn814 tn815 tn823
theorem cn813 : gSafe mask 38 38 tn813 21439 27648=true := triple cn814 cn815 cn823
noncomputable def tn806 : NCover := .two tn807 tn813
theorem cn806 : gSafe mask 38 38 tn806 7615 13824=true := pair cn807 cn813
noncomputable def tn804 : NCover := .two tn805 tn806
theorem cn804 : gSafe mask 38 38 tn804 703 6912=true := pair cn805 cn806
noncomputable def tn803 : NCover := .two tn804 tn833
theorem cn803 : gSafe mask 38 38 tn803 703 3456=true := pair cn804 cn833
noncomputable def tn802 : NCover := .two tn803 tn834
theorem cn802 : gSafe mask 38 38 tn802 703 1728=true := pair cn803 cn834
noncomputable def tn844 : NCover := .two tn845 tn846
theorem cn844 : gSafe mask 38 38 tn844 564895 1679616=true := pair cn845 cn846
noncomputable def tn842 : NCover := .three tn843 tn844 tn847
theorem cn842 : gSafe mask 38 38 tn842 5023 559872=true := triple cn843 cn844 cn847
noncomputable def tn860 : NCover := .two tn861 tn862
theorem cn860 : gSafe mask 38 38 tn860 51139999 71663616=true := pair cn861 cn862
noncomputable def tn858 : NCover := .two tn859 tn860
theorem cn858 : gSafe mask 38 38 tn858 15308191 35831808=true := pair cn859 cn860
noncomputable def tn857 : NCover := .two tn858 tn863
theorem cn857 : gSafe mask 38 38 tn857 15308191 17915904=true := pair cn858 cn863
noncomputable def tn855 : NCover := .two tn856 tn857
theorem cn855 : gSafe mask 38 38 tn855 6350239 8957952=true := pair cn856 cn857
noncomputable def tn853 : NCover := .two tn854 tn855
theorem cn853 : gSafe mask 38 38 tn853 1871263 4478976=true := pair cn854 cn855
noncomputable def tn852 : NCover := .two tn853 tn864
theorem cn852 : gSafe mask 38 38 tn852 1871263 2239488=true := pair cn853 cn864
noncomputable def tn850 : NCover := .two tn851 tn852
theorem cn850 : gSafe mask 38 38 tn850 751519 1119744=true := pair cn851 cn852
noncomputable def tn848 : NCover := .two tn849 tn850
theorem cn848 : gSafe mask 38 38 tn848 191647 559872=true := pair cn849 cn850
noncomputable def tn841 : NCover := .three tn842 tn848 tn865
theorem cn841 : gSafe mask 38 38 tn841 5023 186624=true := triple cn842 cn848 cn865
noncomputable def tn878 : NCover := .two tn879 tn880
theorem cn878 : gSafe mask 38 38 tn878 19289503 23887872=true := pair cn879 cn880
noncomputable def tn876 : NCover := .two tn877 tn878
theorem cn876 : gSafe mask 38 38 tn876 7345567 11943936=true := pair cn877 cn878
noncomputable def tn874 : NCover := .two tn875 tn876
theorem cn874 : gSafe mask 38 38 tn874 1373599 5971968=true := pair cn875 cn876
noncomputable def tn873 : NCover := .two tn874 tn881
theorem cn873 : gSafe mask 38 38 tn873 1373599 2985984=true := pair cn874 cn881
noncomputable def tn872 : NCover := .two tn873 tn882
theorem cn872 : gSafe mask 38 38 tn872 1373599 1492992=true := pair cn873 cn882
noncomputable def tn870 : NCover := .two tn871 tn872
theorem cn870 : gSafe mask 38 38 tn870 627103 746496=true := pair cn871 cn872
noncomputable def tn868 : NCover := .two tn869 tn870
theorem cn868 : gSafe mask 38 38 tn868 253855 373248=true := pair cn869 cn870
noncomputable def tn866 : NCover := .two tn867 tn868
theorem cn866 : gSafe mask 38 38 tn866 67231 186624=true := pair cn867 cn868
noncomputable def tn840 : NCover := .three tn841 tn866 tn883
theorem cn840 : gSafe mask 38 38 tn840 5023 62208=true := triple cn841 cn866 cn883
noncomputable def tn892 : NCover := .two tn893 tn894
theorem cn892 : gSafe mask 38 38 tn892 2037151 3981312=true := pair cn893 cn894
noncomputable def tn890 : NCover := .two tn891 tn892
theorem cn890 : gSafe mask 38 38 tn890 46495 1990656=true := pair cn891 cn892
noncomputable def tn889 : NCover := .two tn890 tn895
theorem cn889 : gSafe mask 38 38 tn889 46495 995328=true := pair cn890 cn895
noncomputable def tn888 : NCover := .two tn889 tn896
theorem cn888 : gSafe mask 38 38 tn888 46495 497664=true := pair cn889 cn896
noncomputable def tn887 : NCover := .two tn888 tn897
theorem cn887 : gSafe mask 38 38 tn887 46495 248832=true := pair cn888 cn897
noncomputable def tn886 : NCover := .two tn887 tn898
theorem cn886 : gSafe mask 38 38 tn886 46495 124416=true := pair cn887 cn898
noncomputable def tn885 : NCover := .two tn886 tn899
theorem cn885 : gSafe mask 38 38 tn885 46495 62208=true := pair cn886 cn899
noncomputable def tn839 : NCover := .three tn840 tn884 tn885
theorem cn839 : gSafe mask 38 38 tn839 5023 20736=true := triple cn840 cn884 cn885
noncomputable def tn907 : NCover := cell12
theorem cn907 : gSafe mask 38 38 tn907 509599 559872=true := cell12_checked
noncomputable def tn904 : NCover := .three tn905 tn906 tn907
theorem cn904 : gSafe mask 38 38 tn904 136351 186624=true := triple cn905 cn906 cn907
noncomputable def tn901 : NCover := .three tn902 tn903 tn904
theorem cn901 : gSafe mask 38 38 tn901 11935 62208=true := triple cn902 cn903 cn904
noncomputable def tn908 : NCover := cell3
theorem cn908 : gSafe mask 38 38 tn908 32671 62208=true := cell3_checked
noncomputable def tn900 : NCover := .three tn901 tn908 tn909
theorem cn900 : gSafe mask 38 38 tn900 11935 20736=true := triple cn901 cn908 cn909
noncomputable def tn838 : NCover := .three tn839 tn900 tn910
theorem cn838 : gSafe mask 38 38 tn838 5023 6912=true := triple cn839 cn900 cn910
noncomputable def tn836 : NCover := .two tn837 tn838
theorem cn836 : gSafe mask 38 38 tn836 1567 3456=true := pair cn837 cn838
noncomputable def tn835 : NCover := .two tn836 tn911
theorem cn835 : gSafe mask 38 38 tn835 1567 1728=true := pair cn836 cn911
noncomputable def tn801 : NCover := .two tn802 tn835
theorem cn801 : gSafe mask 38 38 tn801 703 864=true := pair cn802 cn835
noncomputable def t155 : NCover := .two tn800 tn801
theorem c155 : gSafe mask 38 38 t155 271 432=true := pair cn800 cn801
noncomputable def tn914 : NCover := .two tn915 tn916
theorem cn914 : gSafe mask 38 38 tn914 255 6912=true := pair cn915 cn916
noncomputable def tn924 : NCover := .two tn925 tn926
theorem cn924 : gSafe mask 38 38 tn924 31359 331776=true := pair cn925 cn926
noncomputable def tn923 : NCover := .two tn924 tn927
theorem cn923 : gSafe mask 38 38 tn923 31359 165888=true := pair cn924 cn927
noncomputable def tn943 : NCover := .three tn944 tn945 tn946
theorem cn943 : gSafe mask 38 38 tn943 300205695 429981696=true := triple cn944 cn945 cn946
noncomputable def tn940 : NCover := .three tn941 tn942 tn943
theorem cn940 : gSafe mask 38 38 tn940 13551231 143327232=true := triple cn941 cn942 cn943
noncomputable def tn939 : NCover := .three tn940 tn947 tn948
theorem cn939 : gSafe mask 38 38 tn939 13551231 47775744=true := triple cn940 cn947 cn948
noncomputable def tn938 : NCover := .two tn939 tn949
theorem cn938 : gSafe mask 38 38 tn938 13551231 23887872=true := pair cn939 cn949
noncomputable def tn936 : NCover := .two tn937 tn938
theorem cn936 : gSafe mask 38 38 tn936 1607295 11943936=true := pair cn937 cn938
noncomputable def tn955 : NCover := .three tn956 tn957 tn958
theorem cn955 : gSafe mask 38 38 tn955 29476479 143327232=true := triple cn956 cn957 cn958
noncomputable def tn954 : NCover := .two tn955 tn959
theorem cn954 : gSafe mask 38 38 tn954 29476479 71663616=true := pair cn955 cn959
noncomputable def tn953 : NCover := .two tn954 tn960
theorem cn953 : gSafe mask 38 38 tn953 29476479 35831808=true := pair cn954 cn960
noncomputable def tn950 : NCover := .three tn951 tn952 tn953
theorem cn950 : gSafe mask 38 38 tn950 5588607 11943936=true := triple cn951 cn952 cn953
noncomputable def tn935 : NCover := .three tn936 tn950 tn961
theorem cn935 : gSafe mask 38 38 tn935 1607295 3981312=true := triple cn936 cn950 cn961
noncomputable def tn934 : NCover := .two tn935 tn962
theorem cn934 : gSafe mask 38 38 tn934 1607295 1990656=true := pair cn935 cn962
noncomputable def tn931 : NCover := .three tn932 tn933 tn934
theorem cn931 : gSafe mask 38 38 tn931 280191 663552=true := triple cn932 cn933 cn934
noncomputable def tn930 : NCover := .two tn931 tn963
theorem cn930 : gSafe mask 38 38 tn930 280191 331776=true := pair cn931 cn963
noncomputable def tn928 : NCover := .two tn929 tn930
theorem cn928 : gSafe mask 38 38 tn928 114303 165888=true := pair cn929 cn930
noncomputable def tn922 : NCover := .two tn923 tn928
theorem cn922 : gSafe mask 38 38 tn922 31359 82944=true := pair cn923 cn928
noncomputable def tn921 : NCover := .two tn922 tn964
theorem cn921 : gSafe mask 38 38 tn921 31359 41472=true := pair cn922 cn964
noncomputable def tn919 : NCover := .two tn920 tn921
theorem cn919 : gSafe mask 38 38 tn919 10623 20736=true := pair cn920 cn921
noncomputable def tn917 : NCover := .three tn918 tn919 tn965
theorem cn917 : gSafe mask 38 38 tn917 3711 6912=true := triple cn918 cn919 cn965
noncomputable def tn913 : NCover := .two tn914 tn917
theorem cn913 : gSafe mask 38 38 tn913 255 3456=true := pair cn914 cn917
noncomputable def tn966 : NCover := .three tn967 tn968 tn969
theorem cn966 : gSafe mask 38 38 tn966 1983 3456=true := triple cn967 cn968 cn969
noncomputable def tn912 : NCover := .two tn913 tn966
theorem cn912 : gSafe mask 38 38 tn912 255 1728=true := pair cn913 cn966
noncomputable def tn977 : NCover := .three tn978 tn979 tn980
theorem cn977 : gSafe mask 38 38 tn977 65055 124416=true := triple cn978 cn979 cn980
noncomputable def tn975 : NCover := .two tn976 tn977
theorem cn975 : gSafe mask 38 38 tn975 2847 62208=true := pair cn976 cn977
noncomputable def tn988 : NCover := .two tn989 tn990
theorem cn988 : gSafe mask 38 38 tn988 469407 2239488=true := pair cn989 cn990
noncomputable def tn987 : NCover := .two tn988 tn991
theorem cn987 : gSafe mask 38 38 tn987 469407 1119744=true := pair cn988 cn991
noncomputable def tn986 : NCover := .two tn987 tn992
theorem cn986 : gSafe mask 38 38 tn986 469407 559872=true := pair cn987 cn992
noncomputable def tn983 : NCover := .three tn984 tn985 tn986
theorem cn983 : gSafe mask 38 38 tn983 96159 186624=true := triple cn984 cn985 cn986
noncomputable def tn981 : NCover := .three tn982 tn983 tn993
theorem cn981 : gSafe mask 38 38 tn981 33951 62208=true := triple cn982 cn983 cn993
noncomputable def tn974 : NCover := .two tn975 tn981
theorem cn974 : gSafe mask 38 38 tn974 2847 31104=true := pair cn975 cn981
noncomputable def tn973 : NCover := .three tn974 tn994 tn995
theorem cn973 : gSafe mask 38 38 tn973 2847 10368=true := triple cn974 cn994 cn995
noncomputable def tn972 : NCover := .three tn973 tn996 tn997
theorem cn972 : gSafe mask 38 38 tn972 2847 3456=true := triple cn973 cn996 cn997
noncomputable def tn970 : NCover := .two tn971 tn972
theorem cn970 : gSafe mask 38 38 tn970 1119 1728=true := pair cn971 cn972
noncomputable def t93 : NCover := .two tn912 tn970
theorem c93 : gSafe mask 38 38 t93 255 864=true := pair cn912 cn970
noncomputable def tn1001 : NCover := .three tn1002 tn1003 tn1004
theorem cn1001 : gSafe mask 38 38 tn1001 231 288=true := triple cn1002 cn1003 cn1004
noncomputable def tn999 : NCover := .two tn1000 tn1001
theorem cn999 : gSafe mask 38 38 tn999 87 144=true := pair cn1000 cn1001
noncomputable def tn1017 : NCover := .three tn1018 tn1019 tn1020
theorem cn1017 : gSafe mask 38 38 tn1017 11079 1119744=true := triple cn1018 cn1019 cn1020
noncomputable def tn1016 : NCover := .two tn1017 tn1021
theorem cn1016 : gSafe mask 38 38 tn1016 11079 559872=true := pair cn1017 cn1021
noncomputable def tn1022 : NCover := .three tn1023 tn1024 tn1025
theorem cn1022 : gSafe mask 38 38 tn1022 197703 559872=true := triple cn1023 cn1024 cn1025
noncomputable def tn1015 : NCover := .three tn1016 tn1022 tn1026
theorem cn1015 : gSafe mask 38 38 tn1015 11079 186624=true := triple cn1016 cn1022 cn1026
noncomputable def tn1014 : NCover := .three tn1015 tn1027 tn1028
theorem cn1014 : gSafe mask 38 38 tn1014 11079 62208=true := triple cn1015 cn1027 cn1028
noncomputable def tn1013 : NCover := .three tn1014 tn1029 tn1030
theorem cn1013 : gSafe mask 38 38 tn1013 11079 20736=true := triple cn1014 cn1029 cn1030
noncomputable def tn1011 : NCover := .two tn1012 tn1013
theorem cn1011 : gSafe mask 38 38 tn1011 711 10368=true := pair cn1012 cn1013
noncomputable def tn1035 : NCover := .two tn1036 tn1037
theorem cn1035 : gSafe mask 38 38 tn1035 66375 186624=true := pair cn1036 cn1037
noncomputable def tn1033 : NCover := .three tn1034 tn1035 tn1038
theorem cn1033 : gSafe mask 38 38 tn1033 4167 62208=true := triple cn1034 cn1035 cn1038
noncomputable def tn1032 : NCover := .three tn1033 tn1039 tn1040
theorem cn1032 : gSafe mask 38 38 tn1032 4167 20736=true := triple cn1033 cn1039 cn1040
noncomputable def tn1031 : NCover := .two tn1032 tn1041
theorem cn1031 : gSafe mask 38 38 tn1031 4167 10368=true := pair cn1032 cn1041
noncomputable def tn1010 : NCover := .three tn1011 tn1031 tn1042
theorem cn1010 : gSafe mask 38 38 tn1010 711 3456=true := triple cn1011 cn1031 cn1042
noncomputable def tn1009 : NCover := .three tn1010 tn1043 tn1044
theorem cn1009 : gSafe mask 38 38 tn1009 711 1152=true := triple cn1010 cn1043 cn1044
noncomputable def tn1007 : NCover := .two tn1008 tn1009
theorem cn1007 : gSafe mask 38 38 tn1007 135 576=true := pair cn1008 cn1009
noncomputable def tn1006 : NCover := .two tn1007 tn1045
theorem cn1006 : gSafe mask 38 38 tn1006 135 288=true := pair cn1007 cn1045
noncomputable def tn1005 : NCover := .two tn1006 tn1046
theorem cn1005 : gSafe mask 38 38 tn1005 135 144=true := pair cn1006 cn1046
noncomputable def t49 : NCover := .three tn998 tn999 tn1005
theorem c49 : gSafe mask 38 38 t49 39 48=true := triple cn998 cn999 cn1005
noncomputable def tn1062 : NCover := .two tn1063 tn1064
theorem cn1062 : gSafe mask 38 38 tn1062 23155135 30233088=true := pair cn1063 cn1064
noncomputable def tn1059 : NCover := .three tn1060 tn1061 tn1062
theorem cn1059 : gSafe mask 38 38 tn1059 2999743 10077696=true := triple cn1060 cn1061 cn1062
noncomputable def tn1066 : NCover := .two tn1067 tn1068
theorem cn1066 : gSafe mask 38 38 tn1066 9718207 10077696=true := pair cn1067 cn1068
noncomputable def tn1058 : NCover := .three tn1059 tn1065 tn1066
theorem cn1058 : gSafe mask 38 38 tn1058 2999743 3359232=true := triple cn1059 cn1065 cn1066
noncomputable def tn1055 : NCover := .three tn1056 tn1057 tn1058
theorem cn1055 : gSafe mask 38 38 tn1055 760255 1119744=true := triple cn1056 cn1057 cn1058
noncomputable def tn1052 : NCover := .three tn1053 tn1054 tn1055
theorem cn1052 : gSafe mask 38 38 tn1052 13759 373248=true := triple cn1053 cn1054 cn1055
noncomputable def tn1051 : NCover := .three tn1052 tn1069 tn1070
theorem cn1051 : gSafe mask 38 38 tn1051 13759 124416=true := triple cn1052 cn1069 cn1070
noncomputable def tn1071 : NCover := .two tn1072 tn1073
theorem cn1071 : gSafe mask 38 38 tn1071 55231 124416=true := pair cn1072 cn1073
noncomputable def tn1050 : NCover := .three tn1051 tn1071 tn1074
theorem cn1050 : gSafe mask 38 38 tn1050 13759 41472=true := triple cn1051 cn1071 cn1074
noncomputable def tn1097 : NCover := .three tn1098 tn1099 tn1100
theorem cn1097 : gSafe mask 38 38 tn1097 246709951 764411904=true := triple cn1098 cn1099 cn1100
noncomputable def tn1096 : NCover := .three tn1097 tn1101 tn1102
theorem cn1096 : gSafe mask 38 38 tn1096 246709951 254803968=true := triple cn1097 cn1101 cn1102
noncomputable def tn1093 : NCover := .three tn1094 tn1095 tn1096
theorem cn1093 : gSafe mask 38 38 tn1093 76840639 84934656=true := triple cn1094 cn1095 cn1096
noncomputable def tn1091 : NCover := .two tn1092 tn1093
theorem cn1091 : gSafe mask 38 38 tn1091 34373311 42467328=true := pair cn1092 cn1093
noncomputable def tn1089 : NCover := .two tn1090 tn1091
theorem cn1089 : gSafe mask 38 38 tn1089 13139647 21233664=true := pair cn1090 cn1091
noncomputable def tn1087 : NCover := .two tn1088 tn1089
theorem cn1087 : gSafe mask 38 38 tn1087 2522815 10616832=true := pair cn1088 cn1089
end CollatzConjecture.TriplingEightCommonIntervalData
