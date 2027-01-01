import Collatz.Community.Ledger.Row314FloorAtoms
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

/-! Remaining JointInterior Floor atoms (u <= 24) for cell-18 class 3
price-1 helper, extending Row314FloorAtoms (n-50219b513d). Each atom
z = r mod 2^u gives Floor(d) via a JointInterior receipt gate and
Floor(B) via clause 2 with a CompanionBook Foot gate; both rows not
Raised. Hence unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest3
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class3_u20_r281354_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (669998119640100612285136896 * t + 179774206669679684022420274) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (669998119640100612285136896 * t + 179774206669679684022420274) := by
    refine Or.inr (Or.inl ⟨8077716527296737705984 * t + 2167416650627889708989, ?_, ?_⟩)
    · show 669998119640100612285136896 * t + 179774206669679684022420274 = Row314StratifiedPrice.parent (127 + 288 * (8077716527296737705984 * t + 2167416650627889708989))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 2167416650627889708989)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 2167416650627889708989))
          = 15176431954 + 8264970432 * (144115188075855872 * t + 38669054204667975) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (186531119764368770727936 * t + 50050116697132539039538) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_37042,
      Row314JointInterior.PathData.b41472_37042Path,
      Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (186531119764368770727936 * t + 50050116697132539039538) % 301989888 = 571723570 % 301989888
    have h : 186531119764368770727936 * t + 50050116697132539039538 = 571723570 + 301989888 * (617673396283947 * t + 165734412594411) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (669998119640100612285136896 * t + 179774206669679684022420274) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (186531119764368770727936 * t + 50050116697132539039538) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (35169 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u20_r786338_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (669998119640100612285136896 * t + 502438782674028980205241138) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (669998119640100612285136896 * t + 502438782674028980205241138) := by
    refine Or.inr (Or.inl ⟨8077716527296737705984 * t + 6057566342038350938045, ?_, ?_⟩)
    · show 669998119640100612285136896 * t + 502438782674028980205241138 = Row314StratifiedPrice.parent (127 + 288 * (8077716527296737705984 * t + 6057566342038350938045))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 6057566342038350938045)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 6057566342038350938045))
          = 15176431954 + 8264970432 * (144115188075855872 * t + 108073526684772423) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (186531119764368770727936 * t + 139881689213659714291762) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_22194,
      Row314JointInterior.PathData.b41472_22194Path,
      Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (186531119764368770727936 * t + 139881689213659714291762) % 301989888 = 463603762 % 301989888
    have h : 186531119764368770727936 * t + 139881689213659714291762 = 463603762 + 301989888 * (617673396283947 * t + 463199910897875) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (669998119640100612285136896 * t + 502438782674028980205241138) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (186531119764368770727936 * t + 139881689213659714291762) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (98292 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u20_r339706_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (669998119640100612285136896 * t + 217058800516228862077289266) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (669998119640100612285136896 * t + 217058800516228862077289266) := by
    refine Or.inr (Or.inl ⟨8077716527296737705984 * t + 2616931912088021581757, ?_, ?_⟩)
    · show 669998119640100612285136896 * t + 217058800516228862077289266 = Row314StratifiedPrice.parent (127 + 288 * (8077716527296737705984 * t + 2616931912088021581757))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 2616931912088021581757)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 2616931912088021581757))
          = 15176431954 + 8264970432 * (144115188075855872 * t + 46688892017666119) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (186531119764368770727936 * t + 60430350366881271138610) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103090,
      Row314JointInterior.PathData.b124416_103090Path,
      Row314JointInterior.b124416_103090[20]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (186531119764368770727936 * t + 60430350366881271138610) % 8153726976 = 23063578930 % 8153726976
    have h : 186531119764368770727936 * t + 60430350366881271138610 = 23063578930 + 8153726976 * (22876792454961 * t + 7411377710430) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (669998119640100612285136896 * t + 217058800516228862077289266) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (186531119764368770727936 * t + 60430350366881271138610) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (42463 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u21_r1137818_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1339996239280201224570273792 * t + 727020443031602072862311218) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1339996239280201224570273792 * t + 727020443031602072862311218) := by
    refine Or.inr (Or.inl ⟨16155433054593475411968 * t + 8765196313556159250365, ?_, ?_⟩)
    · show 1339996239280201224570273792 * t + 727020443031602072862311218 = Row314StratifiedPrice.parent (127 + 288 * (16155433054593475411968 * t + 8765196313556159250365))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (16155433054593475411968 * t + 8765196313556159250365)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (16155433054593475411968 * t + 8765196313556159250365))
          = 15176431954 + 8264970432 * (288230376151711744 * t + 156380570051110983) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (373062239528737541455872 * t + 202406444667513641461042) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (373062239528737541455872 * t + 202406444667513641461042) % 603979776 = 1620665650 % 603979776
    have h : 373062239528737541455872 * t + 202406444667513641461042 = 1620665650 + 603979776 * (617673396283947 * t + 335121228740467) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1339996239280201224570273792 * t + 727020443031602072862311218) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (373062239528737541455872 * t + 202406444667513641461042) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (142227 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u21_r1756362_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1339996239280201224570273792 * t + 1122245316493007248190849842) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1339996239280201224570273792 * t + 1122245316493007248190849842) := by
    refine Or.inr (Or.inl ⟨16155433054593475411968 * t + 13530156689971634454461, ?_, ?_⟩)
    · show 1339996239280201224570273792 * t + 1122245316493007248190849842 = Row314StratifiedPrice.parent (127 + 288 * (16155433054593475411968 * t + 13530156689971634454461))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (16155433054593475411968 * t + 13530156689971634454461)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (16155433054593475411968 * t + 13530156689971634454461))
          = 15176431954 + 8264970432 * (288230376151711744 * t + 241392610087495751) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (373062239528737541455872 * t + 312439198558058262853426) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_60594,
      Row314JointInterior.PathData.b124416_60594Path,
      Row314JointInterior.b124416_60594[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (373062239528737541455872 * t + 312439198558058262853426) % 603979776 = 1502115634 % 603979776
    have h : 373062239528737541455872 * t + 312439198558058262853426 = 1502115634 + 603979776 * (617673396283947 * t + 517300762332242) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1339996239280201224570273792 * t + 1122245316493007248190849842) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (373062239528737541455872 * t + 312439198558058262853426) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (219545 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u22_r2152722_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 1375503501594087454761796402) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 1375503501594087454761796402) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 16583520225623160864701, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 1375503501594087454761796402 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 16583520225623160864701))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 16583520225623160864701)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 16583520225623160864701))
          = 15176431954 + 8264970432 * (576460752303423488 * t + 295867913685657671) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 382947654435176569934386) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_21682,
      Row314JointInterior.PathData.b41472_21682Path,
      Row314JointInterior.b41472_21682[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 382947654435176569934386) % 1207959552 = 3047461426 % 1207959552
    have h : 746124479057475082911744 * t + 382947654435176569934386 = 3047461426 + 1207959552 * (617673396283947 * t + 317020262641355) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 1375503501594087454761796402) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 382947654435176569934386) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (269090 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u22_r1609130_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 1028169957958336138659480370) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 1028169957958336138659480370) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 12395953389736884387773, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 1028169957958336138659480370 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 12395953389736884387773))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 12395953389736884387773)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 12395953389736884387773))
          = 15176431954 + 8264970432 * (576460752303423488 * t + 221157198089906247) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 286248107187334974458674) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 286248107187334974458674) % 1207959552 = 3241331506 % 1207959552
    have h : 746124479057475082911744 * t + 286248107187334974458674 = 3241331506 + 1207959552 * (617673396283947 * t + 236968288146234) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 1028169957958336138659480370) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 286248107187334974458674) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (201141 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u22_r497938_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 318162719037053675999314738) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 318162719037053675999314738) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 3835873830982996672445, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 318162719037053675999314738 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 3835873830982996672445))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 3835873830982996672445)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 3835873830982996672445))
          = 15176431954 + 8264970432 * (576460752303423488 * t + 68436132503447623) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 88578231057032103629362) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23140,
      Row314JointInterior.PathData.b41472_23140Path,
      Row314JointInterior.b41472_23140[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 88578231057032103629362) % 1207959552 = 1881969202 % 1207959552
    have h : 746124479057475082911744 * t + 88578231057032103629362 = 1881969202 + 1207959552 * (617673396283947 * t + 73328805513705) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 318162719037053675999314738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 88578231057032103629362) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (62242 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u22_r2595090_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 1658158958317254900569588530) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 1658158958317254900569588530) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 19991306885576472084413, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 1658158958317254900569588530 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 19991306885576472084413))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 19991306885576472084413)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 19991306885576472084413))
          = 15176431954 + 8264970432 * (576460752303423488 * t + 356666508655159367) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 461640470585769645085234) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_2404,
      Row314JointInterior.PathData.b41472_2404Path,
      Row314JointInterior.b41472_2404[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 461640470585769645085234) % 1207959552 = 1277989426 % 1207959552
    have h : 746124479057475082911744 * t + 461640470585769645085234 = 1277989426 + 1207959552 * (617673396283947 * t + 382165503655679) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 1658158958317254900569588530) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 461640470585769645085234) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (324386 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u22_r3643666_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 2328157077957355512854725426) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 2328157077957355512854725426) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 28069023412873209790397, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 2328157077957355512854725426 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 28069023412873209790397))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 28069023412873209790397)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 28069023412873209790397))
          = 15176431954 + 8264970432 * (576460752303423488 * t + 500781696731015239) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 648171590350138415813170) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_33508,
      Row314JointInterior.PathData.b41472_33508Path,
      Row314JointInterior.b41472_33508[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 648171590350138415813170) % 1207959552 = 2183959090 % 1207959552
    have h : 746124479057475082911744 * t + 648171590350138415813170 = 2183959090 + 1207959552 * (617673396283947 * t + 536583852726665) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 2328157077957355512854725426) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 648171590350138415813170) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (455458 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u22_r1546514_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 988160838677154288284451634) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 988160838677154288284451634) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 11913590358279734378429, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 988160838677154288284451634 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 11913590358279734378429))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 11913590358279734378429)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 11913590358279734378429))
          = 15176431954 + 8264970432 * (576460752303423488 * t + 212551320579303495) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 275109350821400874357298) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_12772,
      Row314JointInterior.PathData.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 275109350821400874357298) % 1207959552 = 1579979314 % 1207959552
    have h : 746124479057475082911744 * t + 275109350821400874357298 = 1579979314 + 1207959552 * (617673396283947 * t + 227747154584692) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 988160838677154288284451634) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 275109350821400874357298) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (193314 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u23_r3858450_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (5359984957120804898281095168 * t + 2465395462326995262294967090) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (5359984957120804898281095168 * t + 2465395462326995262294967090) := by
    refine Or.inr (Or.inl ⟨64621732218373901647872 * t + 29723614273811189022653, ?_, ?_⟩)
    · show 5359984957120804898281095168 * t + 2465395462326995262294967090 = Row314StratifiedPrice.parent (127 + 288 * (64621732218373901647872 * t + 29723614273811189022653))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (64621732218373901647872 * t + 29723614273811189022653)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (64621732218373901647872 * t + 29723614273811189022653))
          = 15176431954 + 8264970432 * (1152921504606846976 * t + 530301384913545287) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1492248958114950165823488 * t + 686379502821404382278194) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_37554,
      Row314JointInterior.PathData.b124416_37554Path,
      Row314JointInterior.b124416_37554[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (1492248958114950165823488 * t + 686379502821404382278194) % 2415919104 = 5561070130 % 2415919104
    have h : 1492248958114950165823488 * t + 686379502821404382278194 = 5561070130 + 2415919104 * (617673396283947 * t + 284106989213741) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (5359984957120804898281095168 * t + 2465395462326995262294967090) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1492248958114950165823488 * t + 686379502821404382278194) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (482306 + 1048576 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u24_r2879042_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (10719969914241609796562190336 * t + 1839592927879829143218275122) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (10719969914241609796562190336 * t + 1839592927879829143218275122) := by
    refine Or.inr (Or.inl ⟨129243464436747803295744 * t + 22178734180649946267581, ?_, ?_⟩)
    · show 10719969914241609796562190336 * t + 1839592927879829143218275122 = Row314StratifiedPrice.parent (127 + 288 * (129243464436747803295744 * t + 22178734180649946267581))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 22178734180649946267581)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 22178734180649946267581))
          = 15176431954 + 8264970432 * (2305843009213693952 * t + 395692574371440711) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2984497916229900331646976 * t + 512152674297596008825906) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[12]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2984497916229900331646976 * t + 512152674297596008825906) % 4831838208 = 13663044658 % 4831838208
    have h : 2984497916229900331646976 * t + 512152674297596008825906 = 13663044658 + 4831838208 * (617673396283947 * t + 105995410494006) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (10719969914241609796562190336 * t + 1839592927879829143218275122) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2984497916229900331646976 * t + 512152674297596008825906) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (359880 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u24_r13133154_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (10719969914241609796562190336 * t + 8391560318492423146552673074) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (10719969914241609796562190336 * t + 8391560318492423146552673074) := by
    refine Or.inr (Or.inl ⟨129243464436747803295744 * t + 101171396586762431840189, ?_, ?_⟩)
    · show 10719969914241609796562190336 * t + 8391560318492423146552673074 = Row314StratifiedPrice.parent (127 + 288 * (129243464436747803295744 * t + 101171396586762431840189))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 101171396586762431840189)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 101171396586762431840189))
          = 15176431954 + 8264970432 * (2305843009213693952 * t + 1805006996436117575) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2984497916229900331646976 * t + 2336256023553397194764338) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_4274,
      Row314JointInterior.PathData.b13824_4274Path,
      Row314JointInterior.b13824_4274[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2984497916229900331646976 * t + 2336256023553397194764338) % 4831838208 = 11157647410 % 4831838208
    have h : 2984497916229900331646976 * t + 2336256023553397194764338 = 11157647410 + 4831838208 * (617673396283947 * t + 483512883292591) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (10719969914241609796562190336 * t + 8391560318492423146552673074) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2984497916229900331646976 * t + 2336256023553397194764338) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (1641644 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u24_r8835602_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (10719969914241609796562190336 * t + 5645596497981984545509720882) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (10719969914241609796562190336 * t + 5645596497981984545509720882) := by
    refine Or.inr (Or.inl ⟨129243464436747803295744 * t + 68065158395809034354621, ?_, ?_⟩)
    · show 10719969914241609796562190336 * t + 5645596497981984545509720882 = Row314StratifiedPrice.parent (127 + 288 * (129243464436747803295744 * t + 68065158395809034354621))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 68065158395809034354621)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 68065158395809034354621))
          = 15176431954 + 8264970432 * (2305843009213693952 * t + 1214355947064617031) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2984497916229900331646976 * t + 1571764764163898923414066) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_75954,
      Row314JointInterior.PathData.b124416_75954Path,
      Row314JointInterior.b124416_75954[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2984497916229900331646976 * t + 1571764764163898923414066) % 4831838208 = 7781610034 % 4831838208
    have h : 2984497916229900331646976 * t + 1571764764163898923414066 = 7781610034 + 4831838208 * (617673396283947 * t + 325293334855779) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (10719969914241609796562190336 * t + 5645596497981984545509720882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2984497916229900331646976 * t + 1571764764163898923414066) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (1104450 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u24_r8710282_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (10719969914241609796562190336 * t + 5565522030939731615124538162) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (10719969914241609796562190336 * t + 5565522030939731615124538162) := by
    refine Or.inr (Or.inl ⟨129243464436747803295744 * t + 67099754423945452535741, ?_, ?_⟩)
    · show 10719969914241609796562190336 * t + 5565522030939731615124538162 = Row314StratifiedPrice.parent (127 + 288 * (129243464436747803295744 * t + 67099754423945452535741))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 67099754423945452535741)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 67099754423945452535741))
          = 15176431954 + 8264970432 * (2305843009213693952 * t + 1197132097415505991) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2984497916229900331646976 * t + 1549471597117475302858546) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2984497916229900331646976 * t + 1549471597117475302858546) % 14495514624 = 34422054706 % 14495514624
    have h : 2984497916229900331646976 * t + 1549471597117475302858546 = 34422054706 + 14495514624 * (205891132094649 * t + 106893176083035) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (10719969914241609796562190336 * t + 5565522030939731615124538162) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2984497916229900331646976 * t + 1549471597117475302858546) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (1088785 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest3
