import Collatz.Community.Ledger.Row314FloorAtomsRest2B1
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 2 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest2B2
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class2_u27_r98938721_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 63217885171026280119924409138) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 63217885171026280119924409138) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 762175506016424094810045, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 63217885171026280119924409138 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 762175506016424094810045))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 762175506016424094810045)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 762175506016424094810045))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 6799017149536357307) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 17600202992242900421779762) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_106674,
      Row314JointInterior.PathData.b124416_106674Path,
      Row314JointInterior.b124416_106674[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 17600202992242900421779762) % 38654705664 = 110451958066 % 38654705664
    have h : 23875983329839202653175808 * t + 17600202992242900421779762 = 110451958066 + 38654705664 * (617673396283947 * t + 455318510124739) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 63217885171026280119924409138) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 17600202992242900421779762) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (12367340 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r103287457_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 65996553520112290648742937394) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 65996553520112290648742937394) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 795676040703514306625469, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 65996553520112290648742937394 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 795676040703514306625469))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 795676040703514306625469)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 795676040703514306625469))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 7097860011919363003) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 18373799370225633185585458) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_8370,
      Row314JointInterior.PathData.b124416_8370Path,
      Row314JointInterior.b124416_8370[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 18373799370225633185585458) % 38654705664 = 41255262514 % 38654705664
    have h : 23875983329839202653175808 * t + 18373799370225633185585458 = 41255262514 + 38654705664 * (617673396283947 * t + 475331503748521) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 65996553520112290648742937394) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 18373799370225633185585458) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (12910932 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r14503201_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 9266965418109841015258727218) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 9266965418109841015258727218) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 111725566865714711314365, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 9266965418109841015258727218 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 111725566865714711314365))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 111725566865714711314365)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 111725566865714711314365))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 996652397204294587) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 2579973563487374233717042) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_100,
      Row314JointInterior.PathData.b41472_100Path,
      Row314JointInterior.b41472_100[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 2579973563487374233717042) % 38654705664 = 77402884402 % 38654705664
    have h : 23875983329839202653175808 * t + 2579973563487374233717042 = 77402884402 + 38654705664 * (617673396283947 * t + 66744100599635) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 9266965418109841015258727218) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 2579973563487374233717042) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (1812900 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r124951153_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 79838788689003023484473557810) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 79838788689003023484473557810) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 962562556532154507673533, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 79838788689003023484473557810 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 962562556532154507673533))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 962562556532154507673533)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 962562556532154507673533))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 8586577865207139259) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 22227552911327924942161714) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_30052,
      Row314JointInterior.PathData.b41472_30052Path,
      Row314JointInterior.b41472_30052[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 22227552911327924942161714) % 38654705664 = 66665465650 % 38654705664
    have h : 23875983329839202653175808 * t + 22227552911327924942161714 = 66665465650 + 38654705664 * (617673396283947 * t + 575028383466101) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 79838788689003023484473557810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 22227552911327924942161714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (15618894 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r24287857_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 15518969203553364705100415794) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 15518969203553364705100415794) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 187101769911667687899069, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 15518969203553364705100415794 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 187101769911667687899069))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 187101769911667687899069)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 187101769911667687899069))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 1669048837566057403) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 4320565413948522952279858) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_19684,
      Row314JointInterior.PathData.b41472_19684Path,
      Row314JointInterior.b41472_19684[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 4320565413948522952279858) % 38654705664 = 57001789234 % 38654705664
    have h : 23875983329839202653175808 * t + 4320565413948522952279858 = 57001789234 + 38654705664 * (617673396283947 * t + 111773336253141) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 15518969203553364705100415794) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 4320565413948522952279858) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (3035982 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r115166497_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 73586784903559499794631869234) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 73586784903559499794631869234) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 887186353486201531088829, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 73586784903559499794631869234 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 887186353486201531088829))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 887186353486201531088829)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 887186353486201531088829))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 7914181424845376443) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 20486961060866776223598898) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_10468,
      Row314JointInterior.PathData.b41472_10468Path,
      Row314JointInterior.b41472_10468[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 20486961060866776223598898) % 38654705664 = 87066560818 % 38654705664
    have h : 23875983329839202653175808 * t + 20486961060866776223598898 = 87066560818 + 38654705664 * (617673396283947 * t + 529999147812595) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 73586784903559499794631869234) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 20486961060866776223598898) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (14395812 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r91396721_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 58398848860519803891349177138) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 58398848860519803891349177138) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 704075627658658901082045, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 58398848860519803891349177138 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 704075627658658901082045))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 704075627658658901082045)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 704075627658658901082045))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 6280734855993445307) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 16258557078868124278867762) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_40420,
      Row314JointInterior.PathData.b41472_40420Path,
      Row314JointInterior.b41472_40420[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 16258557078868124278867762) % 38654705664 = 76329142066 % 38654705664
    have h : 23875983329839202653175808 * t + 16258557078868124278867762 = 76329142066 + 38654705664 * (617673396283947 * t + 420610034395114) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 58398848860519803891349177138) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 16258557078868124278867762) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (11424590 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r42050457_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 26868560077194618305960985394) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 26868560077194618305960985394) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 323936150622041598017469, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 26868560077194618305960985394 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 323936150622041598017469))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 323936150622041598017469)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 323936150622041598017469))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 2889685415036931003) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 7480353228972495203153458) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23218,
      Row314JointInterior.PathData.b41472_23218Path,
      Row314JointInterior.b41472_23218[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 7480353228972495203153458) % 77309411328 = 120591431218 % 77309411328
    have h : 47751966659678405306351616 * t + 7480353228972495203153458 = 120591431218 + 77309411328 * (617673396283947 * t + 96758636503330) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 26868560077194618305960985394) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 7480353228972495203153458) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (5256307 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r6889889_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 4402363592173129062364726066) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 4402363592173129062364726066) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 53076335746686066048957, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 4402363592173129062364726066 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 53076335746686066048957))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 53076335746686066048957)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 53076335746686066048957))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 473469580336384955) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 1225641962844687452207410) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 1225641962844687452207410) % 77309411328 = 183584291122 % 77309411328
    have h : 47751966659678405306351616 * t + 1225641962844687452207410 = 183584291122 + 77309411328 * (617673396283947 * t + 15853722616571) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 4402363592173129062364726066) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 1225641962844687452207410) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (861236 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r76617937_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 48955797054482659528680391474) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 48955797054482659528680391474) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 590227105691582990073789, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 48955797054482659528680391474 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 590227105691582990073789))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 590227105691582990073789)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 590227105691582990073789))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 5265144552719076283) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 13629560107474789929298738) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_41138,
      Row314JointInterior.PathData.b41472_41138Path,
      Row314JointInterior.b41472_41138[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 13629560107474789929298738) % 77309411328 = 153996733234 % 77309411328
    have h : 47751966659678405306351616 * t + 13629560107474789929298738 = 153996733234 + 77309411328 * (617673396283947 * t + 176298847363468) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 48955797054482659528680391474) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 13629560107474789929298738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (9577242 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r148008441_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 94571473400459566611948094258) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 94571473400459566611948094258) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1140184623365880191598525, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 94571473400459566611948094258 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1140184623365880191598525))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1140184623365880191598525)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1140184623365880191598525))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 10171062631518391227) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 26329212447088368519813682) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_46258,
      Row314JointInterior.PathData.b124416_46258Path,
      Row314JointInterior.b124416_46258[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 26329212447088368519813682) % 77309411328 = 183362722354 % 77309411328
    have h : 47751966659678405306351616 * t + 26329212447088368519813682 = 183362722354 + 77309411328 * (617673396283947 * t + 340569304497501) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 94571473400459566611948094258) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 26329212447088368519813682) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (18501055 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r156780049_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 100176180037098268672194757426) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 100176180037098268672194757426) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1207756800215787382718397, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 100176180037098268672194757426 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1207756800215787382718397))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1207756800215787382718397)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1207756800215787382718397))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 10773842943411702715) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 27889593251507023175525170) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 27889593251507023175525170) % 77309411328 = 158547354418 % 77309411328
    have h : 47751966659678405306351616 * t + 27889593251507023175525170 = 158547354418 + 77309411328 * (617673396283947 * t + 360752885999609) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 100176180037098268672194757426) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 27889593251507023175525170) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (19597506 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r243458225_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 155560067264951755238126895922) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 155560067264951755238126895922) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1875483064054684549070781, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 155560067264951755238126895922 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1875483064054684549070781))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1875483064054684549070781)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1875483064054684549070781))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 16730321842562616251) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 43308768617348921939238706) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_33970,
      Row314JointInterior.PathData.b124416_33970Path,
      Row314JointInterior.b124416_33970[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 43308768617348921939238706) % 77309411328 = 98417811250 % 77309411328
    have h : 47751966659678405306351616 * t + 43308768617348921939238706 = 98417811250 + 77309411328 * (617673396283947 * t + 560200470724102) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 155560067264951755238126895922) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 43308768617348921939238706) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (30432278 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r191471089_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 122342366911830778232596841266) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 122342366911830778232596841266) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1474999601078206720589757, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 122342366911830778232596841266 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1474999601078206720589757))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1474999601078206720589757)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1474999601078206720589757))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 13157793059639348155) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 34060780210764633115170610) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 34060780210764633115170610) % 77309411328 = 175090931506 % 77309411328
    have h : 47751966659678405306351616 * t + 34060780210764633115170610 = 175090931506 + 77309411328 * (617673396283947 * t + 440577409990293) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 122342366911830778232596841266) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 34060780210764633115170610) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (23933886 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r226112705_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 144476973827585500457925854002) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 144476973827585500457925854002) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1741861663623474880135101, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 144476973827585500457925854002 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1741861663623474880135101))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1741861663623474880135101)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1741861663623474880135101))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 15538346784448793531) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 40223175137720116969415986) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20658,
      Row314JointInterior.PathData.b124416_20658Path,
      Row314JointInterior.b124416_20658[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 40223175137720116969415986) % 77309411328 = 167455434034 % 77309411328
    have h : 47751966659678405306351616 * t + 40223175137720116969415986 = 167455434034 + 77309411328 * (617673396283947 * t + 520288208728759) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 144476973827585500457925854002) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 40223175137720116969415986) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (28264088 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r113490385_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 72515816382149312724301759282) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 72515816382149312724301759282) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 874274406613489977868221, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 72515816382149312724301759282 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 874274406613489977868221))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 874274406613489977868221)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 874274406613489977868221))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 7798999885254446011) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 20188797600888199879068466) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_31410,
      Row314JointInterior.PathData.b124416_31410Path,
      Row314JointInterior.b124416_31410[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 20188797600888199879068466) % 77309411328 = 174136494898 % 77309411328
    have h : 47751966659678405306351616 * t + 20188797600888199879068466 = 174136494898 + 77309411328 * (617673396283947 * t + 261142818889581) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 72515816382149312724301759282) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 20188797600888199879068466) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (14186298 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r225804465_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 144280020797573498835982598962) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 144280020797573498835982598962) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1739487133458399629098941, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 144280020797573498835982598962 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1739487133458399629098941))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1739487133458399629098941)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1739487133458399629098941))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 15517164692939688891) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 40168342343190994588311346) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_34660,
      Row314JointInterior.PathData.b41472_34660Path,
      Row314JointInterior.b41472_34660[14]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 40168342343190994588311346) % 77309411328 = 219230281522 % 77309411328
    have h : 47751966659678405306351616 * t + 40168342343190994588311346 = 219230281522 + 77309411328 * (617673396283947 * t + 519578944570783) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 144280020797573498835982598962) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 40168342343190994588311346) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (28225558 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r23293337_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 14883510705605220878682669874) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 14883510705605220878682669874) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 179440474363488870547389, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 14883510705605220878682669874 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 179440474363488870547389))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 179440474363488870547389)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 179440474363488870547389))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 1600705943562570683) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 4143650312679697392793138) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 4143650312679697392793138) % 231928233984 = 601678870066 % 231928233984
    have h : 47751966659678405306351616 * t + 4143650312679697392793138 = 601678870066 + 231928233984 * (205891132094649 * t + 17866088321808) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 14883510705605220878682669874) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 4143650312679697392793138) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (2911667 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u28_r96505777_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 61663331275848758467649848114) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 61663331275848758467649848114) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 743433295667543866556349, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 61663331275848758467649848114 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 743433295667543866556349))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 743433295667543866556349)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 743433295667543866556349))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 6631826510928366523) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 17167406734609688890588978) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 17167406734609688890588978) % 695784701952 = 1967478423346 % 695784701952
    have h : 47751966659678405306351616 * t + 17167406734609688890588978 = 1967478423346 + 695784701952 * (68630377364883 * t + 24673446665966) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 61663331275848758467649848114) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 17167406734609688890588978) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (12063222 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_direct3_r198191633_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 126636525697611265607178371890) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 126636525697611265607178371890) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1526771384278685204561853, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 126636525697611265607178371890 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1526771384278685204561853))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1526771384278685204561853)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1526771384278685204561853))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 13619625326700612539) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 35256297367123075379634994) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 47751966659678405306351616 * t + 35256297367123075379634994 = 132185465650 + 77309411328 * (617673396283947 * t + 456041467157748) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate3 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 126636525697611265607178371890) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 35256297367123075379634994) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (24773954 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_direct12_r146221585_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 93429743892948779010796274482) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 93429743892948779010796274482) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1126419558894540642009021, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 93429743892948779010796274482 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1126419558894540642009021))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1126419558894540642009021)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1126419558894540642009021))
          = 21625767442 + 16529940864 * (18446744073709551616 * t + 10048270822195809211) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 26011348743801548180431666) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 47751966659678405306351616 * t + 26011348743801548180431666 = 136054711090 + 77309411328 * (617673396283947 * t + 336457726129142) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate12 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 93429743892948779010796274482) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 26011348743801548180431666) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (18277698 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest2B2
