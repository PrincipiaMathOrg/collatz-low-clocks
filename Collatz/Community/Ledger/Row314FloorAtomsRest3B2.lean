import Collatz.Community.Ledger.Row314FloorAtomsRest3B1
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 3 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest3B2
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class3_u27_r107647290_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 68782312538082362572212519730) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 68782312538082362572212519730) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 829262062814457496289213, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 68782312538082362572212519730 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 829262062814457496289213))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 829262062814457496289213)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 829262062814457496289213))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 14794930936586397767) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 19149369828982701270704434) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_106674,
      Row314JointInterior.PathData.b124416_106674Path,
      Row314JointInterior.b124416_106674[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 19149369828982701270704434) % 38654705664 = 110451958066 % 38654705664
    have h : 23875983329839202653175808 * t + 19149369828982701270704434 = 110451958066 + 38654705664 * (617673396283947 * t + 495395566983112) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 68782312538082362572212519730) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 19149369828982701270704434) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (13455911 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r111996026_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 71560980887168373101031047986) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 71560980887168373101031047986) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 862762597501547708104637, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 71560980887168373101031047986 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 862762597501547708104637))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 862762597501547708104637)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 862762597501547708104637))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 15392616661352409159) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 19922966206965434034510130) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_8370,
      Row314JointInterior.PathData.b124416_8370Path,
      Row314JointInterior.b124416_8370[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 19922966206965434034510130) % 38654705664 = 41255262514 % 38654705664
    have h : 23875983329839202653175808 * t + 19922966206965434034510130 = 41255262514 + 38654705664 * (617673396283947 * t + 515408560606894) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 71560980887168373101031047986) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 19922966206965434034510130) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (13999503 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r23211770_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 14831392785165923467546837810) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 14831392785165923467546837810) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 178812123663748112793533, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 14831392785165923467546837810 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 178812123663748112793533))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 178812123663748112793533)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 178812123663748112793533))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 3190201431922272327) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 4129140400227175082641714) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_100,
      Row314JointInterior.PathData.b41472_100Path,
      Row314JointInterior.b41472_100[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 4129140400227175082641714) % 38654705664 = 77402884402 % 38654705664
    have h : 23875983329839202653175808 * t + 4129140400227175082641714 = 77402884402 + 38654705664 * (617673396283947 * t + 106821157458008) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 14831392785165923467546837810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 4129140400227175082641714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (2901471 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r133659722_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 85403216056059105936761668402) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 85403216056059105936761668402) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 1029649113330187909152701, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 85403216056059105936761668402 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 1029649113330187909152701))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 1029649113330187909152701)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 1029649113330187909152701))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 18370052367927961671) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 23776719748067725791086386) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_30052,
      Row314JointInterior.PathData.b41472_30052Path,
      Row314JointInterior.b41472_30052[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 23776719748067725791086386) % 38654705664 = 66665465650 % 38654705664
    have h : 23875983329839202653175808 * t + 23776719748067725791086386 = 66665465650 + 38654705664 * (617673396283947 * t + 615105440324474) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 85403216056059105936761668402) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 23776719748067725791086386) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (16707465 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r32996426_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 21083396570609447157388526386) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 21083396570609447157388526386) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 254188326709701089378237, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 21083396570609447157388526386 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 254188326709701089378237))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 254188326709701089378237)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 254188326709701089378237))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 4534994312645797959) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 5869732250688323801204530) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_19684,
      Row314JointInterior.PathData.b41472_19684Path,
      Row314JointInterior.b41472_19684[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 5869732250688323801204530) % 38654705664 = 57001789234 % 38654705664
    have h : 23875983329839202653175808 * t + 5869732250688323801204530 = 57001789234 + 38654705664 * (617673396283947 * t + 151850393111514) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 21083396570609447157388526386) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 5869732250688323801204530) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (4124553 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r123875066_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 79151212270615582246919979826) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 79151212270615582246919979826) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 954272910284234932567997, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 79151212270615582246919979826 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 954272910284234932567997))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 954272910284234932567997)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 954272910284234932567997))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 17025259487204436039) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 22036127897606577072523570) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_10468,
      Row314JointInterior.PathData.b41472_10468Path,
      Row314JointInterior.b41472_10468[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 22036127897606577072523570) % 38654705664 = 87066560818 % 38654705664
    have h : 23875983329839202653175808 * t + 22036127897606577072523570 = 87066560818 + 38654705664 * (617673396283947 * t + 570076204670968) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 79151212270615582246919979826) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 22036127897606577072523570) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (15484383 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r100105290_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 63963276227575886343637287730) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 63963276227575886343637287730) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 771162184456692302561213, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 63963276227575886343637287730 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 771162184456692302561213))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 771162184456692302561213)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 771162184456692302561213))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 13758366349500573767) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 17807723915607925127792434) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_40420,
      Row314JointInterior.PathData.b41472_40420Path,
      Row314JointInterior.b41472_40420[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 17807723915607925127792434) % 38654705664 = 76329142066 % 38654705664
    have h : 23875983329839202653175808 * t + 17807723915607925127792434 = 76329142066 + 38654705664 * (617673396283947 * t + 460687091253487) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 63963276227575886343637287730) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 17807723915607925127792434) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (12513161 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r184976754_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 118192746758183579130746618674) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 118192746758183579130746618674) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1424970422914057425862589, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 118192746758183579130746618674 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1424970422914057425862589))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1424970422914057425862589)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1424970422914057425862589))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 25423011541297096775) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 32905503395551498705253938) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23218,
      Row314JointInterior.PathData.b41472_23218Path,
      Row314JointInterior.b41472_23218[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 32905503395551498705253938) % 77309411328 = 120591431218 % 77309411328
    have h : 47751966659678405306351616 * t + 32905503395551498705253938 = 120591431218 + 77309411328 * (617673396283947 * t + 425633863074490) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 118192746758183579130746618674) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 32905503395551498705253938) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (23122094 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r149816186_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 95726550273162089887150359346) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 95726550273162089887150359346) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1154110608038701893894077, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 95726550273162089887150359346 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1154110608038701893894077))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1154110608038701893894077)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1154110608038701893894077))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 20590579871896004679) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 26650792129423690954307890) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 26650792129423690954307890) % 77309411328 = 183584291122 % 77309411328
    have h : 47751966659678405306351616 * t + 26650792129423690954307890 = 183584291122 + 77309411328 * (617673396283947 * t + 344728949187731) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 95726550273162089887150359346) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 26650792129423690954307890) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (18727023 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r219544234_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 140279983735471620353466024754) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 140279983735471620353466024754) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1691261377983598817918909, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 140279983735471620353466024754 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1691261377983598817918909))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1691261377983598817918909)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1691261377983598817918909))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 30173929816661387335) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 39054710274053793431399218) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_41138,
      Row314JointInterior.PathData.b41472_41138Path,
      Row314JointInterior.b41472_41138[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 39054710274053793431399218) % 77309411328 = 153996733234 % 77309411328
    have h : 47751966659678405306351616 * t + 39054710274053793431399218 = 153996733234 + 77309411328 * (617673396283947 * t + 505174073934628) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 140279983735471620353466024754) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 39054710274053793431399218) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (27443029 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r22499282_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 14376141453582770691738682162) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 14376141453582770691738682162) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 173323464669931166711741, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 14376141453582770691738682162 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 173323464669931166711741))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 173323464669931166711741)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 173323464669931166711741))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 3092277826840913991) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 4002395953988966715562546) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_46258,
      Row314JointInterior.PathData.b124416_46258Path,
      Row314JointInterior.b124416_46258[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 4002395953988966715562546) % 77309411328 = 183362722354 % 77309411328
    have h : 47751966659678405306351616 * t + 4002395953988966715562546 = 183362722354 + 77309411328 * (617673396283947 * t + 51771134784714) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 14376141453582770691738682162) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 4002395953988966715562546) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (2812410 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r31270890_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 19980848090221472751985345330) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 19980848090221472751985345330) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 240895641519838357831613, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 19980848090221472751985345330 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 240895641519838357831613))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 240895641519838357831613)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 240895641519838357831613))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 4297838450627536967) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 5562776758407621371274034) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 5562776758407621371274034) % 77309411328 = 158547354418 % 77309411328
    have h : 47751966659678405306351616 * t + 5562776758407621371274034 = 158547354418 + 77309411328 * (617673396283947 * t + 71954716286822) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 19980848090221472751985345330) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 5562776758407621371274034) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (3908861 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r117949066_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 75364735318074959317917483826) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 75364735318074959317917483826) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 908621905358735524183997, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 75364735318074959317917483826 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 908621905358735524183997))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 908621905358735524183997)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 908621905358735524183997))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 16210796248929364039) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 20981952124249520134987570) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_33970,
      Row314JointInterior.PathData.b124416_33970Path,
      Row314JointInterior.b124416_33970[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 20981952124249520134987570) % 77309411328 = 98417811250 % 77309411328
    have h : 47751966659678405306351616 * t + 20981952124249520134987570 = 98417811250 + 77309411328 * (617673396283947 * t + 271402301011315) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 75364735318074959317917483826) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 20981952124249520134987570) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (14743633 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r65961930_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 42147034964953982312387429170) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 42147034964953982312387429170) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 508138442382257695702973, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 42147034964953982312387429170 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 508138442382257695702973))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 508138442382257695702973)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 508138442382257695702973))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 9065738683082827847) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 11733963717665231310919474) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 11733963717665231310919474) % 77309411328 = 175090931506 % 77309411328
    have h : 47751966659678405306351616 * t + 11733963717665231310919474 = 175090931506 + 77309411328 * (617673396283947 * t + 151779240277506) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 42147034964953982312387429170) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 11733963717665231310919474) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (8245241 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r100603546_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 64281641880708704537716441906) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 64281641880708704537716441906) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 775000504927525855248317, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 64281641880708704537716441906 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 775000504927525855248317))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 775000504927525855248317)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 775000504927525855248317))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 13826846132701718599) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 17896358644620715165164850) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20658,
      Row314JointInterior.PathData.b124416_20658Path,
      Row314JointInterior.b124416_20658[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 17896358644620715165164850) % 77309411328 = 167455434034 % 77309411328
    have h : 47751966659678405306351616 * t + 17896358644620715165164850 = 167455434034 + 77309411328 * (617673396283947 * t + 231490039015972) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 64281641880708704537716441906) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 17896358644620715165164850) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (12575443 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r256416682_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 163840003063138273549087392562) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 163840003063138273549087392562) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1975308678905505805713341, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 163840003063138273549087392562 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1975308678905505805713341))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1975308678905505805713341)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1975308678905505805713341))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 35241640481732126791) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 45613947767467203381168946) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_31410,
      Row314JointInterior.PathData.b124416_31410Path,
      Row314JointInterior.b124416_31410[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 45613947767467203381168946) % 77309411328 = 174136494898 % 77309411328
    have h : 47751966659678405306351616 * t + 45613947767467203381168946 = 174136494898 + 77309411328 * (617673396283947 * t + 590018045460741) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 163840003063138273549087392562) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 45613947767467203381168946) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (32052085 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r100295306_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 64084688850696702915773186866) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 64084688850696702915773186866) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 772625974762450604212157, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 64084688850696702915773186866 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 772625974762450604212157))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 772625974762450604212157)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 772625974762450604212157))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 13784481949683509319) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 17841525850091592784060210) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_34660,
      Row314JointInterior.PathData.b41472_34660Path,
      Row314JointInterior.b41472_34660[14]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 17841525850091592784060210) % 77309411328 = 219230281522 % 77309411328
    have h : 47751966659678405306351616 * t + 17841525850091592784060210 = 219230281522 + 77309411328 * (617673396283947 * t + 230780774857996) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 64084688850696702915773186866) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 17841525850091592784060210) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (12536913 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r166219634_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 106207697386594181703468303154) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 106207697386594181703468303154) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1280474746655504698392509, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 106207697386594181703468303154 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1280474746655504698392509))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1280474746655504698392509)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1280474746655504698392509))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 22845052598348376135) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 29568800479258700894893618) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 29568800479258700894893618) % 231928233984 = 601678870066 % 231928233984
    have h : 47751966659678405306351616 * t + 29568800479258700894893618 = 601678870066 + 231928233984 * (205891132094649 * t + 127491163845528) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 106207697386594181703468303154) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 29568800479258700894893618) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (20777454 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u28_r239432074_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 152987517956837719292435481394) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 152987517956837719292435481394) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 1844467567959559694401469, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 152987517956837719292435481394 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 1844467567959559694401469))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1844467567959559694401469)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 1844467567959559694401469))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 32907293733079967815) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 42592556901188692392689458) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (47751966659678405306351616 * t + 42592556901188692392689458) % 695784701952 = 1967478423346 % 695784701952
    have h : 47751966659678405306351616 * t + 42592556901188692392689458 = 1967478423346 + 695784701952 * (68630377364883 * t + 61215138507206) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 152987517956837719292435481394) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 42592556901188692392689458) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (29929009 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_direct3_r72682474_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 46441193750734469686968959794) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 46441193750734469686968959794) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 559910225582736179675069, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 46441193750734469686968959794 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 559910225582736179675069))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 559910225582736179675069)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 559910225582736179675069))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 9989403217205356615) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 12929480874023673575383858) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 47751966659678405306351616 * t + 12929480874023673575383858 = 132185465650 + 77309411328 * (617673396283947 * t + 167243297444961) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate3 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 46441193750734469686968959794) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 12929480874023673575383858) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (9085309 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_direct12_r20712426_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (171519518627865756744995045376 * t + 13234411946071983090586862386) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (171519518627865756744995045376 * t + 13234411946071983090586862386) := by
    refine Or.inr (Or.inl ⟨2067895430987964852731904 * t + 159558400198591617122237, ?_, ?_⟩)
    · show 171519518627865756744995045376 * t + 13234411946071983090586862386 = Row314StratifiedPrice.parent (127 + 288 * (2067895430987964852731904 * t + 159558400198591617122237))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 159558400198591617122237)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (2067895430987964852731904 * t + 159558400198591617122237))
          = 15176431954 + 8264970432 * (36893488147419103232 * t + 2846694208195749959) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (47751966659678405306351616 * t + 3684532250702146376180530) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 47751966659678405306351616 * t + 3684532250702146376180530 = 136054711090 + 77309411328 * (617673396283947 * t + 47659556416355) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate12 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (171519518627865756744995045376 * t + 13234411946071983090586862386) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (47751966659678405306351616 * t + 3684532250702146376180530) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (2589053 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest3B2
