import Collatz.Community.Ledger.Row314FloorAtomsRest1
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 1 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest1B1
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class1_u25_r25185668_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (7146646609494406531041460224 * t + 5364211601261842283128144690) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (7146646609494406531041460224 * t + 5364211601261842283128144690) := by
    refine Or.inr (Or.inl ⟨86162309624498535530496 * t + 64672690022929232773053, ?_, ?_⟩)
    · show 7146646609494406531041460224 * t + 5364211601261842283128144690 = Row314StratifiedPrice.parent (127 + 288 * (86162309624498535530496 * t + 64672690022929232773053))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (86162309624498535530496 * t + 64672690022929232773053)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (86162309624498535530496 * t + 64672690022929232773053))
          = 6230707858 + 5509980288 * (2305843009213693952 * t + 1730745970324068960) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1989665277486600221097984 * t + 1493425678827086959679794) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (1989665277486600221097984 * t + 1493425678827086959679794) % 9663676416 = 21848725810 % 9663676416
    have h : 1989665277486600221097984 * t + 1493425678827086959679794 = 21848725810 + 9663676416 * (205891132094649 * t + 154540116466899) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (7146646609494406531041460224 * t + 5364211601261842283128144690) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1989665277486600221097984 * t + 1493425678827086959679794) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (3148208 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u25_r19475204_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (7146646609494406531041460224 * t + 4147958911177865695568053042) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (7146646609494406531041460224 * t + 4147958911177865695568053042) := by
    refine Or.inr (Or.inl ⟨86162309624498535530496 * t + 50009149681446104547261, ?_, ?_⟩)
    · show 7146646609494406531041460224 * t + 4147958911177865695568053042 = Row314StratifiedPrice.parent (127 + 288 * (86162309624498535530496 * t + 50009149681446104547261))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (86162309624498535530496 * t + 50009149681446104547261)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (86162309624498535530496 * t + 50009149681446104547261))
          = 6230707858 + 5509980288 * (2305843009213693952 * t + 1338325872324303456) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1989665277486600221097984 * t + 1154814316276314500024626) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_23730,
      Row314JointInterior.PathData.b124416_23730Path,
      Row314JointInterior.b124416_23730[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (1989665277486600221097984 * t + 1154814316276314500024626) % 9663676416 = 11506862386 % 9663676416
    have h : 1989665277486600221097984 * t + 1154814316276314500024626 = 11506862386 + 9663676416 * (205891132094649 * t + 119500515804140) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (7146646609494406531041460224 * t + 4147958911177865695568053042) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1989665277486600221097984 * t + 1154814316276314500024626) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (2434400 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u25_r32164_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (7146646609494406531041460224 * t + 6850639869201434486227762) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (7146646609494406531041460224 * t + 6850639869201434486227762) := by
    refine Or.inr (Or.inl ⟨86162309624498535530496 * t + 82593555521815134141, ?_, ?_⟩)
    · show 7146646609494406531041460224 * t + 6850639869201434486227762 = Row314StratifiedPrice.parent (127 + 288 * (86162309624498535530496 * t + 82593555521815134141))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (86162309624498535530496 * t + 82593555521815134141)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (86162309624498535530496 * t + 82593555521815134141))
          = 6230707858 + 5509980288 * (2305843009213693952 * t + 2210337367186016) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1989665277486600221097984 * t + 1907255391389743652146) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103602,
      Row314JointInterior.PathData.b124416_103602Path,
      Row314JointInterior.b124416_103602[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (1989665277486600221097984 * t + 1907255391389743652146) % 260919263232 = 739108265266 % 260919263232
    have h : 1989665277486600221097984 * t + 1907255391389743652146 = 739108265266 + 260919263232 * (7625597484987 * t + 7309753090) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (7146646609494406531041460224 * t + 6850639869201434486227762) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1989665277486600221097984 * t + 1907255391389743652146) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (4020 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_direct5_r11234772_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (7146646609494406531041460224 * t + 2392856771062091678013440818) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (7146646609494406531041460224 * t + 2392856771062091678013440818) := by
    refine Or.inr (Or.inl ⟨86162309624498535530496 * t + 28849064080127455608765, ?_, ?_⟩)
    · show 7146646609494406531041460224 * t + 2392856771062091678013440818 = Row314StratifiedPrice.parent (127 + 288 * (86162309624498535530496 * t + 28849064080127455608765))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (86162309624498535530496 * t + 28849064080127455608765)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (86162309624498535530496 * t + 28849064080127455608765))
          = 6230707858 + 5509980288 * (2305843009213693952 * t + 772047697205713504) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1989665277486600221097984 * t + 666184336728770377294642) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 1989665277486600221097984 * t + 666184336728770377294642 = 14296163122 + 9663676416 * (205891132094649 * t + 68936945738970) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate5 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (7146646609494406531041460224 * t + 2392856771062091678013440818) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1989665277486600221097984 * t + 666184336728770377294642) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (1404346 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u26_r48221780_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 10270596299436241784887034674) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 10270596299436241784887034674) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 123825669119360553926589, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 10270596299436241784887034674 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 123825669119360553926589))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 123825669119360553926589)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 123825669119360553926589))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 3313775532995959392) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 2859389858303956101509938) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[21]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3979330554973200442195968 * t + 2859389858303956101509938) % 19327352832 = 43697451826 % 19327352832
    have h : 3979330554973200442195968 * t + 2859389858303956101509938 = 43697451826 + 19327352832 * (205891132094649 * t + 147945240259166) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 10270596299436241784887034674) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 2859389858303956101509938) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (6027722 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u26_r6315700_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 1345160024752725770002744114) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 1345160024752725770002744114) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 16217689341636836540349, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 1345160024752725770002744114 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 16217689341636836540349))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 16217689341636836540349)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 16217689341636836540349))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 434011643339004512) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 374499865483464674524978) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3979330554973200442195968 * t + 374499865483464674524978) % 19327352832 = 50139905842 % 19327352832
    have h : 3979330554973200442195968 * t + 374499865483464674524978 = 50139905842 + 19327352832 * (205891132094649 * t + 19376676606398) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 1345160024752725770002744114) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 374499865483464674524978) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (789462 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u26_r2138116_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 455390335625576163847160626) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 455390335625576163847160626) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 5490334872029033611197, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 455390335625576163847160626 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 5490334872029033611197))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 5490334872029033611197)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 5490334872029033611197))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 146930256838318688) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 126783145719482935896370) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3979330554973200442195968 * t + 126783145719482935896370) % 19327352832 = 19576613170 % 19327352832
    have h : 3979330554973200442195968 * t + 126783145719482935896370 = 19576613170 + 19327352832 * (205891132094649 * t + 6559778093850) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 455390335625576163847160626) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 126783145719482935896370) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (267264 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u26_r48285140_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 10284091134609656897317094194) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 10284091134609656897317094194) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 123988367267188185972669, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 10284091134609656897317094194 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 123988367267188185972669))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 123988367267188185972669)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 123988367267188185972669))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 3318129599041952352) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 2863146893797256986174258) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_7858,
      Row314JointInterior.PathData.b41472_7858Path,
      Row314JointInterior.b41472_7858[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3979330554973200442195968 * t + 2863146893797256986174258) % 19327352832 = 22989579058 % 19327352832
    have h : 3979330554973200442195968 * t + 2863146893797256986174258 = 22989579058 + 19327352832 * (205891132094649 * t + 148139629812975) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 10284091134609656897317094194) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 2863146893797256986174258) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (6035642 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u26_r46121548_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 9823274887410800364287148850) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 9823274887410800364287148850) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 118432615830087774453693, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 9823274887410800364287148850 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 118432615830087774453693))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 118432615830087774453693)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 118432615830087774453693))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 3169448688931756640) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 2734853144791230350242354) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3979330554973200442195968 * t + 2734853144791230350242354) % 57982058496 = 163956535858 % 57982058496
    have h : 3979330554973200442195968 * t + 2734853144791230350242354 = 163956535858 + 57982058496 * (68630377364883 * t + 47167230963001) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 9823274887410800364287148850) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 2734853144791230350242354) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (5765193 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u26_r54643916_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 11638425636261611678844306226) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 11638425636261611678844306226) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 140316667103848520433597, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 11638425636261611678844306226 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 140316667103848520433597))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 140316667103848520433597)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 140316667103848520433597))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 3755101358443387488) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 3240200983537626717585970) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3979330554973200442195968 * t + 3240200983537626717585970) % 173946175488 = 356731552306 % 173946175488
    have h : 3979330554973200442195968 * t + 3240200983537626717585970 = 356731552306 + 173946175488 * (22876792454961 * t + 18627606927528) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 11638425636261611678844306226) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 3240200983537626717585970) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (6830489 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u26_r37076276_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 7896752558832724909102973746) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 7896752558832724909102973746) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 95205832354754110111677, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 7896752558832724909102973746 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 95205832354754110111677))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 95205832354754110111677)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 95205832354754110111677))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 2547862330156964448) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 2198498852642229724778290) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_65202,
      Row314JointInterior.PathData.b124416_65202Path,
      Row314JointInterior.b124416_65202[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3979330554973200442195968 * t + 2198498852642229724778290) % 173946175488 = 439051751218 % 173946175488
    have h : 3979330554973200442195968 * t + 2198498852642229724778290 = 439051751218 + 173946175488 * (22876792454961 * t + 12638960566244) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 7896752558832724909102973746) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 2198498852642229724778290) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (4634534 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_direct0_r25832244_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 5501923667977215542827926322) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 5501923667977215542827926322) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 66332991753197525352381, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 5501923667977215542827926322 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 66332991753197525352381))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 66332991753197525352381)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 66332991753197525352381))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 1775178334714124896) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 1531765467039153133965106) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 3979330554973200442195968 * t + 1531765467039153133965106 = 31129325362 + 19327352832 * (205891132094649 * t + 79253764359442) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate0 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 5501923667977215542827926322) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 1531765467039153133965106) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (3229030 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_direct7_r48259924_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (14293293218988813062082920448 * t + 10278720462833570478834828082) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (14293293218988813062082920448 * t + 10278720462833570478834828082) := by
    refine Or.inr (Or.inl ⟨172324619248997071060992 * t + 123923616691184057663421, ?_, ?_⟩)
    · show 14293293218988813062082920448 * t + 10278720462833570478834828082 = Row314StratifiedPrice.parent (127 + 288 * (172324619248997071060992 * t + 123923616691184057663421))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 123923616691184057663421)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (172324619248997071060992 * t + 123923616691184057663421))
          = 6230707858 + 5509980288 * (4611686018427387904 * t + 3316396768716577376) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3979330554973200442195968 * t + 2861651669570630169449266) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 3979330554973200442195968 * t + 2861651669570630169449266 = 83629495090 + 57982058496 * (68630377364883 * t + 49354088899206) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate7 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (14293293218988813062082920448 * t + 10278720462833570478834828082) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3979330554973200442195968 * t + 2861651669570630169449266) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (6032490 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r69235540_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 14746246987152522608407986994) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 14746246987152522608407986994) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 177785578066557226663869, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 14746246987152522608407986994 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 177785578066557226663869))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 177785578066557226663869)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 177785578066557226663869))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 4757830124451846752) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 4105435347061948496139058) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 4105435347061948496139058) % 38654705664 = 39153226546 % 38654705664
    have h : 7958661109946400884391936 * t + 4105435347061948496139058 = 39153226546 + 38654705664 * (205891132094649 * t + 106207906037308) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 14746246987152522608407986994) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 4105435347061948496139058) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (8654442 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r109789572_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 23383715065710003965292954418) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 23383715065710003965292954418) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 281921719059968219103165, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 23383715065710003965292954418 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 281921719059968219103165))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 281921719059968219103165)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 281921719059968219103165))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 7544681983026846304) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 6510153428192943797672242) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_9394,
      Row314JointInterior.PathData.b41472_9394Path,
      Row314JointInterior.b41472_9394[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 6510153428192943797672242) % 38654705664 = 47410813234 % 38654705664
    have h : 7958661109946400884391936 * t + 6510153428192943797672242 = 47410813234 + 38654705664 * (205891132094649 * t + 168418134774622) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 23383715065710003965292954418) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 6510153428192943797672242) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (13723696 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r35935196_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 7653717733711504636191163186) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 7653717733711504636191163186) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 92275724991699274645437, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 7653717733711504636191163186 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 92275724991699274645437))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 92275724991699274645437)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 92275724991699274645437))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 2469447909643049568) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 2130836635775187845473330) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 2130836635775187845473330) % 38654705664 = 103722607666 % 38654705664
    have h : 7958661109946400884391936 * t + 2130836635775187845473330 = 103722607666 + 38654705664 * (205891132094649 * t + 55124896158751) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 7653717733711504636191163186) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 2130836635775187845473330) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (4491899 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r70206132_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 14952970141518610373618156338) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 14952970141518610373618156338) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 180277900047244048678845, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 14952970141518610373618156338 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 180277900047244048678845))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 180277900047244048678845)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 180277900047244048678845))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 4824528698815994464) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 4162988197338367250054962) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_29874,
      Row314JointInterior.PathData.b41472_29874Path,
      Row314JointInterior.b41472_29874[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 4162988197338367250054962) % 38654705664 = 105154264882 % 38654705664
    have h : 7958661109946400884391936 * t + 4162988197338367250054962 = 105154264882 + 38654705664 * (205891132094649 * t + 107696802389970) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 14952970141518610373618156338) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 4162988197338367250054962) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (8775766 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r5864724_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 1249108149955281739963941682) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 1249108149955281739963941682) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 15059656514700059557821, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 1249108149955281739963941682 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 15059656514700059557821))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 15059656514700059557821)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 15059656514700059557821))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 403020808598510176) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 347758501237459943426866) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_17586,
      Row314JointInterior.PathData.b41472_17586Path,
      Row314JointInterior.b41472_17586[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 347758501237459943426866) % 38654705664 = 93701016370 % 38654705664
    have h : 7958661109946400884391936 * t + 347758501237459943426866 = 93701016370 + 38654705664 * (205891132094649 * t + 8996537297689) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 1249108149955281739963941682) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 347758501237459943426866) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (733090 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r48053052_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 10234659485213704141419561778) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 10234659485213704141419561778) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 123392403129987752476605, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 10234659485213704141419561778 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 123392403129987752476605))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 123392403129987752476605)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 123392403129987752476605))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 3302180633125247584) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 2849384853810369111806002) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20146,
      Row314JointInterior.PathData.b124416_20146Path,
      Row314JointInterior.b124416_20146[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 2849384853810369111806002) % 38654705664 = 44913938482 % 38654705664
    have h : 7958661109946400884391936 * t + 2849384853810369111806002 = 44913938482 + 38654705664 * (205891132094649 * t + 73713789947805) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 10234659485213704141419561778) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 2849384853810369111806002) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (6006631 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r78345932_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 16686639007436608040256389938) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 16686639007436608040256389938) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 201179579082713735053245, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 16686639007436608040256389938 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 201179579082713735053245))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 201179579082713735053245)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 201179579082713735053245))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 5383891495551687264) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 4645651036801286141952562) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_44722,
      Row314JointInterior.PathData.b124416_44722Path,
      Row314JointInterior.b124416_44722[7]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 4645651036801286141952562) % 38654705664 = 91204141618 % 38654705664
    have h : 7958661109946400884391936 * t + 4645651036801286141952562 = 91204141618 + 38654705664 * (205891132094649 * t + 120183324565521) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 16686639007436608040256389938) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 4645651036801286141952562) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (9793241 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r35080980_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 7471781115616587280137569074) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 7471781115616587280137569074) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 90082237601473129824189, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 7471781115616587280137569074 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 90082237601473129824189))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 90082237601473129824189)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 90082237601473129824189))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 2410746633103530592) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 2080184491978699390700338) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 2080184491978699390700338) % 38654705664 = 87545465650 % 38654705664
    have h : 7958661109946400884391936 * t + 2080184491978699390700338 = 87545465650 + 38654705664 * (205891132094649 * t + 53814521576242) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 7471781115616587280137569074) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 2080184491978699390700338) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (4385122 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest1B1
