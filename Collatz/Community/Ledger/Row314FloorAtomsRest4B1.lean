import Collatz.Community.Ledger.Row314FloorAtomsRest4
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 4 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest4B1
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class4_u25_r24655159_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (192959458456348976338119426048 * t + 141782944392518508708776100658) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (192959458456348976338119426048 * t + 141782944392518508708776100658) := by
    refine Or.inr (Or.inl ⟨2326382359861460459323392 * t + 1709381563374306866184125, ?_, ?_⟩)
    · show 192959458456348976338119426048 * t + 141782944392518508708776100658 = Row314StratifiedPrice.parent (127 + 288 * (2326382359861460459323392 * t + 1709381563374306866184125))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2326382359861460459323392 * t + 1709381563374306866184125)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (2326382359861460459323392 * t + 1709381563374306866184125))
          = 492454744210 + 297538935552 * (1152921504606846976 * t + 847144819353802730) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (53720962492138205969645568 * t + 39473142693642285831756082) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (53720962492138205969645568 * t + 39473142693642285831756082) % 9663676416 = 21848725810 % 9663676416
    have h : 53720962492138205969645568 * t + 39473142693642285831756082 = 21848725810 + 9663676416 * (5559060566555523 * t + 4084692097956342) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (192959458456348976338119426048 * t + 141782944392518508708776100658) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (53720962492138205969645568 * t + 39473142693642285831756082) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (3081894 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u25_r2074039_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (192959458456348976338119426048 * t + 11927052731535214562469724978) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (192959458456348976338119426048 * t + 11927052731535214562469724978) := by
    refine Or.inr (Or.inl ⟨2326382359861460459323392 * t + 143796449791850098409405, ?_, ?_⟩)
    · show 192959458456348976338119426048 * t + 11927052731535214562469724978 = Row314StratifiedPrice.parent (127 + 288 * (2326382359861460459323392 * t + 143796449791850098409405))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2326382359861460459323392 * t + 143796449791850098409405)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (2326382359861460459323392 * t + 143796449791850098409405))
          = 492454744210 + 297538935552 * (1152921504606846976 * t + 71263444097390570) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (53720962492138205969645568 * t + 3320556336332709392337202) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_23730,
      Row314JointInterior.PathData.b124416_23730Path,
      Row314JointInterior.b124416_23730[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (53720962492138205969645568 * t + 3320556336332709392337202) % 9663676416 = 11506862386 % 9663676416
    have h : 53720962492138205969645568 * t + 3320556336332709392337202 = 11506862386 + 9663676416 * (5559060566555523 * t + 343612119589901) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (192959458456348976338119426048 * t + 11927052731535214562469724978) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (53720962492138205969645568 * t + 3320556336332709392337202) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (259254 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u25_r22480791_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (192959458456348976338119426048 * t + 129278936821631461329092723506) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (192959458456348976338119426048 * t + 129278936821631461329092723506) := by
    refine Or.inr (Or.inl ⟨2326382359861460459323392 * t + 1558629157282400913014717, ?_, ?_⟩)
    · show 192959458456348976338119426048 * t + 129278936821631461329092723506 = Row314StratifiedPrice.parent (127 + 288 * (2326382359861460459323392 * t + 1558629157282400913014717))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2326382359861460459323392 * t + 1558629157282400913014717)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (2326382359861460459323392 * t + 1558629157282400913014717))
          = 492454744210 + 297538935552 * (1152921504606846976 * t + 772434103758051306) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (53720962492138205969645568 * t + 35991958992719988394630450) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103602,
      Row314JointInterior.PathData.b124416_103602Path,
      Row314JointInterior.b124416_103602[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (53720962492138205969645568 * t + 35991958992719988394630450) % 260919263232 = 739108265266 % 260919263232
    have h : 53720962492138205969645568 * t + 35991958992719988394630450 = 739108265266 + 260919263232 * (205891132094649 * t + 137942896767712) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (192959458456348976338119426048 * t + 129278936821631461329092723506) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (53720962492138205969645568 * t + 35991958992719988394630450) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (2810098 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_direct5_r10468135_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (192959458456348976338119426048 * t + 60198476857880286262205334322) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (192959458456348976338119426048 * t + 60198476857880286262205334322) := by
    refine Or.inr (Or.inl ⟨2326382359861460459323392 * t + 725772531562021198184381, ?_, ?_⟩)
    · show 192959458456348976338119426048 * t + 60198476857880286262205334322 = Row314StratifiedPrice.parent (127 + 288 * (2326382359861460459323392 * t + 725772531562021198184381))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (2326382359861460459323392 * t + 725772531562021198184381)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (2326382359861460459323392 * t + 725772531562021198184381))
          = 492454744210 + 297538935552 * (1152921504606846976 * t + 359682386493265898) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (53720962492138205969645568 * t + 16759583299191366817293106) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 53720962492138205969645568 * t + 16759583299191366817293106 = 14296163122 + 9663676416 * (5559060566555523 * t + 1734286474187274) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate5 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (192959458456348976338119426048 * t + 60198476857880286262205334322) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (53720962492138205969645568 * t + 16759583299191366817293106) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (1308516 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u26_r36693159_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 211009148576142566989908132658) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 211009148576142566989908132658) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 2543995329091225007112125, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 211009148576142566989908132658 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 2543995329091225007112125))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 2543995329091225007112125)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 2543995329091225007112125))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 1260767349827786730) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 58746094370498556963468082) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[21]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (107441924984276411939291136 * t + 58746094370498556963468082) % 19327352832 = 43697451826 % 19327352832
    have h : 107441924984276411939291136 * t + 58746094370498556963468082 = 43697451826 + 19327352832 * (5559060566555523 * t + 3039531325429808) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 211009148576142566989908132658) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 58746094370498556963468082) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (4586644 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u26_r30170055_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 173497125863481424850858001202) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 173497125863481424850858001202) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 2091738110815507147603901, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 173497125863481424850858001202 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 2091738110815507147603901))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 2091738110815507147603901)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 2091738110815507147603901))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 1036635203040532458) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 48302543267731664652091186) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (107441924984276411939291136 * t + 48302543267731664652091186) % 19327352832 = 50139905842 % 19327352832
    have h : 107441924984276411939291136 * t + 48302543267731664652091186 = 50139905842 + 19327352832 * (5559060566555523 * t + 2499180497587742) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 173497125863481424850858001202) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 48302543267731664652091186) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (3771256 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u26_r52384951_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 301246995145253592803448701746) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 301246995145253592803448701746) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 3631932329586872984223677, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 301246995145253592803448701746 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 3631932329586872984223677))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 3631932329586872984223677)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 3631932329586872984223677))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 1799933217472862186) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 83868801542726486893226290) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (107441924984276411939291136 * t + 83868801542726486893226290) % 19327352832 = 19576613170 % 19327352832
    have h : 107441924984276411939291136 * t + 83868801542726486893226290 = 19576613170 + 19327352832 * (5559060566555523 * t + 4339383787927035) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 301246995145253592803448701746) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 83868801542726486893226290) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (6548118 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u26_r59065127_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 339662282382215299661084476210) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 339662282382215299661084476210) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 4095079600480026278707133, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 339662282382215299661084476210 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 4095079600480026278707133))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 4095079600480026278707133)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 4095079600480026278707133))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 2029462317085054954) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 94563826400750661827896114) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_7858,
      Row314JointInterior.PathData.b41472_7858Path,
      Row314JointInterior.b41472_7858[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (107441924984276411939291136 * t + 94563826400750661827896114) % 19327352832 = 22989579058 % 19327352832
    have h : 107441924984276411939291136 * t + 94563826400750661827896114 = 22989579058 + 19327352832 * (5559060566555523 * t + 4892745903835458) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 339662282382215299661084476210) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 94563826400750661827896114) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (7383140 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u26_r54013967_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 310614879697038817003888689970) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 310614879697038817003888689970) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 3744874610544931725066173, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 310614879697038817003888689970 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 3744874610544931725066173))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 3744874610544931725066173)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 3744874610544931725066173))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 1855905781030148074) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 86476871541798234307572274) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (107441924984276411939291136 * t + 86476871541798234307572274) % 57982058496 = 163956535858 % 57982058496
    have h : 107441924984276411939291136 * t + 86476871541798234307572274 = 163956535858 + 57982058496 * (1853020188851841 * t + 1491441900907396) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 310614879697038817003888689970) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 86476871541798234307572274) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (6751745 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u26_r22017935_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 126617218599035058511367881522) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 126617218599035058511367881522) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 1526538611581730547253181, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 126617218599035058511367881522 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 1526538611581730547253181))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 1526538611581730547253181)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 1526538611581730547253181))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 756530492695992298) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 35250922165893024926368306) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (107441924984276411939291136 * t + 35250922165893024926368306) % 173946175488 = 356731552306 % 173946175488
    have h : 107441924984276411939291136 * t + 35250922165893024926368306 = 356731552306 + 173946175488 * (617673396283947 * t + 202654194994500) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 126617218599035058511367881522) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 35250922165893024926368306) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (2752241 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u26_r43736903_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 251515184492505489300372833074) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 251515184492505489300372833074) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 3032349350073609776480189, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 251515184492505489300372833074 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 3032349350073609776480189))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 3032349350073609776480189)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 3032349350073609776480189))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 1502788550798956522) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 70023195029756431913324338) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_65202,
      Row314JointInterior.PathData.b124416_65202Path,
      Row314JointInterior.b124416_65202[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (107441924984276411939291136 * t + 70023195029756431913324338) % 173946175488 = 439051751218 % 173946175488
    have h : 107441924984276411939291136 * t + 70023195029756431913324338 = 439051751218 + 173946175488 * (617673396283947 * t + 402556680727865) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 251515184492505489300372833074) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 70023195029756431913324338) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (5467112 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_direct0_r25921863_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 149067303068728288499517342514) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 149067303068728288499517342514) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 1797204174729073694293949, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 149067303068728288499517342514 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 1797204174729073694293949))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 1797204174729073694293949)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 1797204174729073694293949))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 890668437383501802) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 41501147759340952227139378) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 107441924984276411939291136 * t + 41501147759340952227139378 = 31129325362 + 19327352832 * (5559060566555523 * t + 2147275321151488) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate0 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 149067303068728288499517342514) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 41501147759340952227139378) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (3240232 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_direct7_r1897383_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (385918916912697952676238852096 * t + 10911167673696512814695039794) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (385918916912697952676238852096 * t + 10911167673696512814695039794) := by
    refine Or.inr (Or.inl ⟨4652764719722920918646784 * t + 131548607177089515995069, ?_, ?_⟩)
    · show 385918916912697952676238852096 * t + 10911167673696512814695039794 = Row314StratifiedPrice.parent (127 + 288 * (4652764719722920918646784 * t + 131548607177089515995069))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 131548607177089515995069)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (4652764719722920918646784 * t + 131548607177089515995069))
          = 492454744210 + 297538935552 * (2305843009213693952 * t + 65193590156253162) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (107441924984276411939291136 * t + 3037728412140424840663858) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 107441924984276411939291136 * t + 3037728412140424840663858 = 83629495090 + 57982058496 * (1853020188851841 * t + 52390834181058) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate7 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (385918916912697952676238852096 * t + 10911167673696512814695039794) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (107441924984276411939291136 * t + 3037728412140424840663858) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (237172 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r92152743_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 529937250081612735179253334834) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 529937250081612735179253334834) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 6389096861516357243191229, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 529937250081612735179253334834 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 6389096861516357243191229))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 6389096861516357243191229)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 6389096861516357243191229))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 3166344146065905642) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 147537412068666959086408498) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 147537412068666959086408498) % 38654705664 = 39153226546 % 38654705664
    have h : 214883849968552823878582272 * t + 147537412068666959086408498 = 39153226546 + 38654705664 * (5559060566555523 * t + 3816803401663768) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 529937250081612735179253334834) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 147537412068666959086408498) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (11519092 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r118509879_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 681507650350058347156967506738) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 681507650350058347156967506738) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 8216479194999738946240445, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 681507650350058347156967506738 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 8216479194999738946240445))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 8216479194999738946240445)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 8216479194999738946240445))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 4071968443155699690) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 189735435699529958809901362) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_9394,
      Row314JointInterior.PathData.b41472_9394Path,
      Row314JointInterior.b41472_9394[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 189735435699529958809901362) % 38654705664 = 47410813234 % 38654705664
    have h : 214883849968552823878582272 * t + 189735435699529958809901362 = 47410813234 + 38654705664 * (5559060566555523 * t + 4908469290874327) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 681507650350058347156967506738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 189735435699529958809901362) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (14813734 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r80977343_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 465671547952216464958704829234) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 465671547952216464958704829234) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 5614288531445511006928829, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 465671547952216464958704829234 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 5614288531445511006928829))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5614288531445511006928829)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5614288531445511006928829))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 2782360325908158442) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 129645491137487396666958898) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 129645491137487396666958898) % 38654705664 = 103722607666 % 38654705664
    have h : 214883849968552823878582272 * t + 129645491137487396666958898 = 103722607666 + 38654705664 * (5559060566555523 * t + 3353938127595913) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 465671547952216464958704829234) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 129645491137487396666958898) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (10122167 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r72304583_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 415797627484068318447800140594) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 415797627484068318447800140594) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 5012992229505067496718269, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 415797627484068318447800140594 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 5012992229505067496718269))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5012992229505067496718269)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5012992229505067496718269))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 2484366561379702762) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 115760320479157774302756658) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_29874,
      Row314JointInterior.PathData.b41472_29874Path,
      Row314JointInterior.b41472_29874[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 115760320479157774302756658) % 38654705664 = 105154264882 % 38654705664
    have h : 214883849968552823878582272 * t + 115760320479157774302756658 = 105154264882 + 38654705664 * (5559060566555523 * t + 2994727769637834) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 415797627484068318447800140594) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 115760320479157774302756658) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (9038072 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r55008487_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 316334006178572111441648403250) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 316334006178572111441648403250) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 3813826270478541081231293, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 316334006178572111441648403250 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 3813826270478541081231293))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 3813826270478541081231293)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 3813826270478541081231293))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 1890077228031891434) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 88069107453217664342952754) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_17586,
      Row314JointInterior.PathData.b41472_17586Path,
      Row314JointInterior.b41472_17586[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 88069107453217664342952754) % 38654705664 = 93701016370 % 38654705664
    have h : 214883849968552823878582272 * t + 88069107453217664342952754 = 93701016370 + 38654705664 * (5559060566555523 * t + 2278354108261606) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 316334006178572111441648403250) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 88069107453217664342952754) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (6876060 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r11831775_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 68040279572031898725611455282) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 68040279572031898725611455282) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 820315870611881495052221, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 68040279572031898725611455282 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 820315870611881495052221))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 820315870611881495052221)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 820315870611881495052221))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 406536700121405418) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 18942783816272965551804466) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20146,
      Row314JointInterior.PathData.b124416_20146Path,
      Row314JointInterior.b124416_20146[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 18942783816272965551804466) % 38654705664 = 44913938482 % 38654705664
    have h : 214883849968552823878582272 * t + 18942783816272965551804466 = 44913938482 + 38654705664 * (5559060566555523 * t + 490051172059881) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 68040279572031898725611455282) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 18942783816272965551804466) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (1478971 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r82548111_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 474704469225941568362770055986) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 474704469225941568362770055986) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 5723192385536525467336637, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 474704469225941568362770055986 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 5723192385536525467336637))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5723192385536525467336637)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 5723192385536525467336637))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 2836331503424985066) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 132160305538513494963438130) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_44722,
      Row314JointInterior.PathData.b124416_44722Path,
      Row314JointInterior.b124416_44722[7]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 132160305538513494963438130) % 38654705664 = 91204141618 % 38654705664
    have h : 214883849968552823878582272 * t + 132160305538513494963438130 = 91204141618 + 38654705664 * (5559060566555523 * t + 3418996556002683) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 474704469225941568362770055986) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 132160305538513494963438130) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (10318513 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u27_r130655975_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (771837833825395905352477704192 * t + 751355475713897808844309644082) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (771837833825395905352477704192 * t + 751355475713897808844309644082) := by
    refine Or.inr (Or.inl ⟨9305529439445841837293568 * t + 9058587429035226283327421, ?_, ?_⟩)
    · show 771837833825395905352477704192 * t + 751355475713897808844309644082 = Row314StratifiedPrice.parent (127 + 288 * (9305529439445841837293568 * t + 9058587429035226283327421))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 9058587429035226283327421)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9305529439445841837293568 * t + 9058587429035226283327421))
          = 492454744210 + 297538935552 * (4611686018427387904 * t + 4489305123908311018) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (214883849968552823878582272 * t + 209181450093154917056105266) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (214883849968552823878582272 * t + 209181450093154917056105266) % 38654705664 = 87545465650 % 38654705664
    have h : 214883849968552823878582272 * t + 209181450093154917056105266 = 87545465650 + 38654705664 * (5559060566555523 * t + 5411539073959894) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (771837833825395905352477704192 * t + 751355475713897808844309644082) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (214883849968552823878582272 * t + 209181450093154917056105266) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (16331996 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest4B1
