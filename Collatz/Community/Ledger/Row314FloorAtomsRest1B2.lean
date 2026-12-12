import Collatz.Community.Ledger.Row314FloorAtomsRest1B1
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 1 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest1B2
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class1_u27_r125959620_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 26827719682285298976648053554) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 26827719682285298976648053554) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 323443765459651077554109, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 26827719682285298976648053554 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 323443765459651077554109))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 323443765459651077554109)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 323443765459651077554109))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 8655879220382849632) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 7468983040951450481140018) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_106674,
      Row314JointInterior.PathData.b124416_106674Path,
      Row314JointInterior.b124416_106674[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 7468983040951450481140018) % 38654705664 = 110451958066 % 38654705664
    have h : 7958661109946400884391936 * t + 7468983040951450481140018 = 110451958066 + 38654705664 * (205891132094649 * t + 193223125429393) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 26827719682285298976648053554) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 7468983040951450481140018) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (15744952 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r4788100_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 1019801593393683381300740914) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 1019801593393683381300740914) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 12295061648747147247549, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 1019801593393683381300740914 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 12295061648747147247549))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 12295061648747147247549)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 12295061648747147247549))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 329035770677090912) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 283918308987782360553778) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_8370,
      Row314JointInterior.PathData.b124416_8370Path,
      Row314JointInterior.b124416_8370[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 283918308987782360553778) % 38654705664 = 41255262514 % 38654705664
    have h : 7958661109946400884391936 * t + 283918308987782360553778 = 41255262514 + 38654705664 * (205891132094649 * t + 7344986958526) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 1019801593393683381300740914) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 283918308987782360553778) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (598512 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r6870788_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 1463386367346485996148212530) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 1463386367346485996148212530) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 17643064806935836180413, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 1463386367346485996148212530 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 17643064806935836180413))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 17643064806935836180413)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 17643064806935836180413))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 472157000241437280) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 407414722142325177469234) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_100,
      Row314JointInterior.PathData.b41472_100Path,
      Row314JointInterior.b41472_100[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 407414722142325177469234) % 38654705664 = 77402884402 % 38654705664
    have h : 7958661109946400884391936 * t + 407414722142325177469234 = 77402884402 + 38654705664 * (205891132094649 * t + 10539847998938) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 1463386367346485996148212530) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 407414722142325177469234) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (858848 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r69779188_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 14862036762284416217031361330) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 14862036762284416217031361330) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 179181577477387348295613, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 14862036762284416217031361330 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 179181577477387348295613))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 179181577477387348295613)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 179181577477387348295613))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 4795189330540419680) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 4137671850090074117130034) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_30052,
      Row314JointInterior.PathData.b41472_30052Path,
      Row314JointInterior.b41472_30052[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 4137671850090074117130034) % 38654705664 = 66665465650 % 38654705664
    have h : 7958661109946400884391936 * t + 4137671850090074117130034 = 66665465650 + 38654705664 * (205891132094649 * t + 107041866676106) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 14862036762284416217031361330) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 4137671850090074117130034) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (8722398 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r36224756_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 7715390152790009685989901106) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 7715390152790009685989901106) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 93019267852888812765117, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 7715390152790009685989901106 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 93019267852888812765117))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 93019267852888812765117)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 93019267852888812765117))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 2489346321326725728) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 2148006572603473896032050) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_19684,
      Row314JointInterior.PathData.b41472_19684Path,
      Row314JointInterior.b41472_19684[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 2148006572603473896032050) % 38654705664 = 57001789234 % 38654705664
    have h : 7958661109946400884391936 * t + 2148006572603473896032050 = 57001789234 + 38654705664 * (205891132094649 * t + 55569083652444) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 7715390152790009685989901106) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 2148006572603473896032050) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (4528094 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r40425220_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 8610032976840892527189672754) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 8610032976840892527189672754) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 103805374431434371710909, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 8610032976840892527189672754 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 103805374431434371710909))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 103805374431434371710909)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 103805374431434371710909))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 2778000009455131232) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 2397079999628925398567218) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_10468,
      Row314JointInterior.PathData.b41472_10468Path,
      Row314JointInterior.b41472_10468[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 2397079999628925398567218) % 38654705664 = 87066560818 % 38654705664
    have h : 7958661109946400884391936 * t + 2397079999628925398567218 = 87066560818 + 38654705664 * (205891132094649 * t + 62012631022600) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 8610032976840892527189672754) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 2397079999628925398567218) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (5053152 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u27_r103333620_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (28586586437977626124165840896 * t + 22008683371778822748072821554) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (28586586437977626124165840896 * t + 22008683371778822748072821554) := by
    refine Or.inr (Or.inl ⟨344649238497994142121984 * t + 265343887101885883826109, ?_, ?_⟩)
    · show 28586586437977626124165840896 * t + 22008683371778822748072821554 = Row314StratifiedPrice.parent (127 + 288 * (344649238497994142121984 * t + 265343887101885883826109))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 265343887101885883826109)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (344649238497994142121984 * t + 265343887101885883826109))
          = 6230707858 + 5509980288 * (9223372036854775808 * t + 7101032339754113632) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7958661109946400884391936 * t + 6127337127576674338228018) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_40420,
      Row314JointInterior.PathData.b41472_40420Path,
      Row314JointInterior.b41472_40420[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (7958661109946400884391936 * t + 6127337127576674338228018) % 38654705664 = 76329142066 % 38654705664
    have h : 7958661109946400884391936 * t + 6127337127576674338228018 = 76329142066 + 38654705664 * (205891132094649 * t + 158514649699768) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (28586586437977626124165840896 * t + 22008683371778822748072821554) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7958661109946400884391936 * t + 6127337127576674338228018) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (12916702 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r223730284_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 47651567464408889411016311602) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 47651567464408889411016311602) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 574502887061256865005501, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 47651567464408889411016311602 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 574502887061256865005501))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 574502887061256865005501)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 574502887061256865005501))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 15374628090594122336) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 13266455497573847031297586) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23218,
      Row314JointInterior.PathData.b41472_23218Path,
      Row314JointInterior.b41472_23218[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 13266455497573847031297586) % 77309411328 = 120591431218 % 77309411328
    have h : 15917322219892801768783872 * t + 13266455497573847031297586 = 120591431218 + 77309411328 * (205891132094649 * t + 171602076250306) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 47651567464408889411016311602) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 13266455497573847031297586) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (27966285 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r118248580_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 25185370979387400167420052274) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 25185370979387400167420052274) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 303643072185901333036989, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 25185370979387400167420052274 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 303643072185901333036989))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 303643072185901333036989)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 303643072185901333036989))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 8125980586492484192) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 7011744231446039280351538) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 7011744231446039280351538) % 77309411328 = 183584291122 % 77309411328
    have h : 15917322219892801768783872 * t + 7011744231446039280351538 = 183584291122 + 77309411328 * (205891132094649 * t + 90697162363547) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 25185370979387400167420052274) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 7011744231446039280351538) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (14781072 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r58997268_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 12565631565741678385404035890) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 12565631565741678385404035890) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 151495365134809972817853, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 12565631565741678385404035890 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 151495365134809972817853))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 151495365134809972817853)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 151495365134809972817853))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 4054261429931006560) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 3498340156183339988658994) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_41138,
      Row314JointInterior.PathData.b41472_41138Path,
      Row314JointInterior.b41472_41138[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 3498340156183339988658994) % 77309411328 = 153996733234 % 77309411328
    have h : 15917322219892801768783872 * t + 3498340156183339988658994 = 153996733234 + 77309411328 * (205891132094649 * t + 45251155015795) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 12565631565741678385404035890) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 3498340156183339988658994) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (7374658 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r4733324_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 1008135035763333220340056882) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 1008135035763333220340056882) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 12154405813118890098621, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 1008135035763333220340056882 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 12154405813118890098621))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 12154405813118890098621)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 12154405813118890098621))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 325271592619399776) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 280670275904116810390066) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_46258,
      Row314JointInterior.PathData.b124416_46258Path,
      Row314JointInterior.b124416_46258[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 280670275904116810390066) % 77309411328 = 183362722354 % 77309411328
    have h : 15917322219892801768783872 * t + 280670275904116810390066 = 183362722354 + 77309411328 * (205891132094649 * t + 3630480055179) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 1008135035763333220340056882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 280670275904116810390066) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (591665 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r31048148_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 6612841672402035280586720050) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 6612841672402035280586720050) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 79726582663026081218493, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 6612841672402035280586720050 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 79726582663026081218493))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 79726582663026081218493)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 79726582663026081218493))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 2133612528299334240) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 1841051080322771466101554) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 1841051080322771466101554) % 77309411328 = 158547354418 % 77309411328
    have h : 15917322219892801768783872 * t + 1841051080322771466101554 = 158547354418 + 77309411328 * (205891132094649 * t + 23814061557287) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 6612841672402035280586720050) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 1841051080322771466101554) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (3881018 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r22647220_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 4823556024300269598187176754) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 4823556024300269598187176754) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 58154369505934963326909, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 4823556024300269598187176754 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 58154369505934963326909))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 58154369505934963326909)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 58154369505934963326909))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 1556305152042523232) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 1342904226271868461031218) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_33970,
      Row314JointInterior.PathData.b124416_33970Path,
      Row314JointInterior.b124416_33970[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 1342904226271868461031218) % 77309411328 = 98417811250 % 77309411328
    have h : 15917322219892801768783872 * t + 1342904226271868461031218 = 98417811250 + 77309411328 * (205891132094649 * t + 17370514187131) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 4823556024300269598187176754) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 1342904226271868461031218) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (2830902 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r135121268_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 28779028547134544840988803890) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 28779028547134544840988803890) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 346969383525445419089853, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 28779028547134544840988803890 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 346969383525445419089853))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 346969383525445419089853)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 346969383525445419089853))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 9285462876982270560) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 8012238039580381405746994) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 8012238039580381405746994) % 77309411328 = 175090931506 % 77309411328
    have h : 15917322219892801768783872 * t + 8012238039580381405746994 = 175090931506 + 77309411328 * (205891132094649 * t + 103638585547971) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 28779028547134544840988803890) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 8012238039580381405746994) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (16890158 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r239046116_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 50913635462889267066317816626) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 50913635462889267066317816626) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 613831446070713578635197, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 50913635462889267066317816626 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 613831446070713578635197))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 613831446070713578635197)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 613831446070713578635197))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 16427124051410606688) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 14174632966535865259992370) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20658,
      Row314JointInterior.PathData.b124416_20658Path,
      Row314JointInterior.b124416_20658[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 14174632966535865259992370) % 77309411328 = 167455434034 % 77309411328
    have h : 15917322219892801768783872 * t + 14174632966535865259992370 = 167455434034 + 77309411328 * (205891132094649 * t + 183349384286437) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 50913635462889267066317816626) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 14174632966535865259992370) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (29880764 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r169614612_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 36125650893408331581025403698) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 36125650893408331581025403698) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 435542666056716960612285, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 36125650893408331581025403698 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 435542666056716960612285))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 435542666056716960612285)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 435542666056716960612285))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 11655827427537115744) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 10057577649596749938428722) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_31410,
      Row314JointInterior.PathData.b124416_31410Path,
      Row314JointInterior.b124416_31410[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 10057577649596749938428722) % 77309411328 = 174136494898 % 77309411328
    have h : 15917322219892801768783872 * t + 10057577649596749938428722 = 174136494898 + 77309411328 * (205891132094649 * t + 130095126541908) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 36125650893408331581025403698) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 10057577649596749938428722) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (21201826 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r238121396_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 50716682432877265444374561586) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 50716682432877265444374561586) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 611456915905638327599037, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 50716682432877265444374561586 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 611456915905638327599037))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 611456915905638327599037)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 611456915905638327599037))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 16363577776883292768) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 14119800172006742878887730) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_34660,
      Row314JointInterior.PathData.b41472_34660Path,
      Row314JointInterior.b41472_34660[14]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 14119800172006742878887730) % 77309411328 = 219230281522 % 77309411328
    have h : 15917322219892801768783872 * t + 14119800172006742878887730 = 219230281522 + 77309411328 * (205891132094649 * t + 182640120128461) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 50716682432877265444374561586) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 14119800172006742878887730) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (29765174 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r167458924_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 35666518092819491983737996082) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 35666518092819491983737996082) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 430007210802704137535421, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 35666518092819491983737996082 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 430007210802704137535421))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 430007210802704137535421)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 430007210802704137535421))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 11507689676171041376) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 9929752581281049220937266) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 9929752581281049220937266) % 231928233984 = 601678870066 % 231928233984
    have h : 15917322219892801768783872 * t + 9929752581281049220937266 = 601678870066 + 231928233984 * (68630377364883 * t + 42813901570800) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 35666518092819491983737996082) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 9929752581281049220937266) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (20932365 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_u28_r118660788_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 25273165787107777324373492530) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 25273165787107777324373492530) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 304701555110770849300413, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 25273165787107777324373492530 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 304701555110770849300413))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 304701555110770849300413)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 304701555110770849300413))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 8154307304558877280) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 7036186783318238949949234) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (15917322219892801768783872 * t + 7036186783318238949949234) % 695784701952 = 1967478423346 % 695784701952
    have h : 15917322219892801768783872 * t + 7036186783318238949949234 = 1967478423346 + 695784701952 * (22876792454961 * t + 10112591960669) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 25273165787107777324373492530) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 7036186783318238949949234) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (14832598 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_direct3_r155282900_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 33073187332915032215570334514) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 33073187332915032215570334514) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 398741166725923903061949, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 33073187332915032215570334514 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 398741166725923903061949))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 398741166725923903061949)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 398741166725923903061949))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 10670959678166063712) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 9207755195938823670211378) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 15917322219892801768783872 * t + 9207755195938823670211378 = 132185465650 + 77309411328 * (205891132094649 * t + 119102642715426) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate3 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 33073187332915032215570334514) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 9207755195938823670211378) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (19410362 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class1_direct12_r267808212_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (57173172875955252248331681792 * t + 57039578404207797867519918898) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (57173172875955252248331681792 * t + 57039578404207797867519918898) := by
    refine Or.inr (Or.inl ⟨689298476995988284243968 * t + 687687818337767624753085, ?_, ?_⟩)
    · show 57173172875955252248331681792 * t + 57039578404207797867519918898 = Row314StratifiedPrice.parent (127 + 288 * (689298476995988284243968 * t + 687687818337767624753085))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 687687818337767624753085)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (689298476995988284243968 * t + 687687818337767624753085))
          = 6230707858 + 5509980288 * (18446744073709551616 * t + 18403640238361205344) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (15917322219892801768783872 * t + 15880128792510098239791922) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 15917322219892801768783872 * t + 15880128792510098239791922 = 136054711090 + 77309411328 * (205891132094649 * t + 205410033781469) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate12 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (57173172875955252248331681792 * t + 57039578404207797867519918898) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (15917322219892801768783872 * t + 15880128792510098239791922) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (33476026 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest1B2
