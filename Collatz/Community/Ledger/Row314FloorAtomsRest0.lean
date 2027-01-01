import Collatz.Community.Ledger.Row314FloorAtoms
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

/-! Remaining JointInterior Floor atoms (u <= 24) for cell-18 class 0
price-1 helper, extending Row314FloorAtoms (n-50219b513d). Each atom
z = r mod 2^u gives Floor(d) via a JointInterior receipt gate and
Floor(B) via clause 2 with a CompanionBook Foot gate; both rows not
Raised. Hence unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest0
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class0_u20_r733544_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (8271581723951859410927616 * t + 5786488062224070888637234) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (8271581723951859410927616 * t + 5786488062224070888637234) := by
    refine Or.inr (Or.inl ⟨99724895398725156864 * t + 69763793188465360829, ?_, ?_⟩)
    · show 8271581723951859410927616 * t + 5786488062224070888637234 = Row314StratifiedPrice.parent (127 + 288 * (99724895398725156864 * t + 69763793188465360829))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (99724895398725156864 * t + 69763793188465360829)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (99724895398725156864 * t + 69763793188465360829))
          = 14031830674 + 13060694016 * (1125899906842624 * t + 787637308997220) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2302853330424305811456 * t + 1610989741776592686898) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_37042,
      Row314JointInterior.PathData.b41472_37042Path,
      Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2302853330424305811456 * t + 1610989741776592686898) % 301989888 = 571723570 % 301989888
    have h : 2302853330424305811456 * t + 1610989741776592686898 = 571723570 + 301989888 * (7625597484987 * t + 5334581738631) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (8271581723951859410927616 * t + 5786488062224070888637234) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2302853330424305811456 * t + 1610989741776592686898) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (91693 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u20_r742784_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (8271581723951859410927616 * t + 5859376832450850045281074) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (8271581723951859410927616 * t + 5859376832450850045281074) := by
    refine Or.inr (Or.inl ⟨99724895398725156864 * t + 70642564048645472189, ?_, ?_⟩)
    · show 8271581723951859410927616 * t + 5859376832450850045281074 = Row314StratifiedPrice.parent (127 + 288 * (99724895398725156864 * t + 70642564048645472189))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (99724895398725156864 * t + 70642564048645472189)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (99724895398725156864 * t + 70642564048645472189))
          = 14031830674 + 13060694016 * (1125899906842624 * t + 797558683450980) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2302853330424305811456 * t + 1631282371755841292338) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_22194,
      Row314JointInterior.PathData.b41472_22194Path,
      Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2302853330424305811456 * t + 1631282371755841292338) % 301989888 = 463603762 % 301989888
    have h : 2302853330424305811456 * t + 1631282371755841292338 = 463603762 + 301989888 * (7625597484987 * t + 5401778127602) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (8271581723951859410927616 * t + 5859376832450850045281074) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2302853330424305811456 * t + 1631282371755841292338) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (92848 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u20_r217176_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (8271581723951859410927616 * t + 1713173289013951888868146) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (8271581723951859410927616 * t + 1713173289013951888868146) := by
    refine Or.inr (Or.inl ⟨99724895398725156864 * t + 20654577654971449277, ?_, ?_⟩)
    · show 8271581723951859410927616 * t + 1713173289013951888868146 = Row314StratifiedPrice.parent (127 + 288 * (99724895398725156864 * t + 20654577654971449277))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (99724895398725156864 * t + 20654577654971449277)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (99724895398725156864 * t + 20654577654971449277))
          = 14031830674 + 13060694016 * (1125899906842624 * t + 233191390821988) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2302853330424305811456 * t + 476956759403795728690) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103090,
      Row314JointInterior.PathData.b124416_103090Path,
      Row314JointInterior.b124416_103090[20]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2302853330424305811456 * t + 476956759403795728690) % 8153726976 = 23063578930 % 8153726976
    have h : 2302853330424305811456 * t + 476956759403795728690 = 23063578930 + 8153726976 * (282429536481 * t + 58495551885) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (8271581723951859410927616 * t + 1713173289013951888868146) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2302853330424305811456 * t + 476956759403795728690) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (27147 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u21_r901112_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (16543163447903718821855232 * t + 7108330643323738607305522) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (16543163447903718821855232 * t + 7108330643323738607305522) := by
    refine Or.inr (Or.inl ⟨199449790797450313728 * t + 85700359800874549181, ?_, ?_⟩)
    · show 16543163447903718821855232 * t + 7108330643323738607305522 = Row314StratifiedPrice.parent (127 + 288 * (199449790797450313728 * t + 85700359800874549181))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (199449790797450313728 * t + 85700359800874549181)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (199449790797450313728 * t + 85700359800874549181))
          = 14031830674 + 13060694016 * (2251799813685248 * t + 967562078961252) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (4605706660848611622912 * t + 1978997904153511552306) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (4605706660848611622912 * t + 1978997904153511552306) % 603979776 = 1620665650 % 603979776
    have h : 4605706660848611622912 * t + 1978997904153511552306 = 1620665650 + 603979776 * (7625597484987 * t + 3276596308006) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (16543163447903718821855232 * t + 7108330643323738607305522) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (4605706660848611622912 * t + 1978997904153511552306) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (112639 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u21_r671528_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (16543163447903718821855232 * t + 5297281355039662211318578) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (16543163447903718821855232 * t + 5297281355039662211318578) := by
    refine Or.inr (Or.inl ⟨199449790797450313728 * t + 63865757077542223805, ?_, ?_⟩)
    · show 16543163447903718821855232 * t + 5297281355039662211318578 = Row314StratifiedPrice.parent (127 + 288 * (199449790797450313728 * t + 63865757077542223805))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (199449790797450313728 * t + 63865757077542223805)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (199449790797450313728 * t + 63865757077542223805))
          = 14031830674 + 13060694016 * (2251799813685248 * t + 721048136040036) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (4605706660848611622912 * t + 1474791934331453994802) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_60594,
      Row314JointInterior.PathData.b124416_60594Path,
      Row314JointInterior.b124416_60594[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (4605706660848611622912 * t + 1474791934331453994802) % 603979776 = 1502115634 % 603979776
    have h : 4605706660848611622912 * t + 1474791934331453994802 = 1502115634 + 603979776 * (7625597484987 * t + 2441790260093) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (16543163447903718821855232 * t + 5297281355039662211318578) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (4605706660848611622912 * t + 1474791934331453994802) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (83941 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u22_r1319408_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (33086326895807437643710464 * t + 10408014737564086454436658) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (33086326895807437643710464 * t + 10408014737564086454436658) := by
    refine Or.inr (Or.inl ⟨398899581594900627456 * t + 125482430767313928125, ?_, ?_⟩)
    · show 33086326895807437643710464 * t + 10408014737564086454436658 = Row314StratifiedPrice.parent (127 + 288 * (398899581594900627456 * t + 125482430767313928125))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 125482430767313928125)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 125482430767313928125))
          = 14031830674 + 13060694016 * (4503599627370496 * t + 1416703988973156) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (9211413321697223245824 * t + 2897647898720586732082) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_21682,
      Row314JointInterior.PathData.b41472_21682Path,
      Row314JointInterior.b41472_21682[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (9211413321697223245824 * t + 2897647898720586732082) % 1207959552 = 3047461426 % 1207959552
    have h : 9211413321697223245824 * t + 2897647898720586732082 = 3047461426 + 1207959552 * (7625597484987 * t + 2398795467878) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (33086326895807437643710464 * t + 10408014737564086454436658) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (9211413321697223245824 * t + 2897647898720586732082) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (164926 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u22_r3425800_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (33086326895807437643710464 * t + 27024066955694584432935730) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (33086326895807437643710464 * t + 27024066955694584432935730) := by
    refine Or.inr (Or.inl ⟨398899581594900627456 * t + 325810992424944353213, ?_, ?_⟩)
    · show 33086326895807437643710464 * t + 27024066955694584432935730 = Row314StratifiedPrice.parent (127 + 288 * (398899581594900627456 * t + 325810992424944353213))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 325810992424944353213)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 325810992424944353213))
          = 14031830674 + 13060694016 * (4503599627370496 * t + 3678425177112164) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (9211413321697223245824 * t + 7523647189548446960434) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (9211413321697223245824 * t + 7523647189548446960434) % 1207959552 = 3241331506 % 1207959552
    have h : 9211413321697223245824 * t + 7523647189548446960434 = 3241331506 + 1207959552 * (7625597484987 * t + 6228393307614) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (33086326895807437643710464 * t + 27024066955694584432935730) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (9211413321697223245824 * t + 7523647189548446960434) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (428225 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u22_r1499632_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (33086326895807437643710464 * t + 11829692846368312290689842) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (33086326895807437643710464 * t + 11829692846368312290689842) := by
    refine Or.inr (Or.inl ⟨398899581594900627456 * t + 142622647163969814461, ?_, ?_⟩)
    · show 33086326895807437643710464 * t + 11829692846368312290689842 = Row314StratifiedPrice.parent (127 + 288 * (398899581594900627456 * t + 142622647163969814461))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 142622647163969814461)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 142622647163969814461))
          = 14031830674 + 13060694016 * (4503599627370496 * t + 1610218035461732) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (9211413321697223245824 * t + 3293450814887264293426) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23140,
      Row314JointInterior.PathData.b41472_23140Path,
      Row314JointInterior.b41472_23140[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (9211413321697223245824 * t + 3293450814887264293426) % 1207959552 = 1881969202 % 1207959552
    have h : 9211413321697223245824 * t + 3293450814887264293426 = 1881969202 + 1207959552 * (7625597484987 * t + 2726457859812) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (33086326895807437643710464 * t + 11829692846368312290689842) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (9211413321697223245824 * t + 3293450814887264293426) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (187454 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u22_r3596784_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (33086326895807437643710464 * t + 28372856294272031112545074) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (33086326895807437643710464 * t + 28372856294272031112545074) := by
    refine Or.inr (Or.inl ⟨398899581594900627456 * t + 342072437961420128189, ?_, ?_⟩)
    · show 33086326895807437643710464 * t + 28372856294272031112545074 = Row314StratifiedPrice.parent (127 + 288 * (398899581594900627456 * t + 342072437961420128189))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 342072437961420128189)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 342072437961420128189))
          = 14031830674 + 13060694016 * (4503599627370496 * t + 3862017849146980) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (9211413321697223245824 * t + 7899157475735875916338) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_2404,
      Row314JointInterior.PathData.b41472_2404Path,
      Row314JointInterior.b41472_2404[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (9211413321697223245824 * t + 7899157475735875916338) % 1207959552 = 1277989426 % 1207959552
    have h : 9211413321697223245824 * t + 7899157475735875916338 = 1277989426 + 1207959552 * (7625597484987 * t + 6539256602306) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (33086326895807437643710464 * t + 28372856294272031112545074) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (9211413321697223245824 * t + 7899157475735875916338) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (449598 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u22_r451056_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (33086326895807437643710464 * t + 3558111122416452879762226) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (33086326895807437643710464 * t + 3558111122416452879762226) := by
    refine Or.inr (Or.inl ⟨398899581594900627456 * t + 42897751765244657597, ?_, ?_⟩)
    · show 33086326895807437643710464 * t + 3558111122416452879762226 = Row314StratifiedPrice.parent (127 + 288 * (398899581594900627456 * t + 42897751765244657597))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 42897751765244657597)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 42897751765244657597))
          = 14031830674 + 13060694016 * (4503599627370496 * t + 484318128619108) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (9211413321697223245824 * t + 990597484462958481970) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_33508,
      Row314JointInterior.PathData.b41472_33508Path,
      Row314JointInterior.b41472_33508[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (9211413321697223245824 * t + 990597484462958481970) % 1207959552 = 2183959090 % 1207959552
    have h : 9211413321697223245824 * t + 990597484462958481970 = 2183959090 + 1207959552 * (7625597484987 * t + 820058488565) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (33086326895807437643710464 * t + 3558111122416452879762226) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (9211413321697223245824 * t + 990597484462958481970) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (56382 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u22_r2548208_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (33086326895807437643710464 * t + 20101274570320171701617458) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (33086326895807437643710464 * t + 20101274570320171701617458) := by
    refine Or.inr (Or.inl ⟨398899581594900627456 * t + 242347542562694971325, ?_, ?_⟩)
    · show 33086326895807437643710464 * t + 20101274570320171701617458 = Row314StratifiedPrice.parent (127 + 288 * (398899581594900627456 * t + 242347542562694971325))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 242347542562694971325)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (398899581594900627456 * t + 242347542562694971325))
          = 14031830674 + 13060694016 * (4503599627370496 * t + 2736117942304356) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (9211413321697223245824 * t + 5596304145311570104882) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_12772,
      Row314JointInterior.PathData.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (9211413321697223245824 * t + 5596304145311570104882) % 1207959552 = 1579979314 % 1207959552
    have h : 9211413321697223245824 * t + 5596304145311570104882 = 1579979314 + 1207959552 * (7625597484987 * t + 4632857231059) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (33086326895807437643710464 * t + 20101274570320171701617458) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (9211413321697223245824 * t + 5596304145311570104882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (318526 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u23_r1071344_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (66172653791614875287420928 * t + 8451187908826451745162034) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (66172653791614875287420928 * t + 8451187908826451745162034) := by
    refine Or.inr (Or.inl ⟨797799163189801254912 * t + 101890286323621380029, ?_, ?_⟩)
    · show 66172653791614875287420928 * t + 8451187908826451745162034 = Row314StratifiedPrice.parent (127 + 288 * (797799163189801254912 * t + 101890286323621380029))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (797799163189801254912 * t + 101890286323621380029)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (797799163189801254912 * t + 101890286323621380029))
          = 14031830674 + 13060694016 * (9007199254740992 * t + 1150347297144420) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (18422826643394446491648 * t + 2352856668940031963698) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_37554,
      Row314JointInterior.PathData.b124416_37554Path,
      Row314JointInterior.b124416_37554[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (18422826643394446491648 * t + 2352856668940031963698) % 2415919104 = 5561070130 % 2415919104
    have h : 18422826643394446491648 * t + 2352856668940031963698 = 5561070130 + 2415919104 * (7625597484987 * t + 973897124717) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (66172653791614875287420928 * t + 8451187908826451745162034) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (18422826643394446491648 * t + 2352856668940031963698) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (133918 + 1048576 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u24_r5625376_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (132345307583229750574841856 * t + 44375191377809085542679346) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (132345307583229750574841856 * t + 44375191377809085542679346) := by
    refine Or.inr (Or.inl ⟨1595598326379602509824 * t + 535001825060391174077, ?_, ?_⟩)
    · show 132345307583229750574841856 * t + 44375191377809085542679346 = Row314StratifiedPrice.parent (127 + 288 * (1595598326379602509824 * t + 535001825060391174077))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1595598326379602509824 * t + 535001825060391174077)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (1595598326379602509824 * t + 535001825060391174077))
          = 14031830674 + 13060694016 * (18014398509481984 * t + 6040201923378788) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (36845653286788892983296 * t + 12354294579076123427890) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[12]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (36845653286788892983296 * t + 12354294579076123427890) % 4831838208 = 13663044658 % 4831838208
    have h : 36845653286788892983296 * t + 12354294579076123427890 = 13663044658 + 4831838208 * (7625597484987 * t + 2556851874429) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (132345307583229750574841856 * t + 44375191377809085542679346) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (36845653286788892983296 * t + 12354294579076123427890) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (703172 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u24_r14124864_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (132345307583229750574841856 * t + 111422510412145310709826354) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (132345307583229750574841856 * t + 111422510412145310709826354) := by
    refine Or.inr (Or.inl ⟨1595598326379602509824 * t + 1343346238572353765309, ?_, ?_⟩)
    · show 132345307583229750574841856 * t + 111422510412145310709826354 = Row314StratifiedPrice.parent (127 + 288 * (1595598326379602509824 * t + 1343346238572353765309))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1595598326379602509824 * t + 1343346238572353765309)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (1595598326379602509824 * t + 1343346238572353765309))
          = 14031830674 + 13060694016 * (18014398509481984 * t + 15166457671564900) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (36845653286788892983296 * t + 31020632782221553184818) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_4274,
      Row314JointInterior.PathData.b13824_4274Path,
      Row314JointInterior.b13824_4274[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (36845653286788892983296 * t + 31020632782221553184818) % 4831838208 = 11157647410 % 4831838208
    have h : 36845653286788892983296 * t + 31020632782221553184818 = 11157647410 + 4831838208 * (7625597484987 * t + 6420047908651) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (132345307583229750574841856 * t + 111422510412145310709826354) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (36845653286788892983296 * t + 31020632782221553184818) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1765608 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u24_r1567472_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (132345307583229750574841856 * t + 12364841566301721163711282) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (132345307583229750574841856 * t + 12364841566301721163711282) := by
    refine Or.inr (Or.inl ⟨1595598326379602509824 * t + 149074575211006476221, ?_, ?_⟩)
    · show 132345307583229750574841856 * t + 12364841566301721163711282 = Row314StratifiedPrice.parent (127 + 288 * (1595598326379602509824 * t + 149074575211006476221))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1595598326379602509824 * t + 149074575211006476221)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (1595598326379602509824 * t + 149074575211006476221))
          = 14031830674 + 13060694016 * (18014398509481984 * t + 1683060680801892) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (36845653286788892983296 * t + 3442439128501141500466) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_75954,
      Row314JointInterior.PathData.b124416_75954Path,
      Row314JointInterior.b124416_75954[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (36845653286788892983296 * t + 3442439128501141500466) % 4831838208 = 7781610034 % 4831838208
    have h : 36845653286788892983296 * t + 3442439128501141500466 = 7781610034 + 4831838208 * (7625597484987 * t + 712449171579) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (132345307583229750574841856 * t + 12364841566301721163711282) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (36845653286788892983296 * t + 3442439128501141500466) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (195934 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u24_r8193768_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (132345307583229750574841856 * t + 64635682107278541353370418) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (132345307583229750574841856 * t + 64635682107278541353370418) := by
    refine Or.inr (Or.inl ⟨1595598326379602509824 * t + 779268929727027167165, ?_, ?_⟩)
    · show 132345307583229750574841856 * t + 64635682107278541353370418 = Row314StratifiedPrice.parent (127 + 288 * (1595598326379602509824 * t + 779268929727027167165))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1595598326379602509824 * t + 779268929727027167165)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (1595598326379602509824 * t + 779268929727027167165))
          = 14031830674 + 13060694016 * (18014398509481984 * t + 8797991834205796) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (36845653286788892983296 * t + 17994925368866413928242) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (36845653286788892983296 * t + 17994925368866413928242) % 14495514624 = 34422054706 % 14495514624
    have h : 36845653286788892983296 * t + 17994925368866413928242 = 34422054706 + 14495514624 * (2541865828329 * t + 1241413349964) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (132345307583229750574841856 * t + 64635682107278541353370418) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (36845653286788892983296 * t + 17994925368866413928242) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1024221 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest0
