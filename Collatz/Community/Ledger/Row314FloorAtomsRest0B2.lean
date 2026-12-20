import Collatz.Community.Ledger.Row314FloorAtomsRest0B1
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 0 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest0B2
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class0_u27_r86468248_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 682095702382237476541154098) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 682095702382237476541154098) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 8223568942687083773885, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 682095702382237476541154098 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 8223568942687083773885))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 8223568942687083773885)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 8223568942687083773885))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 92844574762057316) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 189899152582946000675122) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_106674,
      Row314JointInterior.PathData.b124416_106674Path,
      Row314JointInterior.b124416_106674[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 189899152582946000675122) % 38654705664 = 110451958066 % 38654705664
    have h : 294765226294311143866368 * t + 189899152582946000675122 = 110451958066 + 38654705664 * (7625597484987 * t + 4912704658354) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 682095702382237476541154098) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 189899152582946000675122) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (10808531 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r36062680_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 284476669470733991563477810) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 284476669470733991563477810) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 3429743796666835353533, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 284476669470733991563477810 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 3429743796666835353533))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 3429743796666835353533)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 3429743796666835353533))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 38722008237981284) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 79199851682745332881714) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_8370,
      Row314JointInterior.PathData.b124416_8370Path,
      Row314JointInterior.b124416_8370[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 79199851682745332881714) % 38654705664 = 41255262514 % 38654705664
    have h : 294765226294311143866368 * t + 79199851682745332881714 = 41255262514 + 38654705664 * (7625597484987 * t + 2048905827175) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 284476669470733991563477810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 79199851682745332881714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (4507835 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r92295256_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 728061443423536606410949426) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 728061443423536606410949426) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 8777746954855524286397, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 728061443423536606410949426 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 8777746954855524286397))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 8777746954855524286397)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 8777746954855524286397))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 99101276960439908) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 202696264837288149797170) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_100,
      Row314JointInterior.PathData.b41472_100Path,
      Row314JointInterior.b41472_100[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 202696264837288149797170) % 38654705664 = 77402884402 % 38654705664
    have h : 294765226294311143866368 * t + 202696264837288149797170 = 77402884402 + 38654705664 * (7625597484987 * t + 5243766867587) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 728061443423536606410949426) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 202696264837288149797170) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (11536907 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r45991592_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 362799849705572767510545202) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 362799849705572767510545202) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 4374033681828375379901, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 362799849705572767510545202 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 4374033681828375379901))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 4374033681828375379901)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 4374033681828375379901))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 49383096319196772) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 101005450958992219195186) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_30052,
      Row314JointInterior.PathData.b41472_30052Path,
      Row314JointInterior.b41472_30052[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 101005450958992219195186) % 38654705664 = 66665465650 % 38654705664
    have h : 294765226294311143866368 * t + 101005450958992219195186 = 66665465650 + 38654705664 * (7625597484987 * t + 2613018239924) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 362799849705572767510545202) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 101005450958992219195186) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (5748949 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r79546024_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 627490464872032268660228914) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 627490464872032268660228914) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 7565230334587580399549, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 627490464872032268660228914 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 7565230334587580399549))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 7565230334587580399549)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 7565230334587580399549))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 85411893338160740) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 174696757532570005161778) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_19684,
      Row314JointInterior.PathData.b41472_19684Path,
      Row314JointInterior.b41472_19684[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 174696757532570005161778) % 38654705664 = 57001789234 % 38654705664
    have h : 294765226294311143866368 * t + 174696757532570005161778 = 57001789234 + 38654705664 * (7625597484987 * t + 4519417611171) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 627490464872032268660228914) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 174696757532570005161778) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (9943253 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r58740824_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 463370828257077105261265714) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 463370828257077105261265714) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 5586550302096319266749, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 463370828257077105261265714 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 5586550302096319266749))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 5586550302096319266749)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 5586550302096319266749))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 63072479941475940) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 129004958263710363830578) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_10468,
      Row314JointInterior.PathData.b41472_10468Path,
      Row314JointInterior.b41472_10468[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 129004958263710363830578) % 38654705664 = 87066560818 % 38654705664
    have h : 294765226294311143866368 * t + 129004958263710363830578 = 87066560818 + 38654705664 * (7625597484987 * t + 3337367496340) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 463370828257077105261265714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 129004958263710363830578) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (7342603 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r12437160_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 98109234539113266360861490) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 98109234539113266360861490) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 1182837029069170360253, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 98109234539113266360861490 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 1182837029069170360253))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 1182837029069170360253)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 1182837029069170360253))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 13354299300232804) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 27314144385414433228594) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_40420,
      Row314JointInterior.PathData.b41472_40420Path,
      Row314JointInterior.b41472_40420[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 27314144385414433228594) % 38654705664 = 76329142066 % 38654705664
    have h : 294765226294311143866368 * t + 27314144385414433228594 = 76329142066 + 38654705664 * (7625597484987 * t + 706618868677) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 98109234539113266360861490) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 27314144385414433228594) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1554645 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r176139344_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 1389456731854905823533450034) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 1389456731854905823533450034) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 16751744934593289732029, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 1389456731854905823533450034 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 16751744934593289732029))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 16751744934593289732029)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 16751744934593289732029))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 189128180941176420) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 386832309613430817371698) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23218,
      Row314JointInterior.PathData.b41472_23218Path,
      Row314JointInterior.b41472_23218[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 386832309613430817371698) % 77309411328 = 120591431218 % 77309411328
    have h : 589530452588622287732736 * t + 386832309613430817371698 = 120591431218 + 77309411328 * (7625597484987 * t + 5003689757410) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 1389456731854905823533450034) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 386832309613430817371698) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (22017418 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r12487896_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 98509460150176671911887666) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 98509460150176671911887666) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 1187662279974159335357, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 98509460150176671911887666 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 1187662279974159335357))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 1187662279974159335357)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 1187662279974159335357))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 13408776665415268) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 27425569371845943753010) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 27425569371845943753010) % 77309411328 = 183584291122 % 77309411328
    have h : 589530452588622287732736 * t + 27425569371845943753010 = 183584291122 + 77309411328 * (7625597484987 * t + 354750720521) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 98509460150176671911887666) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 27425569371845943753010) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1560987 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r23315208_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 183919574494510945080689458) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 183919574494510945080689458) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 2217394561324640059325, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 183919574494510945080689458 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 2217394561324640059325))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 2217394561324640059325)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 2217394561324640059325))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 25034514401312356) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 51204209640880378456882) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_41138,
      Row314JointInterior.PathData.b41472_41138Path,
      Row314JointInterior.b41472_41138[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 51204209640880378456882) % 77309411328 = 153996733234 % 77309411328
    have h : 589530452588622287732736 * t + 51204209640880378456882 = 153996733234 + 77309411328 * (7625597484987 * t + 662328282691) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 183919574494510945080689458) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 51204209640880378456882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (2914401 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r168801456_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 1331572572506221835201528626) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 1331572572506221835201528626) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 16053874572075398283197, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 1331572572506221835201528626 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 16053874572075398283197))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 16053874572075398283197)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 16053874572075398283197))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 181249183695748708) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 370717044893390926584370) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_46258,
      Row314JointInterior.PathData.b124416_46258Path,
      Row314JointInterior.b124416_46258[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 370717044893390926584370) % 77309411328 = 183362722354 % 77309411328
    have h : 589530452588622287732736 * t + 370717044893390926584370 = 183362722354 + 77309411328 * (7625597484987 * t + 4795238231997) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 1331572572506221835201528626) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 370717044893390926584370) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (21100182 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r73995336_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 583704445149895867855782706) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 583704445149895867855782706) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 7037331755761668931517, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 583704445149895867855782706 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 7037331755761668931517))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 7037331755761668931517)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 7037331755761668931517))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 79451887480585828) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 162506491546178719097650) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[16]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 162506491546178719097650) % 77309411328 = 158547354418 % 77309411328
    have h : 589530452588622287732736 * t + 162506491546178719097650 = 158547354418 + 77309411328 * (7625597484987 * t + 2102027279144) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 583704445149895867855782706) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 162506491546178719097650) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (9249417 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r115605736_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 911943718379806194653709106) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 911943718379806194653709106) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 10994691820744191197117, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 911943718379806194653709106 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 10994691820744191197117))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 10994691820744191197117)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 10994691820744191197117))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 124130714273955428) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 253890090083898001760050) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_33970,
      Row314JointInterior.PathData.b124416_33970Path,
      Row314JointInterior.b124416_33970[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 253890090083898001760050) % 77309411328 = 98417811250 % 77309411328
    have h : 589530452588622287732736 * t + 253890090083898001760050 = 98417811250 + 77309411328 * (7625597484987 * t + 3284077393975) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 911943718379806194653709106) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 253890090083898001760050) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (14450717 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r199615016_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 1574642106565645336283169586) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 1574642106565645336283169586) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 18984400397444605231037, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 1574642106565645336283169586 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 18984400397444605231037))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 18984400397444605231037)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 18984400397444605231037))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 214334991814082148) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 438388924917565781415730) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 438388924917565781415730) % 77309411328 = 175090931506 % 77309411328
    have h : 589530452588622287732736 * t + 438388924917565781415730 = 175090931506 + 77309411328 * (7625597484987 * t + 5670576419958) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 1574642106565645336283169586) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 438388924917565781415730) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (24951877 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r52795896_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 416474887671931460440015666) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 416474887671931460440015666) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 5021157499902723047357, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 416474887671931460440015666 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 5021157499902723047357))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 5021157499902723047357)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 5021157499902723047357))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 56689162107207268) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 115948873398204470601010) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20658,
      Row314JointInterior.PathData.b124416_20658Path,
      Row314JointInterior.b124416_20658[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 115948873398204470601010) % 77309411328 = 167455434034 % 77309411328
    have h : 589530452588622287732736 * t + 115948873398204470601010 = 167455434034 + 77309411328 * (7625597484987 * t + 1499802823567) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 416474887671931460440015666) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 115948873398204470601010) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (6599487 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r57193480_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 451164767512728039529890610) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 451164767512728039529890610) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 5439390040421586124733, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 451164767512728039529890610 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 5439390040421586124733))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 5439390040421586124733)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 5439390040421586124733))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 61411031972560484) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 125606724579445163166514) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_31410,
      Row314JointInterior.PathData.b124416_31410Path,
      Row314JointInterior.b124416_31410[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 125606724579445163166514) % 77309411328 = 174136494898 % 77309411328
    have h : 589530452588622287732736 * t + 125606724579445163166514 = 174136494898 + 77309411328 * (7625597484987 * t + 1624727473947) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 451164767512728039529890610) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 125606724579445163166514) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (7149185 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r27828456_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 219521857659929838496760626) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 219521857659929838496760626) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 2646627334827472011197, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 219521857659929838496760626 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 2646627334827472011197))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 2646627334827472011197)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 2646627334827472011197))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 29880577540996708) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 61116078869082089496370) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_34660,
      Row314JointInterior.PathData.b41472_34660Path,
      Row314JointInterior.b41472_34660[14]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 61116078869082089496370) % 77309411328 = 219230281522 % 77309411328
    have h : 589530452588622287732736 * t + 61116078869082089496370 = 219230281522 + 77309411328 * (7625597484987 * t + 790538665591) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 219521857659929838496760626) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 61116078869082089496370) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (3478557 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r267425360_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 2109556888255564451439952690) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 2109556888255564451439952690) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 25433508008482403205053, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 2109556888255564451439952690 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 25433508008482403205053))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 25433508008482403205053)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 25433508008482403205053))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 287145794266709604) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 587312108852366733407794) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 587312108852366733407794) % 231928233984 = 601678870066 % 231928233984
    have h : 589530452588622287732736 * t + 587312108852366733407794 = 601678870066 + 231928233984 * (2541865828329 * t + 2532301043142) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 2109556888255564451439952690) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 587312108852366733407794) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (33428170 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u28_r23617512_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 186304267870553828865327922) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 186304267870553828865327922) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 2246145204843675598781, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 186304267870553828865327922 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 2246145204843675598781))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 2246145204843675598781)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 2246145204843675598781))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 25359110849674852) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 51868121244045613350706) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (589530452588622287732736 * t + 51868121244045613350706) % 695784701952 = 1967478423346 % 695784701952
    have h : 589530452588622287732736 * t + 51868121244045613350706 = 1967478423346 + 695784701952 * (847288609443 * t + 74546222555) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 186304267870553828865327922) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 51868121244045613350706) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (2952189 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_direct3_r207108168_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 1633751049682780692469760818) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 1633751049682780692469760818) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 19697037153775808888765, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 1633751049682780692469760818 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 19697037153775808888765))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 19697037153775808888765)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 19697037153775808888765))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 222380702510071396) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 454845176098763470414642) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 589530452588622287732736 * t + 454845176098763470414642 = 132185465650 + 77309411328 * (7625597484987 * t + 5883438617439) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate3 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 1633751049682780692469760818) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 454845176098763470414642) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (25888521 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_direct12_r24066120_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2117524921331676009197469696 * t + 189843064995434234049708850) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2117524921331676009197469696 * t + 189843064995434234049708850) := by
    refine Or.inr (Or.inl ⟨25529573222073640157184 * t + 2288810100735848693693, ?_, ?_⟩)
    · show 2117524921331676009197469696 * t + 189843064995434234049708850 = Row314StratifiedPrice.parent (127 + 288 * (25529573222073640157184 * t + 2288810100735848693693))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 2288810100735848693693)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (25529573222073640157184 * t + 2288810100735848693693))
          = 14031830674 + 13060694016 * (288230376151711744 * t + 25840800021855844) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (589530452588622287732736 * t + 52853341606570587202354) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 589530452588622287732736 * t + 52853341606570587202354 = 136054711090 + 77309411328 * (7625597484987 * t + 683659863638) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate12 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2117524921331676009197469696 * t + 189843064995434234049708850) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (589530452588622287732736 * t + 52853341606570587202354) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (3008265 + 33554432 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest0B2
