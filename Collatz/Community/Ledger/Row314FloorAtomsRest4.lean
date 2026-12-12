import Collatz.Community.Ledger.Row314FloorAtoms
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

/-! Remaining JointInterior Floor atoms (u <= 24) for cell-18 class 4
price-1 helper, extending Row314FloorAtoms (n-50219b513d). Each atom
z = r mod 2^u gives Floor(d) via a JointInterior receipt gate and
Floor(B) via clause 2 with a CompanionBook Foot gate; both rows not
Raised. Hence unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest4
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class4_u20_r690503_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (6029983076760905510566232064 * t + 3970835284168999651517383474) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (6029983076760905510566232064 * t + 3970835284168999651517383474) := by
    refine Or.inr (Or.inl ⟨72699448745670639353856 * t + 47873689286373934841789, ?_, ?_⟩)
    · show 6029983076760905510566232064 * t + 3970835284168999651517383474 = Row314StratifiedPrice.parent (127 + 288 * (72699448745670639353856 * t + 47873689286373934841789))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (72699448745670639353856 * t + 47873689286373934841789)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (72699448745670639353856 * t + 47873689286373934841789))
          = 492454744210 + 297538935552 * (36028797018963968 * t + 23725509114681322) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1678780077879318936551424 * t + 1105502135369840316370738) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_37042,
      Row314JointInterior.PathData.b41472_37042Path,
      Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (1678780077879318936551424 * t + 1105502135369840316370738) % 301989888 = 571723570 % 301989888
    have h : 1678780077879318936551424 * t + 1105502135369840316370738 = 571723570 + 301989888 * (5559060566555523 * t + 3660725670953061) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (6029983076760905510566232064 * t + 3970835284168999651517383474) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1678780077879318936551424 * t + 1105502135369840316370738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (86312 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u20_r397087_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (6029983076760905510566232064 * t + 2283505501253047110844793650) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (6029983076760905510566232064 * t + 2283505501253047110844793650) := by
    refine Or.inr (Or.inl ⟨72699448745670639353856 * t + 27530689395894182952893, ?_, ?_⟩)
    · show 6029983076760905510566232064 * t + 2283505501253047110844793650 = Row314StratifiedPrice.parent (127 + 288 * (72699448745670639353856 * t + 27530689395894182952893))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (72699448745670639353856 * t + 27530689395894182952893)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (72699448745670639353856 * t + 27530689395894182952893))
          = 492454744210 + 297538935552 * (36028797018963968 * t + 13643812121696234) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1678780077879318936551424 * t + 635740348593261179439154) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_22194,
      Row314JointInterior.PathData.b41472_22194Path,
      Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (1678780077879318936551424 * t + 635740348593261179439154) % 301989888 = 463603762 % 301989888
    have h : 1678780077879318936551424 * t + 635740348593261179439154 = 463603762 + 301989888 * (5559060566555523 * t + 2105170980404684) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (6029983076760905510566232064 * t + 2283505501253047110844793650) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1678780077879318936551424 * t + 635740348593261179439154) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (49635 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u20_r813495_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (6029983076760905510566232064 * t + 4678117997655649441857389362) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (6029983076760905510566232064 * t + 4678117997655649441857389362) := by
    refine Or.inr (Or.inl ⟨72699448745670639353856 * t + 56400921075130804420541, ?_, ?_⟩)
    · show 6029983076760905510566232064 * t + 4678117997655649441857389362 = Row314StratifiedPrice.parent (127 + 288 * (72699448745670639353856 * t + 56400921075130804420541))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (72699448745670639353856 * t + 56400921075130804420541)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (72699448745670639353856 * t + 56400921075130804420541))
          = 492454744210 + 297538935552 * (36028797018963968 * t + 27951482056038378) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1678780077879318936551424 * t + 1302413488803957819197746) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103090,
      Row314JointInterior.PathData.b124416_103090Path,
      Row314JointInterior.b124416_103090[20]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (1678780077879318936551424 * t + 1302413488803957819197746) % 8153726976 = 23063578930 % 8153726976
    have h : 1678780077879318936551424 * t + 1302413488803957819197746 = 23063578930 + 8153726976 * (205891132094649 * t + 159732290845341) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (6029983076760905510566232064 * t + 4678117997655649441857389362) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1678780077879318936551424 * t + 1302413488803957819197746) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (101686 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u21_r86615_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (12059966153521811021132464128 * t + 498092802690318366646453042) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (12059966153521811021132464128 * t + 498092802690318366646453042) := by
    refine Or.inr (Or.inl ⟨145398897491341278707712 * t + 6005169785521778147261, ?_, ?_⟩)
    · show 12059966153521811021132464128 * t + 498092802690318366646453042 = Row314StratifiedPrice.parent (127 + 288 * (145398897491341278707712 * t + 6005169785521778147261))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (145398897491341278707712 * t + 6005169785521778147261)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (145398897491341278707712 * t + 6005169785521778147261))
          = 492454744210 + 297538935552 * (72057594037927936 * t + 2976075431106538) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3357560155758637873102848 * t + 138671744754008794424626) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3357560155758637873102848 * t + 138671744754008794424626) % 603979776 = 1620665650 % 603979776
    have h : 3357560155758637873102848 * t + 138671744754008794424626 = 1620665650 + 603979776 * (5559060566555523 * t + 229596669067951) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (12059966153521811021132464128 * t + 498092802690318366646453042) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3357560155758637873102848 * t + 138671744754008794424626) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (10826 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u21_r388359_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (12059966153521811021132464128 * t + 2233313915431924766545265458) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (12059966153521811021132464128 * t + 2233313915431924766545265458) := by
    refine Or.inr (Or.inl ⟨145398897491341278707712 * t + 26925563216530728763325, ?_, ?_⟩)
    · show 12059966153521811021132464128 * t + 2233313915431924766545265458 = Row314StratifiedPrice.parent (127 + 288 * (145398897491341278707712 * t + 26925563216530728763325))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (145398897491341278707712 * t + 26925563216530728763325)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (145398897491341278707712 * t + 26925563216530728763325))
          = 492454744210 + 297538935552 * (72057594037927936 * t + 13343920325220330) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (3357560155758637873102848 * t + 621766738173290957272882) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_60594,
      Row314JointInterior.PathData.b124416_60594Path,
      Row314JointInterior.b124416_60594[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (3357560155758637873102848 * t + 621766738173290957272882) % 603979776 = 1502115634 % 603979776
    have h : 3357560155758637873102848 * t + 621766738173290957272882 = 1502115634 + 603979776 * (5559060566555523 * t + 1029449598943673) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (12059966153521811021132464128 * t + 2233313915431924766545265458) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (3357560155758637873102848 * t + 621766738173290957272882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (48544 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u22_r2529551_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (24119932307043622042264928256 * t + 14546538254054815994248676146) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (24119932307043622042264928256 * t + 14546538254054815994248676146) := by
    refine Or.inr (Or.inl ⟨290797794982682557415424 * t + 175377824243523533881277, ?_, ?_⟩)
    · show 24119932307043622042264928256 * t + 14546538254054815994248676146 = Row314StratifiedPrice.parent (127 + 288 * (290797794982682557415424 * t + 175377824243523533881277))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 175377824243523533881277)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 175377824243523533881277))
          = 492454744210 + 297538935552 * (144115188075855872 * t + 86914717240874986) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (6715120311517275746205696 * t + 4049835349809047137456690) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_21682,
      Row314JointInterior.PathData.b41472_21682Path,
      Row314JointInterior.b41472_21682[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (6715120311517275746205696 * t + 4049835349809047137456690) % 1207959552 = 3047461426 % 1207959552
    have h : 6715120311517275746205696 * t + 4049835349809047137456690 = 3047461426 + 1207959552 * (5559060566555523 * t + 3352624964224832) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (24119932307043622042264928256 * t + 14546538254054815994248676146) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (6715120311517275746205696 * t + 4049835349809047137456690) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (316193 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u22_r138983_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (24119932307043622042264928256 * t + 799242317617052432443622194) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (24119932307043622042264928256 * t + 799242317617052432443622194) := by
    refine Or.inr (Or.inl ⟨290797794982682557415424 * t + 9635926861702503284669, ?_, ?_⟩)
    · show 24119932307043622042264928256 * t + 799242317617052432443622194 = Row314StratifiedPrice.parent (127 + 288 * (290797794982682557415424 * t + 9635926861702503284669))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 9635926861702503284669)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 9635926861702503284669))
          = 492454744210 + 297538935552 * (144115188075855872 * t + 4775426209961962) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (6715120311517275746205696 * t + 222513407273830127422258) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (6715120311517275746205696 * t + 222513407273830127422258) % 1207959552 = 3241331506 % 1207959552
    have h : 6715120311517275746205696 * t + 222513407273830127422258 = 3241331506 + 1207959552 * (5559060566555523 * t + 184206008309976) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (24119932307043622042264928256 * t + 799242317617052432443622194) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (6715120311517275746205696 * t + 222513407273830127422258) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (17372 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u22_r481551_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (24119932307043622042264928256 * t + 2769227557256172418924004146) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (24119932307043622042264928256 * t + 2769227557256172418924004146) := by
    refine Or.inr (Or.inl ⟨290797794982682557415424 * t + 33386713412135566393277, ?_, ?_⟩)
    · show 24119932307043622042264928256 * t + 2769227557256172418924004146 = Row314StratifiedPrice.parent (127 + 288 * (290797794982682557415424 * t + 33386713412135566393277))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 33386713412135566393277)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 33386713412135566393277))
          = 492454744210 + 297538935552 * (144115188075855872 * t + 16545973063210986) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (6715120311517275746205696 * t + 770968010201002339504690) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23140,
      Row314JointInterior.PathData.b41472_23140Path,
      Row314JointInterior.b41472_23140[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (6715120311517275746205696 * t + 770968010201002339504690) % 1207959552 = 1881969202 % 1207959552
    have h : 6715120311517275746205696 * t + 770968010201002339504690 = 1881969202 + 1207959552 * (5559060566555523 * t + 638239921961394) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (24119932307043622042264928256 * t + 2769227557256172418924004146) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (6715120311517275746205696 * t + 770968010201002339504690) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (60193 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u22_r2578703_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (24119932307043622042264928256 * t + 14829193710777983440056468274) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (24119932307043622042264928256 * t + 14829193710777983440056468274) := by
    refine Or.inr (Or.inl ⟨290797794982682557415424 * t + 178785610903476845100989, ?_, ?_⟩)
    · show 24119932307043622042264928256 * t + 14829193710777983440056468274 = Row314StratifiedPrice.parent (127 + 288 * (290797794982682557415424 * t + 178785610903476845100989))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 178785610903476845100989)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 178785610903476845100989))
          = 492454744210 + 297538935552 * (144115188075855872 * t + 88603567101138922) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (6715120311517275746205696 * t + 4128528165959640212607538) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_2404,
      Row314JointInterior.PathData.b41472_2404Path,
      Row314JointInterior.b41472_2404[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (6715120311517275746205696 * t + 4128528165959640212607538) % 1207959552 = 1277989426 % 1207959552
    have h : 6715120311517275746205696 * t + 4128528165959640212607538 = 1277989426 + 1207959552 * (5559060566555523 * t + 3417770205239156) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (24119932307043622042264928256 * t + 14829193710777983440056468274) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (6715120311517275746205696 * t + 4128528165959640212607538) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (322337 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u22_r3627279_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (24119932307043622042264928256 * t + 20859176787538888950622700338) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (24119932307043622042264928256 * t + 20859176787538888950622700338) := by
    refine Or.inr (Or.inl ⟨290797794982682557415424 * t + 251485059649147484454845, ?_, ?_⟩)
    · show 24119932307043622042264928256 * t + 20859176787538888950622700338 = Row314StratifiedPrice.parent (127 + 288 * (290797794982682557415424 * t + 251485059649147484454845))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 251485059649147484454845)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 251485059649147484454845))
          = 492454744210 + 297538935552 * (144115188075855872 * t + 124632364120102890) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (6715120311517275746205696 * t + 5807308243838959149158962) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_33508,
      Row314JointInterior.PathData.b41472_33508Path,
      Row314JointInterior.b41472_33508[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (6715120311517275746205696 * t + 5807308243838959149158962) % 1207959552 = 2183959090 % 1207959552
    have h : 6715120311517275746205696 * t + 5807308243838959149158962 = 2183959090 + 1207959552 * (5559060566555523 * t + 4807535346878036) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (24119932307043622042264928256 * t + 20859176787538888950622700338) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (6715120311517275746205696 * t + 5807308243838959149158962) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (453409 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u22_r1530127_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (24119932307043622042264928256 * t + 8799210634017077929490236210) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (24119932307043622042264928256 * t + 8799210634017077929490236210) := by
    refine Or.inr (Or.inl ⟨290797794982682557415424 * t + 106086162157806205747133, ?_, ?_⟩)
    · show 24119932307043622042264928256 * t + 8799210634017077929490236210 = Row314StratifiedPrice.parent (127 + 288 * (290797794982682557415424 * t + 106086162157806205747133))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 106086162157806205747133)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (290797794982682557415424 * t + 106086162157806205747133))
          = 492454744210 + 297538935552 * (144115188075855872 * t + 52574770082174954) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (6715120311517275746205696 * t + 2449748088080321276056114) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_12772,
      Row314JointInterior.PathData.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (6715120311517275746205696 * t + 2449748088080321276056114) % 1207959552 = 1579979314 % 1207959552
    have h : 6715120311517275746205696 * t + 2449748088080321276056114 = 1579979314 + 1207959552 * (5559060566555523 * t + 2028005063600275) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (24119932307043622042264928256 * t + 8799210634017077929490236210) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (6715120311517275746205696 * t + 2449748088080321276056114) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (191265 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u23_r1320975_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (48239864614087244084529856512 * t + 7596452779106516454360204082) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (48239864614087244084529856512 * t + 7596452779106516454360204082) := by
    refine Or.inr (Or.inl ⟨581595589965365114830848 * t + 91585319964150709567421, ?_, ?_⟩)
    · show 48239864614087244084529856512 * t + 7596452779106516454360204082 = Row314StratifiedPrice.parent (127 + 288 * (581595589965365114830848 * t + 91585319964150709567421))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (581595589965365114830848 * t + 91585319964150709567421)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (581595589965365114830848 * t + 91585319964150709567421))
          = 492454744210 + 297538935552 * (288230376151711744 * t + 45388362083031018) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (13430240623034551492411392 * t + 2114893761022849701065266) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_37554,
      Row314JointInterior.PathData.b124416_37554Path,
      Row314JointInterior.b124416_37554[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (13430240623034551492411392 * t + 2114893761022849701065266) % 2415919104 = 5561070130 % 2415919104
    have h : 13430240623034551492411392 * t + 2114893761022849701065266 = 5561070130 + 2415919104 * (5559060566555523 * t + 875399245579559) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (48239864614087244084529856512 * t + 7596452779106516454360204082) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (13430240623034551492411392 * t + 2114893761022849701065266) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (165121 + 1048576 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u24_r3076287_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (96479729228174488169059713024 * t + 17690620158900960131845702450) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (96479729228174488169059713024 * t + 17690620158900960131845702450) := by
    refine Or.inr (Or.inl ⟨1163191179930730229661696 * t + 213283904307737270108093, ?_, ?_⟩)
    · show 96479729228174488169059713024 * t + 17690620158900960131845702450 = Row314StratifiedPrice.parent (127 + 288 * (1163191179930730229661696 * t + 213283904307737270108093))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1163191179930730229661696 * t + 213283904307737270108093)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (1163191179930730229661696 * t + 213283904307737270108093))
          = 492454744210 + 297538935552 * (576460752303423488 * t + 105700423157241834) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (26860481246069102984822784 * t + 4925164848728941659259954) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[12]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (26860481246069102984822784 * t + 4925164848728941659259954) % 4831838208 = 13663044658 % 4831838208
    have h : 26860481246069102984822784 * t + 4925164848728941659259954 = 13663044658 + 4831838208 * (5559060566555523 * t + 1019314934960862) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (96479729228174488169059713024 * t + 17690620158900960131845702450) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (26860481246069102984822784 * t + 4925164848728941659259954) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (384535 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u24_r7943903_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (96479729228174488169059713024 * t + 45682527377996773728304481074) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (96479729228174488169059713024 * t + 45682527377996773728304481074) := by
    refine Or.inr (Or.inl ⟨1163191179930730229661696 * t + 550763495587345362272189, ?_, ?_⟩)
    · show 96479729228174488169059713024 * t + 45682527377996773728304481074 = Row314StratifiedPrice.parent (127 + 288 * (1163191179930730229661696 * t + 550763495587345362272189))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1163191179930730229661696 * t + 550763495587345362272189)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (1163191179930730229661696 * t + 550763495587345362272189))
          = 492454744210 + 297538935552 * (576460752303423488 * t + 272950435393132522) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (26860481246069102984822784 * t + 12718264030444543508492338) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_4274,
      Row314JointInterior.PathData.b13824_4274Path,
      Row314JointInterior.b13824_4274[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (26860481246069102984822784 * t + 12718264030444543508492338) % 4831838208 = 11157647410 % 4831838208
    have h : 26860481246069102984822784 * t + 12718264030444543508492338 = 11157647410 + 4831838208 * (5559060566555523 * t + 2632179200327341) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (96479729228174488169059713024 * t + 45682527377996773728304481074) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (26860481246069102984822784 * t + 12718264030444543508492338) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (992987 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u24_r3738127_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (96479729228174488169059713024 * t + 21496623729003115534137148210) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (96479729228174488169059713024 * t + 21496623729003115534137148210) := by
    refine Or.inr (Or.inl ⟨1163191179930730229661696 * t + 259170328522896358195133, ?_, ?_⟩)
    · show 96479729228174488169059713024 * t + 21496623729003115534137148210 = Row314StratifiedPrice.parent (127 + 288 * (1163191179930730229661696 * t + 259170328522896358195133))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1163191179930730229661696 * t + 259170328522896358195133)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (1163191179930730229661696 * t + 259170328522896358195133))
          = 492454744210 + 297538935552 * (576460752303423488 * t + 128441072398718954) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (26860481246069102984822784 * t + 5984776938595244573848114) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_75954,
      Row314JointInterior.PathData.b124416_75954Path,
      Row314JointInterior.b124416_75954[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (26860481246069102984822784 * t + 5984776938595244573848114) % 4831838208 = 7781610034 % 4831838208
    have h : 26860481246069102984822784 * t + 5984776938595244573848114 = 7781610034 + 4831838208 * (5559060566555523 * t + 1238612859322635) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (96479729228174488169059713024 * t + 21496623729003115534137148210) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (26860481246069102984822784 * t + 5984776938595244573848114) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (467265 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class4_u24_r11180743_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (96479729228174488169059713024 * t + 64296428918927301790000726834) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (96479729228174488169059713024 * t + 64296428918927301790000726834) := by
    refine Or.inr (Or.inl ⟨1163191179930730229661696 * t + 775178782298023989559229, ?_, ?_⟩)
    · show 96479729228174488169059713024 * t + 64296428918927301790000726834 = Row314StratifiedPrice.parent (127 + 288 * (1163191179930730229661696 * t + 775178782298023989559229))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1163191179930730229661696 * t + 775178782298023989559229)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (1163191179930730229661696 * t + 775178782298023989559229))
          = 492454744210 + 297538935552 * (576460752303423488 * t + 384167410932209642) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (26860481246069102984822784 * t + 17900475436468422279880498) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (26860481246069102984822784 * t + 17900475436468422279880498) % 14495514624 = 34422054706 % 14495514624
    have h : 26860481246069102984822784 * t + 17900475436468422279880498 = 34422054706 + 14495514624 * (1853020188851841 * t + 1234897545950583) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (96479729228174488169059713024 * t + 64296428918927301790000726834) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (26860481246069102984822784 * t + 17900475436468422279880498) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (1397592 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest4
