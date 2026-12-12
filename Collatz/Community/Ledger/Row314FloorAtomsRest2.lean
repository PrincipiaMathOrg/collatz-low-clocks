import Collatz.Community.Ledger.Row314FloorAtoms
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

/-! Remaining JointInterior Floor atoms (u <= 24) for cell-18 class 2
price-1 helper, extending Row314FloorAtoms (n-50219b513d). Each atom
z = r mod 2^u gives Floor(d) via a JointInterior receipt gate and
Floor(B) via clause 2 with a CompanionBook Foot gate; both rows not
Raised. Hence unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest2
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class2_u20_r1009969_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (669998119640100612285136896 * t + 645329916374502742300541746) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (669998119640100612285136896 * t + 645329916374502742300541746) := by
    refine Or.inr (Or.inl ⟨8077716527296737705984 * t + 7780308598265127583677, ?_, ?_⟩)
    · show 669998119640100612285136896 * t + 645329916374502742300541746 = Row314StratifiedPrice.parent (127 + 288 * (8077716527296737705984 * t + 7780308598265127583677))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 7780308598265127583677)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 7780308598265127583677))
          = 21625767442 + 16529940864 * (72057594037927936 * t + 69404554686843835) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (186531119764368770727936 * t + 179663357836650626666290) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_37042,
      Row314JointInterior.PathData.b41472_37042Path,
      Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (186531119764368770727936 * t + 179663357836650626666290) % 301989888 = 571723570 % 301989888
    have h : 186531119764368770727936 * t + 179663357836650626666290 = 571723570 + 301989888 * (617673396283947 * t + 594931701278190) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (669998119640100612285136896 * t + 645329916374502742300541746) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (186531119764368770727936 * t + 179663357836650626666290) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (126246 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u20_r466377_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (669998119640100612285136896 * t + 297996372738751426198225714) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (669998119640100612285136896 * t + 297996372738751426198225714) := by
    refine Or.inr (Or.inl ⟨8077716527296737705984 * t + 3592741762378851106749, ?_, ?_⟩)
    · show 669998119640100612285136896 * t + 297996372738751426198225714 = Row314StratifiedPrice.parent (127 + 288 * (8077716527296737705984 * t + 3592741762378851106749))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 3592741762378851106749)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 3592741762378851106749))
          = 21625767442 + 16529940864 * (72057594037927936 * t + 32049196888968123) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (186531119764368770727936 * t + 82963810588809031190578) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_22194,
      Row314JointInterior.PathData.b41472_22194Path,
      Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (186531119764368770727936 * t + 82963810588809031190578) % 301989888 = 463603762 % 301989888
    have h : 186531119764368770727936 * t + 82963810588809031190578 = 463603762 + 301989888 * (617673396283947 * t + 274723803297707) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (669998119640100612285136896 * t + 297996372738751426198225714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (186531119764368770727936 * t + 82963810588809031190578) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (58297 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u20_r19745_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (669998119640100612285136896 * t + 12616390580951308070273842) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (669998119640100612285136896 * t + 12616390580951308070273842) := by
    refine Or.inr (Or.inl ⟨8077716527296737705984 * t + 152107332428521750461, ?_, ?_⟩)
    · show 669998119640100612285136896 * t + 12616390580951308070273842 = Row314StratifiedPrice.parent (127 + 288 * (8077716527296737705984 * t + 152107332428521750461))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 152107332428521750461)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (8077716527296737705984 * t + 152107332428521750461))
          = 21625767442 + 16529940864 * (72057594037927936 * t + 1356879555414971) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (186531119764368770727936 * t + 3512471742030588037426) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103090,
      Row314JointInterior.PathData.b124416_103090Path,
      Row314JointInterior.b124416_103090[20]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (186531119764368770727936 * t + 3512471742030588037426) % 8153726976 = 23063578930 % 8153726976
    have h : 186531119764368770727936 * t + 3512471742030588037426 = 23063578930 + 8153726976 * (22876792454961 * t + 430781132646) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (669998119640100612285136896 * t + 12616390580951308070273842) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (186531119764368770727936 * t + 3512471742030588037426) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (2468 + 131072 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u21_r817857_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1339996239280201224570273792 * t + 522578033096324518855295794) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1339996239280201224570273792 * t + 522578033096324518855295794) := by
    refine Or.inr (Or.inl ⟨16155433054593475411968 * t + 6300371733896659419069, ?_, ?_⟩)
    · show 1339996239280201224570273792 * t + 522578033096324518855295794 = Row314StratifiedPrice.parent (127 + 288 * (16155433054593475411968 * t + 6300371733896659419069))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (16155433054593475411968 * t + 6300371733896659419069)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (16155433054593475411968 * t + 6300371733896659419069))
          = 21625767442 + 16529940864 * (144115188075855872 * t + 56202718572137403) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (373062239528737541455872 * t + 145488566042662958359858) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (373062239528737541455872 * t + 145488566042662958359858) % 603979776 = 1620665650 % 603979776
    have h : 373062239528737541455872 * t + 145488566042662958359858 = 1620665650 + 603979776 * (617673396283947 * t + 240883174940383) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1339996239280201224570273792 * t + 522578033096324518855295794) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (373062239528737541455872 * t + 145488566042662958359858) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (102232 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u21_r1436401_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1339996239280201224570273792 * t + 917802906557729694183834418) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1339996239280201224570273792 * t + 917802906557729694183834418) := by
    refine Or.inr (Or.inl ⟨16155433054593475411968 * t + 11065332110312134623165, ?_, ?_⟩)
    · show 1339996239280201224570273792 * t + 917802906557729694183834418 = Row314StratifiedPrice.parent (127 + 288 * (16155433054593475411968 * t + 11065332110312134623165))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (16155433054593475411968 * t + 11065332110312134623165)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (16155433054593475411968 * t + 11065332110312134623165))
          = 21625767442 + 16529940864 * (144115188075855872 * t + 98708738590329787) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (373062239528737541455872 * t + 255521319933207579752242) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_60594,
      Row314JointInterior.PathData.b124416_60594Path,
      Row314JointInterior.b124416_60594[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (373062239528737541455872 * t + 255521319933207579752242) % 603979776 = 1502115634 % 603979776
    have h : 373062239528737541455872 * t + 255521319933207579752242 = 1502115634 + 603979776 * (617673396283947 * t + 423062708532158) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1339996239280201224570273792 * t + 917802906557729694183834418) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (373062239528737541455872 * t + 255521319933207579752242) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (179550 + 262144 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u22_r1832761_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 1171061091658809900754780978) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 1171061091658809900754780978) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 14118695645963661033405, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 1171061091658809900754780978 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 14118695645963661033405))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 14118695645963661033405)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 14118695645963661033405))
          = 21625767442 + 16529940864 * (288230376151711744 * t + 125946390389410747) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 326029775810325886833202) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_21682,
      Row314JointInterior.PathData.b41472_21682Path,
      Row314JointInterior.b41472_21682[10]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 326029775810325886833202) % 1207959552 = 3047461426 % 1207959552
    have h : 746124479057475082911744 * t + 326029775810325886833202 = 3047461426 + 1207959552 * (617673396283947 * t + 269901235741313) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 1171061091658809900754780978) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 326029775810325886833202) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (229095 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u22_r1289169_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 823727548023058584652464946) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 823727548023058584652464946) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 9931128810077384556477, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 823727548023058584652464946 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 9931128810077384556477))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 9931128810077384556477)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 9931128810077384556477))
          = 21625767442 + 16529940864 * (288230376151711744 * t + 88591032591535035) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 229330228562484291357490) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 229330228562484291357490) % 1207959552 = 3241331506 % 1207959552
    have h : 746124479057475082911744 * t + 229330228562484291357490 = 3241331506 + 1207959552 * (617673396283947 * t + 189849261246192) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 823727548023058584652464946) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 229330228562484291357490) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (161146 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u22_r177977_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 113720309101776121992299314) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 113720309101776121992299314) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 1371049251323496841149, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 113720309101776121992299314 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 1371049251323496841149))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 1371049251323496841149)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 1371049251323496841149))
          = 21625767442 + 16529940864 * (288230376151711744 * t + 12230499798305723) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 31660352432181420528178) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_23140,
      Row314JointInterior.PathData.b41472_23140Path,
      Row314JointInterior.b41472_23140[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 31660352432181420528178) % 1207959552 = 1881969202 % 1207959552
    have h : 746124479057475082911744 * t + 31660352432181420528178 = 1881969202 + 1207959552 * (617673396283947 * t + 26209778613663) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 113720309101776121992299314) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 31660352432181420528178) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (22247 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u22_r2275129_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 1453716548381977346562573106) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 1453716548381977346562573106) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 17526482305916972253117, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 1453716548381977346562573106 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 17526482305916972253117))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 17526482305916972253117)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 17526482305916972253117))
          = 21625767442 + 16529940864 * (288230376151711744 * t + 156345687874161595) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 404722591960918961984050) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_2404,
      Row314JointInterior.PathData.b41472_2404Path,
      Row314JointInterior.b41472_2404[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 404722591960918961984050) % 1207959552 = 1277989426 % 1207959552
    have h : 746124479057475082911744 * t + 404722591960918961984050 = 1277989426 + 1207959552 * (617673396283947 * t + 335046476755637) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 1453716548381977346562573106) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 404722591960918961984050) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (284391 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u22_r3323705_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 2123714668022077958847710002) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 2123714668022077958847710002) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 25604198833213709959101, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 2123714668022077958847710002 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 25604198833213709959101))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 25604198833213709959101)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 25604198833213709959101))
          = 21625767442 + 16529940864 * (288230376151711744 * t + 228403281912089531) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 591253711725287732711986) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_33508,
      Row314JointInterior.PathData.b41472_33508Path,
      Row314JointInterior.b41472_33508[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 591253711725287732711986) % 1207959552 = 2183959090 % 1207959552
    have h : 746124479057475082911744 * t + 591253711725287732711986 = 2183959090 + 1207959552 * (617673396283947 * t + 489464825826623) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 2123714668022077958847710002) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 591253711725287732711986) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (415463 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u22_r1226553_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (2679992478560402449140547584 * t + 783718428741876734277436210) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (2679992478560402449140547584 * t + 783718428741876734277436210) := by
    refine Or.inr (Or.inl ⟨32310866109186950823936 * t + 9448765778620234547133, ?_, ?_⟩)
    · show 2679992478560402449140547584 * t + 783718428741876734277436210 = Row314StratifiedPrice.parent (127 + 288 * (32310866109186950823936 * t + 9448765778620234547133))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 9448765778620234547133)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (32310866109186950823936 * t + 9448765778620234547133))
          = 21625767442 + 16529940864 * (288230376151711744 * t + 84288093836233659) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (746124479057475082911744 * t + 218191472196550191256114) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_12772,
      Row314JointInterior.PathData.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (746124479057475082911744 * t + 218191472196550191256114) % 1207959552 = 1579979314 % 1207959552
    have h : 746124479057475082911744 * t + 218191472196550191256114 = 1579979314 + 1207959552 * (617673396283947 * t + 180628127684650) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (2679992478560402449140547584 * t + 783718428741876734277436210) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (746124479057475082911744 * t + 218191472196550191256114) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (153319 + 524288 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u23_r3538489_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (5359984957120804898281095168 * t + 2260953052391717708287951666) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (5359984957120804898281095168 * t + 2260953052391717708287951666) := by
    refine Or.inr (Or.inl ⟨64621732218373901647872 * t + 27258789694151689191357, ?_, ?_⟩)
    · show 5359984957120804898281095168 * t + 2260953052391717708287951666 = Row314StratifiedPrice.parent (127 + 288 * (64621732218373901647872 * t + 27258789694151689191357))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (64621732218373901647872 * t + 27258789694151689191357)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (64621732218373901647872 * t + 27258789694151689191357))
          = 21625767442 + 16529940864 * (576460752303423488 * t + 243163126003354555) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (1492248958114950165823488 * t + 629461624196553699177010) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_37554,
      Row314JointInterior.PathData.b124416_37554Path,
      Row314JointInterior.b124416_37554[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (1492248958114950165823488 * t + 629461624196553699177010) % 2415919104 = 5561070130 % 2415919104
    have h : 1492248958114950165823488 * t + 629461624196553699177010 = 5561070130 + 2415919104 * (617673396283947 * t + 260547475763720) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (5359984957120804898281095168 * t + 2260953052391717708287951666) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (1492248958114950165823488 * t + 629461624196553699177010) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (442311 + 1048576 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u24_r10947689_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (10719969914241609796562190336 * t + 6995135475065356487492354866) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (10719969914241609796562190336 * t + 6995135475065356487492354866) := by
    refine Or.inr (Or.inl ⟨129243464436747803295744 * t + 84335641819364348084157, ?_, ?_⟩)
    · show 10719969914241609796562190336 * t + 6995135475065356487492354866 = Row314StratifiedPrice.parent (127 + 288 * (129243464436747803295744 * t + 84335641819364348084157))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 84335641819364348084157)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 84335641819364348084157))
          = 21625767442 + 16529940864 * (1152921504606846976 * t + 752319473035725755) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2984497916229900331646976 * t + 1947483753787695491548210) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[12]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2984497916229900331646976 * t + 1947483753787695491548210) % 4831838208 = 13663044658 % 4831838208
    have h : 2984497916229900331646976 * t + 1947483753787695491548210 = 13663044658 + 4831838208 * (617673396283947 * t + 403052351910969) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (10719969914241609796562190336 * t + 6995135475065356487492354866) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2984497916229900331646976 * t + 1947483753787695491548210) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (1368461 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u24_r4424585_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (10719969914241609796562190336 * t + 2827132951436340694264562482) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (10719969914241609796562190336 * t + 2827132951436340694264562482) := by
    refine Or.inr (Or.inl ⟨129243464436747803295744 * t + 34084839788729030361021, ?_, ?_⟩)
    · show 10719969914241609796562190336 * t + 2827132951436340694264562482 = Row314StratifiedPrice.parent (127 + 288 * (129243464436747803295744 * t + 34084839788729030361021))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 34084839788729030361021)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 34084839788729030361021))
          = 21625767442 + 16529940864 * (1152921504606846976 * t + 304055179461217211) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2984497916229900331646976 * t + 787089186813596345839666) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_4274,
      Row314JointInterior.PathData.b13824_4274Path,
      Row314JointInterior.b13824_4274[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2984497916229900331646976 * t + 787089186813596345839666) % 4831838208 = 11157647410 % 4831838208
    have h : 2984497916229900331646976 * t + 787089186813596345839666 = 11157647410 + 4831838208 * (617673396283947 * t + 162896428425607) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (10719969914241609796562190336 * t + 2827132951436340694264562482) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2984497916229900331646976 * t + 787089186813596345839666) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (553073 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u24_r127033_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (10719969914241609796562190336 * t + 81169130925902093221610290) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (10719969914241609796562190336 * t + 81169130925902093221610290) := by
    refine Or.inr (Or.inl ⟨129243464436747803295744 * t + 978601597775632875453, ?_, ?_⟩)
    · show 10719969914241609796562190336 * t + 81169130925902093221610290 = Row314StratifiedPrice.parent (127 + 288 * (129243464436747803295744 * t + 978601597775632875453))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 978601597775632875453)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 978601597775632875453))
          = 21625767442 + 16529940864 * (1152921504606846976 * t + 8729654775466939) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2984497916229900331646976 * t + 22597927424098074489394) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_75954,
      Row314JointInterior.PathData.b124416_75954Path,
      Row314JointInterior.b124416_75954[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2984497916229900331646976 * t + 22597927424098074489394) % 4831838208 = 7781610034 % 4831838208
    have h : 2984497916229900331646976 * t + 22597927424098074489394 = 7781610034 + 4831838208 * (617673396283947 * t + 4676879988795) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (10719969914241609796562190336 * t + 81169130925902093221610290) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2984497916229900331646976 * t + 22597927424098074489394) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (15879 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u24_r1713_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (10719969914241609796562190336 * t + 1094663883649162836427570) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (10719969914241609796562190336 * t + 1094663883649162836427570) := by
    refine Or.inr (Or.inl ⟨129243464436747803295744 * t + 13197625912051056573, ?_, ?_⟩)
    · show 10719969914241609796562190336 * t + 1094663883649162836427570 = Row314StratifiedPrice.parent (127 + 288 * (129243464436747803295744 * t + 13197625912051056573))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 13197625912051056573)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (129243464436747803295744 * t + 13197625912051056573))
          = 21625767442 + 16529940864 * (1152921504606846976 * t + 117729950911419) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (2984497916229900331646976 * t + 304760377674453933874) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_15538,
      Row314JointInterior.PathData.b41472_15538Path,
      Row314JointInterior.b41472_15538[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (2984497916229900331646976 * t + 304760377674453933874) % 14495514624 = 34422054706 % 14495514624
    have h : 2984497916229900331646976 * t + 304760377674453933874 = 34422054706 + 14495514624 * (205891132094649 * t + 21024460707) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (10719969914241609796562190336 * t + 1094663883649162836427570) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (2984497916229900331646976 * t + 304760377674453933874) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (214 + 2097152 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest2
