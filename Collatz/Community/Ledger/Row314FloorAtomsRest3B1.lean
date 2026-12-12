import Collatz.Community.Ledger.Row314FloorAtomsRest3
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 3 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest3B1
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class3_u25_r29316730_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (21439939828483219593124380672 * t + 18732218019081279754526769970) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (21439939828483219593124380672 * t + 18732218019081279754526769970) := by
    refine Or.inr (Or.inl ⟨258486928873495606591488 * t + 225841748879741509386173, ?_, ?_⟩)
    · show 21439939828483219593124380672 * t + 18732218019081279754526769970 = Row314StratifiedPrice.parent (127 + 288 * (258486928873495606591488 * t + 225841748879741509386173))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 225841748879741509386173)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 225841748879741509386173))
          = 15176431954 + 8264970432 * (4611686018427387904 * t + 4029260745310693447) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (5968995832459800663293952 * t + 5215151356911936864852274) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (5968995832459800663293952 * t + 5215151356911936864852274) % 9663676416 = 21848725810 % 9663676416
    have h : 5968995832459800663293952 * t + 5215151356911936864852274 = 21848725810 + 9663676416 * (617673396283947 * t + 539665354303179) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (21439939828483219593124380672 * t + 18732218019081279754526769970) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (5968995832459800663293952 * t + 5215151356911936864852274) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (3664591 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u25_r27413242_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (21439939828483219593124380672 * t + 17515965328997303166966678322) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (21439939828483219593124380672 * t + 17515965328997303166966678322) := by
    refine Or.inr (Or.inl ⟨258486928873495606591488 * t + 211178208538258381160381, ?_, ?_⟩)
    · show 21439939828483219593124380672 * t + 17515965328997303166966678322 = Row314StratifiedPrice.parent (127 + 288 * (258486928873495606591488 * t + 211178208538258381160381))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 211178208538258381160381)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 211178208538258381160381))
          = 15176431954 + 8264970432 * (4611686018427387904 * t + 3767647346644183111) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (5968995832459800663293952 * t + 4876539994361164405197106) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_23730,
      Row314JointInterior.PathData.b124416_23730Path,
      Row314JointInterior.b124416_23730[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (5968995832459800663293952 * t + 4876539994361164405197106) % 9663676416 = 11506862386 % 9663676416
    have h : 5968995832459800663293952 * t + 4876539994361164405197106 = 11506862386 + 9663676416 * (617673396283947 * t + 504625753640420) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (21439939828483219593124380672 * t + 17515965328997303166966678322) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (5968995832459800663293952 * t + 4876539994361164405197106) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (3426655 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u25_r9747418_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (21439939828483219593124380672 * t + 6228210448194232374843392818) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (21439939828483219593124380672 * t + 6228210448194232374843392818) := by
    refine Or.inr (Or.inl ⟨258486928873495606591488 * t + 75089342787835556216765, ?_, ?_⟩)
    · show 21439939828483219593124380672 * t + 6228210448194232374843392818 = Row314StratifiedPrice.parent (127 + 288 * (258486928873495606591488 * t + 75089342787835556216765))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 75089342787835556216765)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 75089342787835556216765))
          = 15176431954 + 8264970432 * (4611686018427387904 * t + 1339674983863642183) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (5968995832459800663293952 * t + 1733967655989639427726642) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103602,
      Row314JointInterior.PathData.b124416_103602Path,
      Row314JointInterior.b124416_103602[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (5968995832459800663293952 * t + 1733967655989639427726642) % 260919263232 = 739108265266 % 260919263232
    have h : 5968995832459800663293952 * t + 1733967655989639427726642 = 739108265266 + 260919263232 * (22876792454961 * t + 6645609965743) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (21439939828483219593124380672 * t + 6228210448194232374843392818) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (5968995832459800663293952 * t + 1733967655989639427726642) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (1218427 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_direct5_r2296810_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (21439939828483219593124380672 * t + 1467569969892716087329145650) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (21439939828483219593124380672 * t + 1467569969892716087329145650) := by
    refine Or.inr (Or.inl ⟨258486928873495606591488 * t + 17693503687942661160893, ?_, ?_⟩)
    · show 21439939828483219593124380672 * t + 1467569969892716087329145650 = Row314StratifiedPrice.parent (127 + 288 * (258486928873495606591488 * t + 17693503687942661160893))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 17693503687942661160893)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 17693503687942661160893))
          = 15176431954 + 8264970432 * (4611686018427387904 * t + 315671217613531207) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (5968995832459800663293952 * t + 408579459840419840271154) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 5968995832459800663293952 * t + 408579459840419840271154 = 14296163122 + 9663676416 * (617673396283947 * t + 42279919385952) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate5 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (21439939828483219593124380672 * t + 1467569969892716087329145650) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (5968995832459800663293952 * t + 408579459840419840271154) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (287101 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u26_r36995434_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 23638602717255679256285659954) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 23638602717255679256285659954) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 284994727976172830539709, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 23638602717255679256285659954 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 284994727976172830539709))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 284994727976172830539709)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 284994727976172830539709))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 5084613787091953735) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 6581115536388806006682418) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[21]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 6581115536388806006682418) % 19327352832 = 43697451826 % 19327352832
    have h : 11937991664919601326587904 * t + 6581115536388806006682418 = 43697451826 + 19327352832 * (617673396283947 * t + 340507859177306) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 23638602717255679256285659954) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 6581115536388806006682418) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (4624429 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u26_r45396362_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 29006459661560976303484289842) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 29006459661560976303484289842) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 349711367447446184214461, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 29006459661560976303484289842 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 349711367447446184214461))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 349711367447446184214461)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 349711367447446184214461))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 6239228539605575751) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 8075556098541515021893426) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 8075556098541515021893426) % 19327352832 = 50139905842 % 19327352832
    have h : 11937991664919601326587904 * t + 8075556098541515021893426 = 50139905842 + 19327352832 * (617673396283947 * t + 417830427619187) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 29006459661560976303484289842) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 8075556098541515021893426) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (5674545 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u26_r44003834_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 28116689972433826697328706354) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 28116689972433826697328706354) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 338984012977838381285309, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 28116689972433826697328706354 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 338984012977838381285309))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 338984012977838381285309)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 338984012977838381285309))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 6047840948605118535) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 7827839378777533283264818) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 7827839378777533283264818) % 19327352832 = 19576613170 % 19327352832
    have h : 11937991664919601326587904 * t + 7827839378777533283264818 = 19576613170 + 19327352832 * (617673396283947 * t + 405013529106639) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 28116689972433826697328706354) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 7827839378777533283264818) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (5500479 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u26_r37016554_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 23652097552429094368715719474) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 23652097552429094368715719474) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 285157426124000462585789, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 23652097552429094368715719474 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 285157426124000462585789))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 285157426124000462585789)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 285157426124000462585789))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 5087516497789282375) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 6584872571882106891346738) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_7858,
      Row314JointInterior.PathData.b41472_7858Path,
      Row314JointInterior.b41472_7858[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 6584872571882106891346738) % 19327352832 = 22989579058 % 19327352832
    have h : 11937991664919601326587904 * t + 6584872571882106891346738 = 22989579058 + 19327352832 * (617673396283947 * t + 340702248731115) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 23652097552429094368715719474) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 6584872571882106891346738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (4627069 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u26_r58664978_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 37484574524219050897768694578) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 37484574524219050897768694578) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 451926293935897122127805, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 37484574524219050897768694578 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 451926293935897122127805))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 451926293935897122127805)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 451926293935897122127805))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 8062853236667410503) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 10435909377849280697610802) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 10435909377849280697610802) % 57982058496 = 163956535858 % 57982058496
    have h : 11937991664919601326587904 * t + 10435909377849280697610802 = 163956535858 + 57982058496 * (205891132094649 * t + 179985147967264) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 37484574524219050897768694578) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 10435909377849280697610802) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (7333122 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u26_r39136146_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 25006432054081049150242931506) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 25006432054081049150242931506) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 301485725960660797046717, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 25006432054081049150242931506 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 301485725960660797046717))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 301485725960660797046717)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 301485725960660797046717))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 5378831004056905799) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 6961926661622476622758450) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 6961926661622476622758450) % 173946175488 = 356731552306 % 173946175488
    have h : 11937991664919601326587904 * t + 6961926661622476622758450 = 356731552306 + 173946175488 * (68630377364883 * t + 40023453473988) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 25006432054081049150242931506) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 6961926661622476622758450) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (4892018 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u26_r33280266_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 21264758976652162380501599026) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 21264758976652162380501599026) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 256374891211566386724797, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 21264758976652162380501599026 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 256374891211566386724797))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 256374891211566386724797)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 256374891211566386724797))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 4574004985199290439) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 5920224530727079629950770) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_65202,
      Row314JointInterior.PathData.b124416_65202Path,
      Row314JointInterior.b124416_65202[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 5920224530727079629950770) % 173946175488 = 439051751218 % 173946175488
    have h : 11937991664919601326587904 * t + 5920224530727079629950770 = 439051751218 + 173946175488 * (68630377364883 * t + 34034807112704) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 21264758976652162380501599026) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 5920224530727079629950770) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (4160033 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_direct0_r7162634_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 4576636866807839952143631154) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 4576636866807839952143631154) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 55177431361012730904509, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 4576636866807839952143631154 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 55177431361012730904509))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 55177431361012730904509)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 55177431361012730904509))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 984424975952472135) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 1274160590150802596941618) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 11937991664919601326587904 * t + 1274160590150802596941618 = 31129325362 + 19327352832 * (617673396283947 * t + 65925251182933) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate0 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 4576636866807839952143631154) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 1274160590150802596941618) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (895329 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_direct7_r59377770_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 37940020099641821012316373810) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 37940020099641821012316373810) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 457417294796993405337533, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 37940020099641821012316373810 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 457417294796993405337533))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 457417294796993405337533)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 457417294796993405337533))
          = 15176431954 + 8264970432 * (9223372036854775808 * t + 8160818623190624327) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 10562707902628680516817714) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 11937991664919601326587904 * t + 10562707902628680516817714 = 83629495090 + 57982058496 * (205891132094649 * t + 182172005903469) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate7 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 37940020099641821012316373810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 10562707902628680516817714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (7422221 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r133478506_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 85287426280927212328138294066) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 85287426280927212328138294066) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 1028253113919357787520957, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 85287426280927212328138294066 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 1028253113919357787520957))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 1028253113919357787520957)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 1028253113919357787520957))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 18345146230535579719) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 23744483245039600170095410) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 23744483245039600170095410) % 38654705664 = 39153226546 % 38654705664
    have h : 23875983329839202653175808 * t + 23744483245039600170095410 = 39153226546 + 38654705664 * (617673396283947 * t + 614271479685676) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 85287426280927212328138294066) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 23744483245039600170095410) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (16684813 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r102257274_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 65338307921507067560857420594) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 65338307921507067560857420594) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 787740016414774637838269, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 65338307921507067560857420594 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 787740016414774637838269))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 787740016414774637838269)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 787740016414774637838269))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 14054132778349062215) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 18190540216224194587236658) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_9394,
      Row314JointInterior.PathData.b41472_9394Path,
      Row314JointInterior.b41472_9394[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 18190540216224194587236658) % 38654705664 = 47410813234 % 38654705664
    have h : 23875983329839202653175808 * t + 18190540216224194587236658 = 47410813234 + 38654705664 * (617673396283947 * t + 470590576328341) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 65338307921507067560857420594) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 18190540216224194587236658) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (12782159 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r32899906_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 21021724151530942107589788466) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 21021724151530942107589788466) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 253444783848511551258557, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 21021724151530942107589788466 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 253444783848511551258557))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 253444783848511551258557)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 253444783848511551258557))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 4521728704856680519) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 5852562313860037750645810) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 5852562313860037750645810) % 38654705664 = 103722607666 % 38654705664
    have h : 23875983329839202653175808 * t + 5852562313860037750645810 = 103722607666 + 38654705664 * (617673396283947 * t + 151406205617821) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 21021724151530942107589788466) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 5852562313860037750645810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (4112488 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r89062794_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 56907562997315673969182622514) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 56907562997315673969182622514) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 686096197402050467413949, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 56907562997315673969182622514 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 686096197402050467413949))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 686096197402050467413949)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 686096197402050467413949))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 12240697255541827655) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 15843374985369618039619378) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_29874,
      Row314JointInterior.PathData.b41472_29874Path,
      Row314JointInterior.b41472_29874[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 15843374985369618039619378) % 38654705664 = 105154264882 % 38654705664
    have h : 23875983329839202653175808 * t + 15843374985369618039619378 = 105154264882 + 38654705664 * (617673396283947 * t + 409869243943689) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 56907562997315673969182622514) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 15843374985369618039619378) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (11132849 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r67615658_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 43203701005752345335528407858) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 43203701005752345335528407858) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 520877953869506478292925, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 43203701005752345335528407858 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 520877953869506478292925))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 520877953869506478292925)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 520877953869506478292925))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 9293025328730171463) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 12028145289268710732991282) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_17586,
      Row314JointInterior.PathData.b41472_17586Path,
      Row314JointInterior.b41472_17586[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 12028145289268710732991282) % 38654705664 = 93701016370 % 38654705664
    have h : 23875983329839202653175808 * t + 12028145289268710732991282 = 93701016370 + 38654705664 * (617673396283947 * t + 311168978851408) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 43203701005752345335528407858) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 12028145289268710732991282) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (8451957 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r81678434_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 52189252341010767736984027954) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 52189252341010767736984027954) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 629210700484794171211709, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 52189252341010767736984027954 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 629210700484794171211709))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 629210700484794171211709)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 629210700484794171211709))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 11225798545081329735) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 14529771641841619901370418) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20146,
      Row314JointInterior.PathData.b124416_20146Path,
      Row314JointInterior.b124416_20146[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 14529771641841619901370418) % 38654705664 = 44913938482 % 38654705664
    have h : 23875983329839202653175808 * t + 14529771641841619901370418 = 44913938482 + 38654705664 * (617673396283947 * t + 375886231501524) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 52189252341010767736984027954) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 14529771641841619901370418) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (10209804 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r47036818_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 30054645425256045511655015218) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 30054645425256045511655015218) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 362348637939526011666365, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 30054645425256045511655015218 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 362348637939526011666365))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 362348637939526011666365)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 362348637939526011666365))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 6464691095462438983) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 8367376714886136047125042) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_44722,
      Row314JointInterior.PathData.b124416_44722Path,
      Row314JointInterior.b124416_44722[7]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 8367376714886136047125042) % 38654705664 = 91204141618 % 38654705664
    have h : 23875983329839202653175808 * t + 8367376714886136047125042 = 91204141618 + 38654705664 * (617673396283947 * t + 216464634024591) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 30054645425256045511655015218) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 8367376714886136047125042) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (5879602 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class3_u27_r77354410_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 49426373971413650875702035250) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 49426373971413650875702035250) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 595900534956279548559293, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 49426373971413650875702035250 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 595900534956279548559293))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 595900534956279548559293)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 595900534956279548559293))
          = 15176431954 + 8264970432 * (18446744073709551616 * t + 10631509211733518407) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 13760571280009950180264754) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 13760571280009950180264754) % 38654705664 = 87545465650 % 38654705664
    have h : 23875983329839202653175808 * t + 13760571280009950180264754 = 87545465650 + 38654705664 * (617673396283947 * t + 355986963129961) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 49426373971413650875702035250) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 13760571280009950180264754) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (9669301 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest3B1
