import Collatz.Community.Ledger.Row314FloorAtomsRest2
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 2 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest2B1
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class2_u25_r20608161_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (21439939828483219593124380672 * t + 13167790652025197302238659378) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (21439939828483219593124380672 * t + 13167790652025197302238659378) := by
    refine Or.inr (Or.inl ⟨258486928873495606591488 * t + 158755192081708107907005, ?_, ?_⟩)
    · show 21439939828483219593124380672 * t + 13167790652025197302238659378 = Row314StratifiedPrice.parent (127 + 288 * (258486928873495606591488 * t + 158755192081708107907005))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 158755192081708107907005)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 158755192081708107907005))
          = 21625767442 + 16529940864 * (2305843009213693952 * t + 1416182053898505147) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (5968995832459800663293952 * t + 3665984520172136015927602) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (5968995832459800663293952 * t + 3665984520172136015927602) % 9663676416 = 21848725810 % 9663676416
    have h : 5968995832459800663293952 * t + 3665984520172136015927602 = 21848725810 + 9663676416 * (617673396283947 * t + 379357126869687) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (21439939828483219593124380672 * t + 13167790652025197302238659378) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (5968995832459800663293952 * t + 3665984520172136015927602) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (2576020 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u25_r18704673_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (21439939828483219593124380672 * t + 11951537961941220714678567730) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (21439939828483219593124380672 * t + 11951537961941220714678567730) := by
    refine Or.inr (Or.inl ⟨258486928873495606591488 * t + 144091651740224979681213, ?_, ?_⟩)
    · show 21439939828483219593124380672 * t + 11951537961941220714678567730 = Row314StratifiedPrice.parent (127 + 288 * (258486928873495606591488 * t + 144091651740224979681213))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 144091651740224979681213)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 144091651740224979681213))
          = 21625767442 + 16529940864 * (2305843009213693952 * t + 1285375354565249979) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (5968995832459800663293952 * t + 3327373157621363556272434) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_23730,
      Row314JointInterior.PathData.b124416_23730Path,
      Row314JointInterior.b124416_23730[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (5968995832459800663293952 * t + 3327373157621363556272434) % 9663676416 = 11506862386 % 9663676416
    have h : 5968995832459800663293952 * t + 3327373157621363556272434 = 11506862386 + 9663676416 * (617673396283947 * t + 344317526206928) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (21439939828483219593124380672 * t + 11951537961941220714678567730) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (5968995832459800663293952 * t + 3327373157621363556272434) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (2338084 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u25_r1038849_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (21439939828483219593124380672 * t + 663783081138149922555282226) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (21439939828483219593124380672 * t + 663783081138149922555282226) := by
    refine Or.inr (Or.inl ⟨258486928873495606591488 * t + 8002785989802154737597, ?_, ?_⟩)
    · show 21439939828483219593124380672 * t + 663783081138149922555282226 = Row314StratifiedPrice.parent (127 + 288 * (258486928873495606591488 * t + 8002785989802154737597))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 8002785989802154737597)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 8002785989802154737597))
          = 21625767442 + 16529940864 * (2305843009213693952 * t + 71389173174979515) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (5968995832459800663293952 * t + 184800819249838578801970) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103602,
      Row314JointInterior.PathData.b124416_103602Path,
      Row314JointInterior.b124416_103602[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (5968995832459800663293952 * t + 184800819249838578801970) % 260919263232 = 739108265266 % 260919263232
    have h : 5968995832459800663293952 * t + 184800819249838578801970 = 739108265266 + 260919263232 * (22876792454961 * t + 708268208947) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (21439939828483219593124380672 * t + 663783081138149922555282226) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (5968995832459800663293952 * t + 184800819249838578801970) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (129856 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_direct5_r27142673_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (21439939828483219593124380672 * t + 17343082431319853228165415730) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (21439939828483219593124380672 * t + 17343082431319853228165415730) := by
    refine Or.inr (Or.inl ⟨258486928873495606591488 * t + 209093875763404866273213, ?_, ?_⟩)
    · show 21439939828483219593124380672 * t + 17343082431319853228165415730 = Row314StratifiedPrice.parent (127 + 288 * (258486928873495606591488 * t + 209093875763404866273213))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 209093875763404866273213)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (258486928873495606591488 * t + 209093875763404866273213))
          = 21625767442 + 16529940864 * (2305843009213693952 * t + 1865230299263617979) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (5968995832459800663293952 * t + 4828408455560419654640434) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 5968995832459800663293952 * t + 4828408455560419654640434 = 14296163122 + 9663676416 * (617673396283947 * t + 499645088236407) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate5 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (21439939828483219593124380672 * t + 17343082431319853228165415730) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (5968995832459800663293952 * t + 4828408455560419654640434) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (3392834 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u26_r28286865_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 18074175350199596803997549362) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 18074175350199596803997549362) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 217908171178139429060541, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 18074175350199596803997549362 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 217908171178139429060541))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 217908171178139429060541)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 217908171178139429060541))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 1943858574789135291) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 5031948699649005157757746) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[21]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 5031948699649005157757746) % 19327352832 = 43697451826 % 19327352832
    have h : 11937991664919601326587904 * t + 5031948699649005157757746 = 43697451826 + 19327352832 * (617673396283947 * t + 260353745460560) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 18074175350199596803997549362) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 5031948699649005157757746) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (3535858 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u26_r36687793_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 23442032294504893851196179250) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 23442032294504893851196179250) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 282624810649412782735293, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 23442032294504893851196179250 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 282624810649412782735293))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 282624810649412782735293)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 282624810649412782735293))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 2521165951045946299) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 6526389261801714172968754) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 6526389261801714172968754) % 19327352832 = 50139905842 % 19327352832
    have h : 11937991664919601326587904 * t + 6526389261801714172968754 = 50139905842 + 19327352832 * (617673396283947 * t + 337676313902441) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 23442032294504893851196179250) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 6526389261801714172968754) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (4585974 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u26_r35295265_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 22552262605377744245040595762) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 22552262605377744245040595762) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 271897456179804979806141, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 22552262605377744245040595762 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 271897456179804979806141))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 271897456179804979806141)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 271897456179804979806141))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 2425472155545717691) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 6278672542037732434340146) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 6278672542037732434340146) % 19327352832 = 19576613170 % 19327352832
    have h : 11937991664919601326587904 * t + 6278672542037732434340146 = 19576613170 + 19327352832 * (617673396283947 * t + 324859415389893) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 22552262605377744245040595762) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 6278672542037732434340146) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (4411908 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u26_r28307985_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 18087670185373011916427608882) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 18087670185373011916427608882) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 218070869325967061106621, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 18087670185373011916427608882 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 218070869325967061106621))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 218070869325967061106621)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 218070869325967061106621))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 1945309930137799611) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 5035705735142306042422066) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_7858,
      Row314JointInterior.PathData.b41472_7858Path,
      Row314JointInterior.b41472_7858[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 5035705735142306042422066) % 19327352832 = 22989579058 % 19327352832
    have h : 11937991664919601326587904 * t + 5035705735142306042422066 = 22989579058 + 19327352832 * (617673396283947 * t + 260548135014369) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 18087670185373011916427608882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 5035705735142306042422066) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (3538498 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u26_r49956409_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 31920147157162968445480583986) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 31920147157162968445480583986) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 384839737137863720648637, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 31920147157162968445480583986 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 384839737137863720648637))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 384839737137863720648637)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 384839737137863720648637))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 3432978299576863675) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 8886742541109479848686130) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 8886742541109479848686130) % 57982058496 = 163956535858 % 57982058496
    have h : 11937991664919601326587904 * t + 8886742541109479848686130 = 163956535858 + 57982058496 * (205891132094649 * t + 153267110061682) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 31920147157162968445480583986) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 8886742541109479848686130) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (6244551 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u26_r30427577_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 19442004687024966697954820914) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 19442004687024966697954820914) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 234399169162627395567549, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 19442004687024966697954820914 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 234399169162627395567549))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 234399169162627395567549)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 234399169162627395567549))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 2090967183271611323) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 5412759824882675773833778) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 5412759824882675773833778) % 173946175488 = 356731552306 % 173946175488
    have h : 11937991664919601326587904 * t + 5412759824882675773833778 = 356731552306 + 173946175488 * (68630377364883 * t + 31117440838794) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 19442004687024966697954820914) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 5412759824882675773833778) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (3803447 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u26_r24571697_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 15700331609596079928213488434) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 15700331609596079928213488434) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 189288334413532985245629, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 15700331609596079928213488434 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 189288334413532985245629))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 189288334413532985245629)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 189288334413532985245629))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 1688554173842803643) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 4371057693987278781026098) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_65202,
      Row314JointInterior.PathData.b124416_65202Path,
      Row314JointInterior.b124416_65202[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (11937991664919601326587904 * t + 4371057693987278781026098) % 173946175488 = 439051751218 % 173946175488
    have h : 11937991664919601326587904 * t + 4371057693987278781026098 = 439051751218 + 173946175488 * (68630377364883 * t + 25128794477510) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 15700331609596079928213488434) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 4371057693987278781026098) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (3071462 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_direct0_r65562929_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 41892089156718196686104281906) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 41892089156718196686104281906) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 505064732309970542608317, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 41892089156718196686104281906 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 505064732309970542608317))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 505064732309970542608317)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 505064732309970542608317))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 4505450187646782395) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 11662985418330603074604850) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 11937991664919601326587904 * t + 11662985418330603074604850 = 31129325362 + 19327352832 * (617673396283947 * t + 603444533750134) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate0 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 41892089156718196686104281906) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 11662985418330603074604850) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (8195366 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_direct7_r50669201_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (42879879656966439186248761344 * t + 32375592732585738560028263218) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (42879879656966439186248761344 * t + 32375592732585738560028263218) := by
    refine Or.inr (Or.inl ⟨516973857746991213182976 * t + 390330737998960003858365, ?_, ?_⟩)
    · show 42879879656966439186248761344 * t + 32375592732585738560028263218 = Row314StratifiedPrice.parent (127 + 288 * (516973857746991213182976 * t + 390330737998960003858365))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 390330737998960003858365)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (516973857746991213182976 * t + 390330737998960003858365))
          = 21625767442 + 16529940864 * (4611686018427387904 * t + 3481960992838470587) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (11937991664919601326587904 * t + 9013541065888879667893042) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 11937991664919601326587904 * t + 9013541065888879667893042 = 83629495090 + 57982058496 * (205891132094649 * t + 155453967997887) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate7 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (42879879656966439186248761344 * t + 32375592732585738560028263218) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (11937991664919601326587904 * t + 9013541065888879667893042) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (6333650 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r124769937_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 79722998913871129875850183474) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 79722998913871129875850183474) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 961166557121324386041789, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 79722998913871129875850183474 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 961166557121324386041789))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 961166557121324386041789)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 961166557121324386041789))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 8574124796510948283) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 22195316408299799321170738) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 22195316408299799321170738) % 38654705664 = 39153226546 % 38654705664
    have h : 23875983329839202653175808 * t + 22195316408299799321170738 = 39153226546 + 38654705664 * (617673396283947 * t + 574194422827303) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 79722998913871129875850183474) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 22195316408299799321170738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (15596242 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r93548705_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 59773880554450985108569310002) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 59773880554450985108569310002) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 720653459616741236359101, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 59773880554450985108569310002 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 720653459616741236359101))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 720653459616741236359101)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 720653459616741236359101))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 6428618070417689531) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 16641373379484393738311986) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_9394,
      Row314JointInterior.PathData.b41472_9394Path,
      Row314JointInterior.b41472_9394[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 16641373379484393738311986) % 38654705664 = 47410813234 % 38654705664
    have h : 23875983329839202653175808 * t + 16641373379484393738311986 = 47410813234 + 38654705664 * (617673396283947 * t + 430513519469968) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 59773880554450985108569310002) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 16641373379484393738311986) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (11693588 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r24191337_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 15457296784474859655301677874) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 15457296784474859655301677874) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 186358227050478149779389, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 15457296784474859655301677874 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 186358227050478149779389))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 186358227050478149779389)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 186358227050478149779389))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 1662416033671498683) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 4303395477120236901721138) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 4303395477120236901721138) % 38654705664 = 103722607666 % 38654705664
    have h : 23875983329839202653175808 * t + 4303395477120236901721138 = 103722607666 + 38654705664 * (617673396283947 * t + 111329148759448) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 15457296784474859655301677874) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 4303395477120236901721138) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (3023917 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r80354225_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 51343135630259591516894511922) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 51343135630259591516894511922) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 619009640604017065934781, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 51343135630259591516894511922 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 619009640604017065934781))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 619009640604017065934781)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 619009640604017065934781))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 5521900309014072251) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 14294208148629817190694706) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_29874,
      Row314JointInterior.PathData.b41472_29874Path,
      Row314JointInterior.b41472_29874[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 14294208148629817190694706) % 38654705664 = 105154264882 % 38654705664
    have h : 23875983329839202653175808 * t + 14294208148629817190694706 = 105154264882 + 38654705664 * (617673396283947 * t + 369792187085316) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 51343135630259591516894511922) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 14294208148629817190694706) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (10044278 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r58907089_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 37639273638696262883240297266) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 37639273638696262883240297266) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 453791397071473076813757, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 37639273638696262883240297266 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 453791397071473076813757))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 453791397071473076813757)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 453791397071473076813757))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 4048064345608244155) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 10478978452528909884066610) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_17586,
      Row314JointInterior.PathData.b41472_17586Path,
      Row314JointInterior.b41472_17586[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 10478978452528909884066610) % 38654705664 = 93701016370 % 38654705664
    have h : 23875983329839202653175808 * t + 10478978452528909884066610 = 93701016370 + 38654705664 * (617673396283947 * t + 271091921993035) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 37639273638696262883240297266) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 10478978452528909884066610) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (7363386 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r72969865_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 46624824973954685284695917362) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 46624824973954685284695917362) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 562124143686760769732541, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 46624824973954685284695917362 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 562124143686760769732541))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 562124143686760769732541)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 562124143686760769732541))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 5014450953783823291) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 12980604805101819052445746) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20146,
      Row314JointInterior.PathData.b124416_20146Path,
      Row314JointInterior.b124416_20146[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 12980604805101819052445746) % 38654705664 = 44913938482 % 38654705664
    have h : 23875983329839202653175808 * t + 12980604805101819052445746 = 44913938482 + 38654705664 * (617673396283947 * t + 335809174643151) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 46624824973954685284695917362) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 12980604805101819052445746) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (9121233 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r38328249_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 24490218058199963059366904626) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 24490218058199963059366904626) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 295262081141492610187197, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 24490218058199963059366904626 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 295262081141492610187197))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 295262081141492610187197)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 295262081141492610187197))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 2633897228974377915) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 6818209878146335198200370) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_44722,
      Row314JointInterior.PathData.b124416_44722Path,
      Row314JointInterior.b124416_44722[7]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 6818209878146335198200370) % 38654705664 = 91204141618 % 38654705664
    have h : 23875983329839202653175808 * t + 6818209878146335198200370 = 91204141618 + 38654705664 * (617673396283947 * t + 176387577166218) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 24490218058199963059366904626) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 6818209878146335198200370) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (4791031 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class2_u27_r68645841_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (85759759313932878372497522688 * t + 43861946604357568423413924658) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (85759759313932878372497522688 * t + 43861946604357568423413924658) := by
    refine Or.inr (Or.inl ⟨1033947715493982426365952 * t + 528813978158246147080125, ?_, ?_⟩)
    · show 85759759313932878372497522688 * t + 43861946604357568423413924658 = Row314StratifiedPrice.parent (127 + 288 * (1033947715493982426365952 * t + 528813978158246147080125))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 528813978158246147080125)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1033947715493982426365952 * t + 528813978158246147080125))
          = 21625767442 + 16529940864 * (9223372036854775808 * t + 4717306287109917627) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23875983329839202653175808 * t + 12211404443270149331340082) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (23875983329839202653175808 * t + 12211404443270149331340082) % 38654705664 = 87545465650 % 38654705664
    have h : 23875983329839202653175808 * t + 12211404443270149331340082 = 87545465650 + 38654705664 * (617673396283947 * t + 315909906271588) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (85759759313932878372497522688 * t + 43861946604357568423413924658) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23875983329839202653175808 * t + 12211404443270149331340082) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (8580730 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest2B1
