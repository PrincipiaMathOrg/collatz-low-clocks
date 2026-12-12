import Collatz.Community.Ledger.Row314FloorAtomsRest0
import Collatz.Community.Ledger.Row314DirectSupport

/-! Remaining JointInterior (u = 25..28) and DirectSupport Floor atoms
for cell-18 class 0 price-1 helper, extending Row314FloorAtoms
(n-50219b513d). Same receipt-gate / clause-2 pattern; DirectSupport
atoms are exact gate forms. Unconditional Swapped at Middle rank. -/

namespace CollatzConjecture.Row314FloorAtomsRest0B1
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


theorem class0_u25_r16371672_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (264690615166459501149683712 * t + 129146219509081373846258482) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (264690615166459501149683712 * t + 129146219509081373846258482) := by
    refine Or.inr (Or.inl ⟨3191196652759205019648 * t + 1557029073942435545021, ?_, ?_⟩)
    · show 264690615166459501149683712 * t + 129146219509081373846258482 = Row314StratifiedPrice.parent (127 + 288 * (3191196652759205019648 * t + 1557029073942435545021))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (3191196652759205019648 * t + 1557029073942435545021)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (3191196652759205019648 * t + 1557029073942435545021))
          = 14031830674 + 13060694016 * (36028797018963968 * t + 17578949391662692) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (73691306573577785966592 * t + 35955009771227570575666) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[3]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (73691306573577785966592 * t + 35955009771227570575666) % 9663676416 = 21848725810 % 9663676416
    have h : 73691306573577785966592 * t + 35955009771227570575666 = 21848725810 + 9663676416 * (7625597484987 * t + 3720634696716) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (264690615166459501149683712 * t + 129146219509081373846258482) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (73691306573577785966592 * t + 35955009771227570575666) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (2046459 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u25_r29961304_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (264690615166459501149683712 * t + 236346605257402292034585394) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (264690615166459501149683712 * t + 236346605257402292034585394) := by
    refine Or.inr (Or.inl ⟨3191196652759205019648 * t + 2849471996255332417469, ?_, ?_⟩)
    · show 264690615166459501149683712 * t + 236346605257402292034585394 = Row314StratifiedPrice.parent (127 + 288 * (3191196652759205019648 * t + 2849471996255332417469))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (3191196652759205019648 * t + 2849471996255332417469)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (3191196652759205019648 * t + 2849471996255332417469))
          = 14031830674 + 13060694016 * (36028797018963968 * t + 32170705642831460) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (73691306573577785966592 * t + 65800180088344040753458) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_23730,
      Row314JointInterior.PathData.b124416_23730Path,
      Row314JointInterior.b124416_23730[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (73691306573577785966592 * t + 65800180088344040753458) % 9663676416 = 11506862386 % 9663676416
    have h : 73691306573577785966592 * t + 65800180088344040753458 = 11506862386 + 9663676416 * (7625597484987 * t + 6809021458892) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (264690615166459501149683712 * t + 236346605257402292034585394) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (73691306573577785966592 * t + 65800180088344040753458) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (3745163 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u25_r8315704_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (264690615166459501149683712 * t + 65597561445630548198015794) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (264690615166459501149683712 * t + 65597561445630548198015794) := by
    refine Or.inr (Or.inl ⟨3191196652759205019648 * t + 790865661719118299069, ?_, ?_⟩)
    · show 264690615166459501149683712 * t + 65597561445630548198015794 = Row314StratifiedPrice.parent (127 + 288 * (3191196652759205019648 * t + 790865661719118299069))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (3191196652759205019648 * t + 790865661719118299069)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (3191196652759205019648 * t + 790865661719118299069))
          = 14031830674 + 13060694016 * (36028797018963968 * t + 8928919617257060) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (73691306573577785966592 * t + 18262717807086073879858) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_103602,
      Row314JointInterior.PathData.b124416_103602Path,
      Row314JointInterior.b124416_103602[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (73691306573577785966592 * t + 18262717807086073879858) % 260919263232 = 739108265266 % 260919263232
    have h : 73691306573577785966592 * t + 18262717807086073879858 = 739108265266 + 260919263232 * (282429536481 * t + 69993750481) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (264690615166459501149683712 * t + 65597561445630548198015794) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (73691306573577785966592 * t + 18262717807086073879858) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1039463 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_direct5_r8796232_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (264690615166459501149683712 * t + 69388156140385281378075442) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (264690615166459501149683712 * t + 69388156140385281378075442) := by
    refine Or.inr (Or.inl ⟨3191196652759205019648 * t + 836566311491913596861, ?_, ?_⟩)
    · show 264690615166459501149683712 * t + 69388156140385281378075442 = Row314StratifiedPrice.parent (127 + 288 * (3191196652759205019648 * t + 836566311491913596861))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (3191196652759205019648 * t + 836566311491913596861)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (3191196652759205019648 * t + 836566311491913596861))
          = 14031830674 + 13060694016 * (36028797018963968 * t + 9444882628460132) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (73691306573577785966592 * t + 19318039982266633823026) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 73691306573577785966592 * t + 19318039982266633823026 = 14296163122 + 9663676416 * (7625597484987 * t + 1999036303644) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate5 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (264690615166459501149683712 * t + 69388156140385281378075442) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (73691306573577785966592 * t + 19318039982266633823026) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1099529 + 4194304 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u26_r812488_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 6409229520750353761157938) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 6409229520750353761157938) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 77271767948861325245, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 6409229520750353761157938 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 77271767948861325245))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 77271767948861325245)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 77271767948861325245))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 872402783551076) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 1784364350118779040562) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_1202,
      Row314JointInterior.PathData.b4608_1202Path,
      Row314JointInterior.b4608_1202[21]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (147382613147155571933184 * t + 1784364350118779040562) % 19327352832 = 43697451826 % 19327352832
    have h : 147382613147155571933184 * t + 1784364350118779040562 = 43697451826 + 19327352832 * (7625597484987 * t + 92323266698) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 6409229520750353761157938) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 1784364350118779040562) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (101561 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u26_r10199016_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 80453870496857377966113586) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 80453870496857377966113586) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 969978184038114607037, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 80453870496857377966113586 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 969978184038114607037))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 969978184038114607037)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 969978184038114607037))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 10951110479298148) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 22398795031272074919730) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b4608_2738,
      Row314JointInterior.PathData.b4608_2738Path,
      Row314JointInterior.b4608_2738[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (147382613147155571933184 * t + 22398795031272074919730) % 19327352832 = 50139905842 % 19327352832
    have h : 147382613147155571933184 * t + 22398795031272074919730 = 50139905842 + 19327352832 * (7625597484987 * t + 1158916858709) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 80453870496857377966113586) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 22398795031272074919730) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1274877 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u26_r31621976_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 249446642035545776409264946) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 249446642035545776409264946) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 3007410325467131756477, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 249446642035545776409264946 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 3007410325467131756477))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 3007410325467131756477)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 3007410325467131756477))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 33953838625177188) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 69447301561601480157490) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (147382613147155571933184 * t + 69447301561601480157490) % 19327352832 = 19576613170 % 19327352832
    have h : 147382613147155571933184 * t + 69447301561601480157490 = 19576613170 + 19327352832 * (7625597484987 * t + 3593213316135) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 249446642035545776409264946) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 69447301561601480157490) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (3952747 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u26_r2523208_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 19904064694165466191217458) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 19904064694165466191217458) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 239969915776493371325, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 19904064694165466191217458 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 239969915776493371325))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 239969915776493371325)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 239969915776493371325))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 2709274396704356) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 5541399843419663704882) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_7858,
      Row314JointInterior.PathData.b41472_7858Path,
      Row314JointInterior.b41472_7858[9]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (147382613147155571933184 * t + 5541399843419663704882) % 19327352832 = 22989579058 % 19327352832
    have h : 147382613147155571933184 * t + 5541399843419663704882 = 22989579058 + 19327352832 * (7625597484987 * t + 286712820507) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 19904064694165466191217458) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 5541399843419663704882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (315401 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u26_r11215088_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 88469047828227935460639538) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 88469047828227935460639538) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 1066611784194491891645, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 88469047828227935460639538 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 1066611784194491891645))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 1066611784194491891645)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 1066611784194491891645))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 12042109481893476) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 24630263984548599706162) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_11442,
      Row314JointInterior.PathData.b13824_11442Path,
      Row314JointInterior.b13824_11442[11]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (147382613147155571933184 * t + 24630263984548599706162) % 57982058496 = 163956535858 % 57982058496
    have h : 147382613147155571933184 * t + 24630263984548599706162 = 163956535858 + 57982058496 * (2541865828329 * t + 424791127174) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 88469047828227935460639538) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 24630263984548599706162) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1401886 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u26_r39992432_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 315476105680282243119694642) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 315476105680282243119694642) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 3803483141400007753661, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 315476105680282243119694642 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 3803483141400007753661))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 3803483141400007753661)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 3803483141400007753661))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 42941547318328932) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 87830263289478251250226) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_6322,
      Row314JointInterior.PathData.b124416_6322Path,
      Row314JointInterior.b124416_6322[4]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (147382613147155571933184 * t + 87830263289478251250226) % 173946175488 = 356731552306 % 173946175488
    have h : 147382613147155571933184 * t + 87830263289478251250226 = 356731552306 + 173946175488 * (847288609443 * t + 504927820590) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 315476105680282243119694642) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 87830263289478251250226) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (4999054 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u26_r35428200_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 279471640581828489473934130) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 279471640581828489473934130) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 3369401530934467706813, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 279471640581828489473934130 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 3369401530934467706813))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 3369401530934467706813)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 3369401530934467706813))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 38040740525489764) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 77806424424170261974834) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_65202,
      Row314JointInterior.PathData.b124416_65202Path,
      Row314JointInterior.b124416_65202[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (147382613147155571933184 * t + 77806424424170261974834) % 173946175488 = 439051751218 % 173946175488
    have h : 147382613147155571933184 * t + 77806424424170261974834 = 439051751218 + 173946175488 * (847288609443 * t + 447301725407) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 279471640581828489473934130) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 77806424424170261974834) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (4428525 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_direct0_r274792_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 2167671057995132396356402) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 2167671057995132396356402) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 26134151451523104701, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 2167671057995132396356402 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 26134151451523104701))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 26134151451523104701)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 26134151451523104701))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 295056099753572) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 603491409715958894386) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 147382613147155571933184 * t + 603491409715958894386 = 31129325362 + 19327352832 * (7625597484987 * t + 31224731857) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate0 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 2167671057995132396356402) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 603491409715958894386) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (34349 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_direct7_r1842376_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (529381230332919002299367424 * t + 14533392918079047708951346) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (529381230332919002299367424 * t + 14533392918079047708951346) := by
    refine Or.inr (Or.inl ⟨6382393305518410039296 * t + 175219339772365062077, ?_, ?_⟩)
    · show 529381230332919002299367424 * t + 14533392918079047708951346 = Row314StratifiedPrice.parent (127 + 288 * (6382393305518410039296 * t + 175219339772365062077))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 175219339772365062077)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (6382393305518410039296 * t + 175219339772365062077))
          = 14031830674 + 13060694016 * (72057594037927936 * t + 1978236603186788) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (147382613147155571933184 * t + 4046175616792846979890) := by
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    have h : 147382613147155571933184 * t + 4046175616792846979890 = 83629495090 + 57982058496 * (2541865828329 * t + 69783235050) := by ring
    rw [h]; exact Row314DirectSupport.Donors.gate7 _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (529381230332919002299367424 * t + 14533392918079047708951346) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (147382613147155571933184 * t + 4046175616792846979890) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (230297 + 8388608 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r31313096_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 247010074573679158887170866) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 247010074573679158887170866) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 2978034270998253748157, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 247010074573679158887170866 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 2978034270998253748157))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 2978034270998253748157)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 2978034270998253748157))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 33622181250580068) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 68768947930866598204210) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b13824_178,
      Row314JointInterior.PathData.b13824_178Path,
      Row314JointInterior.b13824_178[5]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 68768947930866598204210) % 38654705664 = 39153226546 % 38654705664
    have h : 294765226294311143866368 * t + 68768947930866598204210 = 39153226546 + 38654705664 * (7625597484987 * t + 1779057601126) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 247010074573679158887170866) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 68768947930866598204210) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (3914137 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r52530136_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 414378467804456478982259506) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 414378467804456478982259506) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 4995882376114685558717, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 414378467804456478982259506 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 4995882376114685558717))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 4995882376114685558717)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 4995882376114685558717))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 56403804480061028) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 115365218707372748806450) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_9394,
      Row314JointInterior.PathData.b41472_9394Path,
      Row314JointInterior.b41472_9394[6]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 115365218707372748806450) % 38654705664 = 47410813234 % 38654705664
    have h : 294765226294311143866368 * t + 115365218707372748806450 = 47410813234 + 38654705664 * (7625597484987 * t + 2984506458544) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 414378467804456478982259506) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 115365218707372748806450) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (6566267 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r71727904_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 565818045793527218861490994) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 565818045793527218861490994) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 6821687473398042279869, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 565818045793527218861490994 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 6821687473398042279869))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 6821687473398042279869)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 6821687473398042279869))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 77017250909109860) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 157526820704283954603058) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_28338,
      Row314JointInterior.PathData.b41472_28338Path,
      Row314JointInterior.b41472_28338[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 157526820704283954603058) % 38654705664 = 103722607666 % 38654705664
    have h : 294765226294311143866368 * t + 157526820704283954603058 = 103722607666 + 38654705664 * (7625597484987 * t + 4075230117478) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 565818045793527218861490994) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 157526820704283954603058) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (8965988 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r57519080_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 453733228939766924097340210) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 453733228939766924097340210) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 5470356251685075763133, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 453733228939766924097340210 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 5470356251685075763133))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 5470356251685075763133)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 5470356251685075763133))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 61760642310454884) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 126321798207285352120114) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_29874,
      Row314JointInterior.PathData.b41472_29874Path,
      Row314JointInterior.b41472_29874[0]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 126321798207285352120114) % 38654705664 = 105154264882 % 38654705664
    have h : 294765226294311143866368 * t + 126321798207285352120114 = 105154264882 + 38654705664 * (7625597484987 * t + 3267953953788) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 453733228939766924097340210) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 126321798207285352120114) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (7189885 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r65131528_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 513783226032332350226678578) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 513783226032332350226678578) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 6194338662619747663805, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 513783226032332350226678578 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 6194338662619747663805))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 6194338662619747663805)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 6194338662619747663805))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 69934446111080036) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 143040043932422915754802) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_17586,
      Row314JointInterior.PathData.b41472_17586Path,
      Row314JointInterior.b41472_17586[8]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 143040043932422915754802) % 38654705664 = 93701016370 % 38654705664
    have h : 294765226294311143866368 * t + 143040043932422915754802 = 93701016370 + 38654705664 * (7625597484987 * t + 3700456166338) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 513783226032332350226678578) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 143040043932422915754802) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (8141441 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r130474560_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 1029234875964050714892419890) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 1029234875964050714892419890) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 12408792389612879953853, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 1029234875964050714892419890 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 12408792389612879953853))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 12408792389612879953853)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 12408792389612879953853))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 140095992476450404) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 286544586150842933202994) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_20146,
      Row314JointInterior.PathData.b124416_20146Path,
      Row314JointInterior.b124416_20146[1]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 286544586150842933202994) % 38654705664 = 44913938482 % 38654705664
    have h : 294765226294311143866368 * t + 286544586150842933202994 = 44913938482 + 38654705664 * (7625597484987 * t + 7412928936558) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 1029234875964050714892419890) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 286544586150842933202994) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (16309320 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r8858224_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 69877173526088581538104114) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 69877173526088581538104114) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 842462065081121980349, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 69877173526088581538104114 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 842462065081121980349))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 842462065081121980349)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 842462065081121980349))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 9511446031613540) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 19454185081581956284978) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_44722,
      Row314JointInterior.PathData.b124416_44722Path,
      Row314JointInterior.b124416_44722[7]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 19454185081581956284978) % 38654705664 = 91204141618 % 38654705664
    have h : 294765226294311143866368 * t + 19454185081581956284978 = 91204141618 + 38654705664 * (7625597484987 * t + 503281159365) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 69877173526088581538104114) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 19454185081581956284978) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (1107278 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


theorem class0_u27_r48664072_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1058762460665838004598734848 * t + 383881427698609862807896882) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1058762460665838004598734848 * t + 383881427698609862807896882) := by
    refine Or.inr (Or.inl ⟨12764786611036820078592 * t + 4628200083171897458621, ?_, ?_⟩)
    · show 1058762460665838004598734848 * t + 383881427698609862807896882 = Row314StratifiedPrice.parent (127 + 288 * (12764786611036820078592 * t + 4628200083171897458621))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 4628200083171897458621)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12764786611036820078592 * t + 4628200083171897458621))
          = 14031830674 + 13060694016 * (144115188075855872 * t + 52252649869000292) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (294765226294311143866368 * t + 106874676907795499830066) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b124416_32946,
      Row314JointInterior.PathData.b124416_32946Path,
      Row314JointInterior.b124416_32946[2]'(by decide +kernel), List.getElem_mem _, ?_⟩))
    show (294765226294311143866368 * t + 106874676907795499830066) % 38654705664 = 87545465650 % 38654705664
    have h : 294765226294311143866368 * t + 106874676907795499830066 = 87545465650 + 38654705664 * (7625597484987 * t + 2764855534969) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1058762460665838004598734848 * t + 383881427698609862807896882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (294765226294311143866368 * t + 106874676907795499830066) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (6083009 + 16777216 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


end CollatzConjecture.Row314FloorAtomsRest0B1
