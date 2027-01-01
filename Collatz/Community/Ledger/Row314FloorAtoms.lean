import Collatz.Community.Ledger.Row314FloorKeptPayment
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

/-! Unconditional sparse Floor atoms for the five cell-18 price-1 helpers
(note n-89fba6d481). For each Floor class, the JointInterior
b41472_18610 atom z = r mod 2^17 gives Floor(d) via its first receipt
gate (831932722, 339738624); Floor(B) is clause-2 with an explicit
CompanionBook Foot gate on the source row. Both rows are not Raised on
the atom. Hence Swapped at Middle rank unconditionally on these atoms,
density 1/(32*131072) = 2.384e-07 within each Floor class (about 44% of
the total exact Floor density 5.433e-07). -/

namespace CollatzConjecture.Row314FloorAtoms
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


/-- Cell-18 class 0, JointInterior atom z = 110680 mod 131072:
unconditional Swapped at Middle rank. -/
theorem cell18_class0_atom_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (1033947715493982426365952 * t + 873090770175091167445810) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (1033947715493982426365952 * t + 873090770175091167445810) := by
    refine Or.inr (Or.inl ⟨12465611924840644608 * t + 10526267966038425533, ?_, ?_⟩)
    · show 1033947715493982426365952 * t + 873090770175091167445810 = Row314StratifiedPrice.parent (127 + 288 * (12465611924840644608 * t + 10526267966038425533))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, ⟨⟨14031830674, 13060694016⟩, 13, false⟩, by repeat (first | apply List.Mem.head | apply List.Mem.tail), ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (12465611924840644608 * t + 10526267966038425533)) % 13060694016 = 14031830674 % 13060694016
      have h : Row314StratifiedPrice.parent (226 + 512 * (12465611924840644608 * t + 10526267966038425533))
          = 14031830674 + 13060694016 * (140737488355328 * t + 118842181533284) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (287856666303038226432 * t + 243073218032577169714) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_18610,
      Row314JointInterior.PathData.b41472_18610Path,
      ⟨⟨⟨831932722, 339738624⟩, 22, false⟩, none⟩, by apply List.Mem.head, ?_⟩))
    show (287856666303038226432 * t + 243073218032577169714) % 339738624 = 831932722 % 339738624
    have h : 287856666303038226432 * t + 243073218032577169714 = 831932722 + 339738624 * (847288609443 * t + 715471250133) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (1033947715493982426365952 * t + 873090770175091167445810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (287856666303038226432 * t + 243073218032577169714) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (13835 + 16384 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


/-- Cell-18 class 1, JointInterior atom z = 63236 mod 131072:
unconditional Swapped at Middle rank. -/
theorem cell18_class1_atom_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (27916588318337525511880704 * t + 13468561562830764874908466) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (27916588318337525511880704 * t + 13468561562830764874908466) := by
    refine Or.inr (Or.inl ⟨336571521970697404416 * t + 162381384582739738557, ?_, ?_⟩)
    · show 27916588318337525511880704 * t + 13468561562830764874908466 = Row314StratifiedPrice.parent (127 + 288 * (336571521970697404416 * t + 162381384582739738557))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858, ⟨⟨6230707858, 5509980288⟩, 7, false⟩, by repeat (first | apply List.Mem.head | apply List.Mem.tail), ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (336571521970697404416 * t + 162381384582739738557)) % 5509980288 = 6230707858 % 5509980288
      have h : Row314StratifiedPrice.parent (226 + 512 * (336571521970697404416 * t + 162381384582739738557))
          = 6230707858 + 5509980288 * (9007199254740992 * t + 4345588948327008) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (7772129990182032113664 * t + 3749720777245884565810) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_18610,
      Row314JointInterior.PathData.b41472_18610Path,
      ⟨⟨⟨831932722, 339738624⟩, 22, false⟩, none⟩, by apply List.Mem.head, ?_⟩))
    show (7772129990182032113664 * t + 3749720777245884565810) % 339738624 = 831932722 % 339738624
    have h : 7772129990182032113664 * t + 3749720777245884565810 = 831932722 + 339738624 * (22876792454961 * t + 11037075305412) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (27916588318337525511880704 * t + 13468561562830764874908466) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (7772129990182032113664 * t + 3749720777245884565810) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (7904 + 16384 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


/-- Cell-18 class 2, JointInterior atom z = 44321 mod 131072:
unconditional Swapped at Middle rank. -/
theorem cell18_class2_atom_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (83749764955012576535642112 * t + 28319471510016166170706738) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (83749764955012576535642112 * t + 28319471510016166170706738) := by
    refine Or.inr (Or.inl ⟨1009714565912092213248 * t + 341428813537039040445, ?_, ?_⟩)
    · show 83749764955012576535642112 * t + 28319471510016166170706738 = Row314StratifiedPrice.parent (127 + 288 * (1009714565912092213248 * t + 341428813537039040445))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674, ⟨⟨21625767442, 16529940864⟩, 7, false⟩, by repeat (first | apply List.Mem.head | apply List.Mem.tail), ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1009714565912092213248 * t + 341428813537039040445)) % 16529940864 = 21625767442 % 16529940864
      have h : Row314StratifiedPrice.parent (226 + 512 * (1009714565912092213248 * t + 341428813537039040445))
          = 21625767442 + 16529940864 * (9007199254740992 * t + 3045729415678907) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23316389970546096340992 * t + 7884294861507981101362) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_18610,
      Row314JointInterior.PathData.b41472_18610Path,
      ⟨⟨⟨831932722, 339738624⟩, 22, false⟩, none⟩, by apply List.Mem.head, ?_⟩))
    show (23316389970546096340992 * t + 7884294861507981101362) % 339738624 = 831932722 % 339738624
    have h : 23316389970546096340992 * t + 7884294861507981101362 = 831932722 + 339738624 * (68630377364883 * t + 23206942939485) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (83749764955012576535642112 * t + 28319471510016166170706738) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23316389970546096340992 * t + 7884294861507981101362) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (5540 + 16384 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


/-- Cell-18 class 3, JointInterior atom z = 102138 mod 131072:
unconditional Swapped at Middle rank. -/
theorem cell18_class3_atom_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (83749764955012576535642112 * t + 65262351535268567106437938) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (83749764955012576535642112 * t + 65262351535268567106437938) := by
    refine Or.inr (Or.inl ⟨1009714565912092213248 * t + 786824261372354445245, ?_, ?_⟩)
    · show 83749764955012576535642112 * t + 65262351535268567106437938 = Row314StratifiedPrice.parent (127 + 288 * (1009714565912092213248 * t + 786824261372354445245))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203, ⟨⟨15176431954, 8264970432⟩, 6, true⟩, by repeat (first | apply List.Mem.head | apply List.Mem.tail), ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (1009714565912092213248 * t + 786824261372354445245)) % 8264970432 = 15176431954 % 8264970432
      have h : Row314StratifiedPrice.parent (226 + 512 * (1009714565912092213248 * t + 786824261372354445245))
          = 15176431954 + 8264970432 * (18014398509481984 * t + 14037794719230023) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (23316389970546096340992 * t + 18169393545266471520562) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_18610,
      Row314JointInterior.PathData.b41472_18610Path,
      ⟨⟨⟨831932722, 339738624⟩, 22, false⟩, none⟩, by apply List.Mem.head, ?_⟩))
    show (23316389970546096340992 * t + 18169393545266471520562) % 339738624 = 831932722 % 339738624
    have h : 23316389970546096340992 * t + 18169393545266471520562 = 831932722 + 339738624 * (68630377364883 * t + 53480506076535) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (83749764955012576535642112 * t + 65262351535268567106437938) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (23316389970546096340992 * t + 18169393545266471520562) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (12767 + 16384 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring


/-- Cell-18 class 4, JointInterior atom z = 117175 mod 131072:
unconditional Swapped at Middle rank. -/
theorem cell18_class4_atom_swapped (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)
      (753747884595113188820779008 * t + 673832360744110626247000882) := by
  have floorB : Row314StratifiedPrice.Floor LowDonors (753747884595113188820779008 * t + 673832360744110626247000882) := by
    refine Or.inr (Or.inl ⟨9087431093208829919232 * t + 8123943392458895474621, ?_, ?_⟩)
    · show 753747884595113188820779008 * t + 673832360744110626247000882 = Row314StratifiedPrice.parent (127 + 288 * (9087431093208829919232 * t + 8123943392458895474621))
      unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
    · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894, ⟨⟨492454744210, 297538935552⟩, 8, false⟩, by repeat (first | apply List.Mem.head | apply List.Mem.tail), ?_⟩
      show Row314StratifiedPrice.parent (226 + 512 * (9087431093208829919232 * t + 8123943392458895474621)) % 297538935552 = 492454744210 % 297538935552
      have h : Row314StratifiedPrice.parent (226 + 512 * (9087431093208829919232 * t + 8123943392458895474621))
          = 492454744210 + 297538935552 * (4503599627370496 * t + 4026109035632618) := by
        unfold Row314StratifiedPrice.parent Row314JointPrice.parent; ring
      rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have floorD : Row314StratifiedPrice.Floor LowDonors (209847509734914867068928 * t + 187598593337222587894066) := by
    refine Or.inl (Or.inr (Or.inl ⟨Row314JointInterior.b41472_18610,
      Row314JointInterior.PathData.b41472_18610Path,
      ⟨⟨⟨831932722, 339738624⟩, 22, false⟩, none⟩, by apply List.Mem.head, ?_⟩))
    show (209847509734914867068928 * t + 187598593337222587894066) % 339738624 = 831932722 % 339738624
    have h : 209847509734914867068928 * t + 187598593337222587894066 = 831932722 + 339738624 * (617673396283947 * t + 552185062529781) := by ring
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have goodB : ¬ Row314OwnThreeFourFive.Raised (753747884595113188820779008 * t + 673832360744110626247000882) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have goodD : ¬ Row314OwnThreeFourFive.Raised (209847509734914867068928 * t + 187598593337222587894066) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have h := Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (14646 + 16384 * t)
    (by convert floorB using 1; ring) (by convert floorD using 1; ring)
    (by convert goodB using 1; ring) (by convert goodD using 1; ring)
  convert h using 1; ring

#print axioms cell18_class0_atom_swapped
#print axioms cell18_class1_atom_swapped
#print axioms cell18_class2_atom_swapped
#print axioms cell18_class3_atom_swapped
#print axioms cell18_class4_atom_swapped

end CollatzConjecture.Row314FloorAtoms
