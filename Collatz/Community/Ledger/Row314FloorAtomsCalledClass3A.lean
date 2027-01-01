import Collatz.Community.Ledger.Row314FloorAtomsCalledCore

/-! Called Floor atoms for cell-18 class3 (part lean-403cee9b5f1d), first half: 110 atoms.
Each is an unconditional `Swapped` at the Middle rank, via `Row314FloorAtomsCalled.atom_*`. -/

namespace CollatzConjecture.Row314FloorAtomsCalled
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

/-- `z ≡ 281354 (mod 2^20)`, i.e. `w ≡ 35169 (mod 2^17)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_28[1]`. -/
theorem class3_u20_r281354 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (35169 + 2^17 * t)) :=
  atom_3 (m := 17) (r := 35169) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 137114 (mod 2^21)`, i.e. `w ≡ 17139 (mod 2^18)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_64[0]`. -/
theorem class3_u21_r137114 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (17139 + 2^18 * t)) :=
  atom_3 (m := 18) (r := 17139) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 530330 (mod 2^22)`, i.e. `w ≡ 66291 (mod 2^19)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u22_r530330 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (66291 + 2^19 * t)) :=
  atom_3 (m := 19) (r := 66291) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 3412866 (mod 2^22)`, i.e. `w ≡ 426608 (mod 2^19)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_64[0]`. -/
theorem class3_u22_r3412866 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (426608 + 2^19 * t)) :=
  atom_3 (m := 19) (r := 426608) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1117162 (mod 2^22)`, i.e. `w ≡ 139645 (mod 2^19)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u22_r1117162 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (139645 + 2^19 * t)) :=
  atom_3 (m := 19) (r := 139645) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 596018 (mod 2^23)`, i.e. `w ≡ 74502 (mod 2^20)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_64[0]`. -/
theorem class3_u23_r596018 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (74502 + 2^20 * t)) :=
  atom_3 (m := 20) (r := 74502) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2740602 (mod 2^23)`, i.e. `w ≡ 342575 (mod 2^20)`: `d` is Called via `of729_90` gate 0 and Foot gate `b729_491[12]`. -/
theorem class3_u23_r2740602 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (342575 + 2^20 * t)) :=
  atom_3 (m := 20) (r := 342575) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_491 (G := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4994 (mod 2^23)`, i.e. `w ≡ 624 (mod 2^20)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u23_r4994 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (624 + 2^20 * t)) :=
  atom_3 (m := 20) (r := 624) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1968234 (mod 2^23)`, i.e. `w ≡ 246029 (mod 2^20)`: `d` is Called via `of729_656` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u23_r1968234 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (246029 + 2^20 * t)) :=
  atom_3 (m := 20) (r := 246029) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 9099162 (mod 2^24)`, i.e. `w ≡ 1137395 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_157[1]`. -/
theorem class3_u24_r9099162 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1137395 + 2^21 * t)) :=
  atom_3 (m := 21) (r := 1137395) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 5052314 (mod 2^24)`, i.e. `w ≡ 631539 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_20[12]`. -/
theorem class3_u24_r5052314 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (631539 + 2^21 * t)) :=
  atom_3 (m := 21) (r := 631539) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8837018 (mod 2^24)`, i.e. `w ≡ 1104627 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_492[15]`. -/
theorem class3_u24_r8837018 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1104627 + 2^21 * t)) :=
  atom_3 (m := 21) (r := 1104627) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 13703218 (mod 2^24)`, i.e. `w ≡ 1712902 (mod 2^21)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_28[0]`. -/
theorem class3_u24_r13703218 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1712902 + 2^21 * t)) :=
  atom_3 (m := 21) (r := 1712902) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 12667658 (mod 2^24)`, i.e. `w ≡ 1583457 (mod 2^21)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u24_r12667658 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1583457 + 2^21 * t)) :=
  atom_3 (m := 21) (r := 1583457) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 6634762 (mod 2^24)`, i.e. `w ≡ 829345 (mod 2^21)`: `d` is Called via `of729_357` gate 0 and Foot gate `b81_73[0]`. -/
theorem class3_u24_r6634762 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (829345 + 2^21 * t)) :=
  atom_3 (m := 21) (r := 829345) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_73 (G := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 32348058 (mod 2^25)`, i.e. `w ≡ 4043507 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_22[0]`. -/
theorem class3_u25_r32348058 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (4043507 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 4043507) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 19879834 (mod 2^25)`, i.e. `w ≡ 2484979 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_212[29]`. -/
theorem class3_u25_r19879834 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2484979 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 2484979) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 18323354 (mod 2^25)`, i.e. `w ≡ 2290419 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b6561_3663[12]`. -/
theorem class3_u25_r18323354 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2290419 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 2290419) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 11653498 (mod 2^25)`, i.e. `w ≡ 1456687 (mod 2^22)`: `d` is Called via `of729_90` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u25_r11653498 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1456687 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 1456687) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 17142658 (mod 2^25)`, i.e. `w ≡ 2142832 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_157[1]`. -/
theorem class3_u25_r17142658 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2142832 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 2142832) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 9048962 (mod 2^25)`, i.e. `w ≡ 1131120 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b2187_20[12]`. -/
theorem class3_u25_r9048962 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1131120 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 1131120) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 16618370 (mod 2^25)`, i.e. `w ≡ 2077296 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b2187_492[15]`. -/
theorem class3_u25_r16618370 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2077296 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 2077296) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 32849162 (mod 2^25)`, i.e. `w ≡ 4106145 (mod 2^22)`: `d` is Called via `of729_357` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u25_r32849162 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (4106145 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 4106145) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 28740586 (mod 2^25)`, i.e. `w ≡ 3592573 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_22[0]`. -/
theorem class3_u25_r28740586 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (3592573 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 3592573) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 18844650 (mod 2^25)`, i.e. `w ≡ 2355581 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_14[17]`. -/
theorem class3_u25_r18844650 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2355581 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 2355581) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_14 (G := Row314FootRank.b729_14[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 14715882 (mod 2^25)`, i.e. `w ≡ 1839485 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class3_u25_r14715882 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1839485 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 1839485) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 17271786 (mod 2^25)`, i.e. `w ≡ 2158973 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b59049_34521[15]`. -/
theorem class3_u25_r17271786 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2158973 + 2^22 * t)) :=
  atom_3 (m := 22) (r := 2158973) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_34521 (G := Row314FootRank.b59049_34521[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 25452874 (mod 2^26)`, i.e. `w ≡ 3181609 (mod 2^23)`: `d` is Called via `of729_48` gate 0 and Foot gate `b81_19[0]`. -/
theorem class3_u26_r25452874 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (3181609 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 3181609) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_19 (G := Row314FootRank.b81_19[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 53385114 (mod 2^26)`, i.e. `w ≡ 6673139 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_23[0]`. -/
theorem class3_u26_r53385114 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (6673139 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 6673139) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 29300634 (mod 2^26)`, i.e. `w ≡ 3662579 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_188[0]`. -/
theorem class3_u26_r29300634 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (3662579 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 3662579) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 61413274 (mod 2^26)`, i.e. `w ≡ 7676659 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_257[17]`. -/
theorem class3_u26_r61413274 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (7676659 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 7676659) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 65771418 (mod 2^26)`, i.e. `w ≡ 8221427 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b19683_7263[5]`. -/
theorem class3_u26_r65771418 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (8221427 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 8221427) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 66197554 (mod 2^26)`, i.e. `w ≡ 8274694 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_157[1]`. -/
theorem class3_u26_r66197554 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (8274694 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 8274694) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 17635378 (mod 2^26)`, i.e. `w ≡ 2204422 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b2187_20[12]`. -/
theorem class3_u26_r17635378 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2204422 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 2204422) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 63051826 (mod 2^26)`, i.e. `w ≡ 7881478 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b2187_492[15]`. -/
theorem class3_u26_r63051826 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (7881478 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 7881478) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30086018 (mod 2^26)`, i.e. `w ≡ 3760752 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_22[0]`. -/
theorem class3_u26_r30086018 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (3760752 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 3760752) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 5149570 (mod 2^26)`, i.e. `w ≡ 643696 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_212[29]`. -/
theorem class3_u26_r5149570 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (643696 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 643696) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 10523522 (mod 2^26)`, i.e. `w ≡ 1315440 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_507[8]`. -/
theorem class3_u26_r10523522 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1315440 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 1315440) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_507 (G := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2036610 (mod 2^26)`, i.e. `w ≡ 254576 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b6561_3663[12]`. -/
theorem class3_u26_r2036610 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (254576 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 254576) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 13374338 (mod 2^26)`, i.e. `w ≡ 1671792 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b59049_49106[1]`. -/
theorem class3_u26_r13374338 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1671792 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 1671792) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_49106 (G := Row314FootRank.b59049_49106[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 49777642 (mod 2^26)`, i.e. `w ≡ 6222205 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_23[0]`. -/
theorem class3_u26_r49777642 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (6222205 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 6222205) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 57805802 (mod 2^26)`, i.e. `w ≡ 7225725 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[17]`. -/
theorem class3_u26_r57805802 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (7225725 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 7225725) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2083818 (mod 2^26)`, i.e. `w ≡ 260477 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_116[6]`. -/
theorem class3_u26_r2083818 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (260477 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 260477) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_116 (G := Row314FootRank.b243_116[6]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 16713834 (mod 2^26)`, i.e. `w ≡ 2089229 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_22[0]`. -/
theorem class3_u26_r16713834 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2089229 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 2089229) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 24447082 (mod 2^26)`, i.e. `w ≡ 3055885 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_14[17]`. -/
theorem class3_u26_r24447082 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (3055885 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 3055885) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_14 (G := Row314FootRank.b729_14[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 66783338 (mod 2^26)`, i.e. `w ≡ 8347917 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class3_u26_r66783338 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (8347917 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 8347917) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 15009898 (mod 2^26)`, i.e. `w ≡ 1876237 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b59049_34521[15]`. -/
theorem class3_u26_r15009898 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1876237 + 2^23 * t)) :=
  atom_3 (m := 23) (r := 1876237) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_34521 (G := Row314FootRank.b59049_34521[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 69500570 (mod 2^27)`, i.e. `w ≡ 8687571 (mod 2^24)`: `d` is Called via `of729_13` gate 0 and Foot gate `b243_0[12]`. -/
theorem class3_u27_r69500570 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (8687571 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 8687571) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_0 (G := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 105144650 (mod 2^27)`, i.e. `w ≡ 13143081 (mod 2^24)`: `d` is Called via `of729_48` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u27_r105144650 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (13143081 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 13143081) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 32151450 (mod 2^27)`, i.e. `w ≡ 4018931 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_69[0]`. -/
theorem class3_u27_r32151450 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (4018931 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 4018931) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 54335386 (mod 2^27)`, i.e. `w ≡ 6791923 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_27[0]`. -/
theorem class3_u27_r54335386 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (6791923 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 6791923) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 34740122 (mod 2^27)`, i.e. `w ≡ 4342515 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_130[8]`. -/
theorem class3_u27_r34740122 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (4342515 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 4342515) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 21321626 (mod 2^27)`, i.e. `w ≡ 2665203 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_328[0]`. -/
theorem class3_u27_r21321626 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2665203 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 2665203) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 127391642 (mod 2^27)`, i.e. `w ≡ 15923955 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_47[14]`. -/
theorem class3_u27_r127391642 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (15923955 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 15923955) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 70391706 (mod 2^27)`, i.e. `w ≡ 8798963 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_269[0]`. -/
theorem class3_u27_r70391706 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (8798963 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 8798963) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 88414106 (mod 2^27)`, i.e. `w ≡ 11051763 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_25[0]`. -/
theorem class3_u27_r88414106 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (11051763 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 11051763) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 9639986 (mod 2^27)`, i.e. `w ≡ 1204998 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_22[0]`. -/
theorem class3_u27_r9639986 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1204998 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 1204998) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 128456754 (mod 2^27)`, i.e. `w ≡ 16057094 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_212[29]`. -/
theorem class3_u27_r128456754 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (16057094 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 16057094) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 109778994 (mod 2^27)`, i.e. `w ≡ 13722374 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b6561_3663[12]`. -/
theorem class3_u27_r109778994 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (13722374 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 13722374) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 122370154 (mod 2^27)`, i.e. `w ≡ 15296269 (mod 2^24)`: `d` is Called via `of729_87` gate 0 and Foot gate `b81_73[0]`. -/
theorem class3_u27_r122370154 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (15296269 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 15296269) Row314FootCallerCheap.Paired.of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_73 (G := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 24424842 (mod 2^27)`, i.e. `w ≡ 3053105 (mod 2^24)`: `d` is Called via `of729_185` gate 0 and Foot gate `b81_28[1]`. -/
theorem class3_u27_r24424842 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (3053105 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 3053105) Row314FootCallerCheap.Paired.of729_185
    (g := Row314JointCheap.book729_185[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 150282 (mod 2^27)`, i.e. `w ≡ 18785 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_189[24]`. -/
theorem class3_u27_r150282 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (18785 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 18785) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_189 (G := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 39275274 (mod 2^27)`, i.e. `w ≡ 4909409 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_22[0]`. -/
theorem class3_u27_r39275274 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (4909409 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 4909409) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 117394186 (mod 2^27)`, i.e. `w ≡ 14674273 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class3_u27_r117394186 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (14674273 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 14674273) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 5051266 (mod 2^27)`, i.e. `w ≡ 631408 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_23[0]`. -/
theorem class3_u27_r5051266 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (631408 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 631408) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 91100034 (mod 2^27)`, i.e. `w ≡ 11387504 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_188[0]`. -/
theorem class3_u27_r91100034 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (11387504 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 11387504) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 21107586 (mod 2^27)`, i.e. `w ≡ 2638448 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_257[17]`. -/
theorem class3_u27_r21107586 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2638448 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 2638448) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 29823874 (mod 2^27)`, i.e. `w ≡ 3727984 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b19683_7263[5]`. -/
theorem class3_u27_r29823874 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (3727984 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 3727984) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 104283402 (mod 2^27)`, i.e. `w ≡ 13035425 (mod 2^24)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_130[7]`. -/
theorem class3_u27_r104283402 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (13035425 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 13035425) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 66010378 (mod 2^27)`, i.e. `w ≡ 8251297 (mod 2^24)`: `d` is Called via `of729_357` gate 0 and Foot gate `b6561_342[2]`. -/
theorem class3_u27_r66010378 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (8251297 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 8251297) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_342 (G := Row314FootRank.b6561_342[2]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 95652842 (mod 2^27)`, i.e. `w ≡ 11956605 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_69[0]`. -/
theorem class3_u27_r95652842 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (11956605 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 11956605) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 117836778 (mod 2^27)`, i.e. `w ≡ 14729597 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_27[0]`. -/
theorem class3_u27_r117836778 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (14729597 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 14729597) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 98241514 (mod 2^27)`, i.e. `w ≡ 12280189 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_184[13]`. -/
theorem class3_u27_r98241514 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (12280189 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 12280189) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_184 (G := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 84823018 (mod 2^27)`, i.e. `w ≡ 10602877 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_328[0]`. -/
theorem class3_u27_r84823018 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (10602877 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 10602877) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 56675306 (mod 2^27)`, i.e. `w ≡ 7084413 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_209[1]`. -/
theorem class3_u27_r56675306 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (7084413 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 7084413) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_209 (G := Row314FootRank.b729_209[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 133893098 (mod 2^27)`, i.e. `w ≡ 16736637 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_269[0]`. -/
theorem class3_u27_r133893098 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (16736637 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 16736637) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 17697770 (mod 2^27)`, i.e. `w ≡ 2212221 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_25[0]`. -/
theorem class3_u27_r17697770 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2212221 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 2212221) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 46386154 (mod 2^27)`, i.e. `w ≡ 5798269 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_7[18]`. -/
theorem class3_u27_r46386154 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (5798269 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 5798269) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_7 (G := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 111463402 (mod 2^27)`, i.e. `w ≡ 13932925 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[7]`. -/
theorem class3_u27_r111463402 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (13932925 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 13932925) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 73960426 (mod 2^27)`, i.e. `w ≡ 9245053 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_386[9]`. -/
theorem class3_u27_r73960426 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (9245053 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 9245053) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_386 (G := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 9604074 (mod 2^27)`, i.e. `w ≡ 1200509 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_638[8]`. -/
theorem class3_u27_r9604074 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (1200509 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 1200509) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_638 (G := Row314FootRank.b729_638[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 104844266 (mod 2^27)`, i.e. `w ≡ 13105533 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_86[0]`. -/
theorem class3_u27_r104844266 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (13105533 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 13105533) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_86 (G := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 75827306 (mod 2^27)`, i.e. `w ≡ 9478413 (mod 2^24)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_23[0]`. -/
theorem class3_u27_r75827306 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (9478413 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 9478413) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 123996266 (mod 2^27)`, i.e. `w ≡ 15499533 (mod 2^24)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_257[17]`. -/
theorem class3_u27_r123996266 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (15499533 + 2^24 * t)) :=
  atom_3 (m := 24) (r := 15499533) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 161775258 (mod 2^28)`, i.e. `w ≡ 20221907 (mod 2^25)`: `d` is Called via `of729_13` gate 0 and Foot gate `b81_64[0]`. -/
theorem class3_u28_r161775258 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (20221907 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 20221907) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 259708826 (mod 2^28)`, i.e. `w ≡ 32463603 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_55[0]`. -/
theorem class3_u28_r259708826 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (32463603 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 32463603) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_55 (G := Row314FootRank.b243_55[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 246716314 (mod 2^28)`, i.e. `w ≡ 30839539 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_206[0]`. -/
theorem class3_u28_r246716314 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (30839539 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 30839539) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_206 (G := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 62363546 (mod 2^28)`, i.e. `w ≡ 7795443 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_452[0]`. -/
theorem class3_u28_r62363546 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (7795443 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 7795443) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_452 (G := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 51845018 (mod 2^28)`, i.e. `w ≡ 6480627 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b27_13[23]`. -/
theorem class3_u28_r51845018 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (6480627 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 6480627) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of27_13 (G := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30250906 (mod 2^28)`, i.e. `w ≡ 3781363 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_88[17]`. -/
theorem class3_u28_r30250906 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (3781363 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 3781363) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_88 (G := Row314FootRank.b243_88[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4265882 (mod 2^28)`, i.e. `w ≡ 533235 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_147[0]`. -/
theorem class3_u28_r4265882 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (533235 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 533235) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_147 (G := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 72423322 (mod 2^28)`, i.e. `w ≡ 9052915 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_65[0]`. -/
theorem class3_u28_r72423322 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (9052915 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 9052915) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_65 (G := Row314FootRank.b243_65[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 262903706 (mod 2^28)`, i.e. `w ≡ 32862963 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_124[19]`. -/
theorem class3_u28_r262903706 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (32862963 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 32862963) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_124 (G := Row314FootRank.b729_124[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 262084658 (mod 2^28)`, i.e. `w ≡ 32760582 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_23[0]`. -/
theorem class3_u28_r262084658 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (32760582 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 32760582) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 241506354 (mod 2^28)`, i.e. `w ≡ 30188294 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_188[0]`. -/
theorem class3_u28_r241506354 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (30188294 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 30188294) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 89987122 (mod 2^28)`, i.e. `w ≡ 11248390 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_257[17]`. -/
theorem class3_u28_r89987122 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (11248390 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 11248390) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 142284850 (mod 2^28)`, i.e. `w ≡ 17785606 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b19683_7263[5]`. -/
theorem class3_u28_r142284850 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (17785606 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 17785606) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 147535978 (mod 2^28)`, i.e. `w ≡ 18441997 (mod 2^25)`: `d` is Called via `of729_87` gate 0 and Foot gate `b81_28[0]`. -/
theorem class3_u28_r147535978 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (18441997 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 18441997) Row314FootCallerCheap.Paired.of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 64868730 (mod 2^28)`, i.e. `w ≡ 8108591 (mod 2^25)`: `d` is Called via `of729_90` gate 0 and Foot gate `b243_22[0]`. -/
theorem class3_u28_r64868730 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (8108591 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 8108591) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 221106554 (mod 2^28)`, i.e. `w ≡ 27638319 (mod 2^25)`: `d` is Called via `of729_90` gate 0 and Foot gate `b2187_18[22]`. -/
theorem class3_u28_r221106554 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (27638319 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 27638319) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_18 (G := Row314FootRank.b2187_18[22]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 202445834 (mod 2^28)`, i.e. `w ≡ 25305729 (mod 2^25)`: `d` is Called via `of729_131` gate 5 and Foot gate `b81_28[1]`. -/
theorem class3_u28_r202445834 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (25305729 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 25305729) Row314FootCallerCheap.Paired.of729_131
    (g := Row314JointCheap.book729_131[5]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 123423498 (mod 2^28)`, i.e. `w ≡ 15427937 (mod 2^25)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_23[0]`. -/
theorem class3_u28_r123423498 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (15427937 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 15427937) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 155536138 (mod 2^28)`, i.e. `w ≡ 19442017 (mod 2^25)`: `d` is Called via `of729_212` gate 0 and Foot gate `b729_257[17]`. -/
theorem class3_u28_r155536138 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (19442017 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 19442017) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 96801666 (mod 2^28)`, i.e. `w ≡ 12100208 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_69[0]`. -/
theorem class3_u28_r96801666 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (12100208 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 12100208) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 141169538 (mod 2^28)`, i.e. `w ≡ 17646192 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_27[0]`. -/
theorem class3_u28_r141169538 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (17646192 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 17646192) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 101979010 (mod 2^28)`, i.e. `w ≡ 12747376 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_130[8]`. -/
theorem class3_u28_r101979010 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (12747376 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 12747376) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 75142018 (mod 2^28)`, i.e. `w ≡ 9392752 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_328[0]`. -/
theorem class3_u28_r75142018 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (9392752 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 9392752) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 18846594 (mod 2^28)`, i.e. `w ≡ 2355824 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_47[14]`. -/
theorem class3_u28_r18846594 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (2355824 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 2355824) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 173282178 (mod 2^28)`, i.e. `w ≡ 21660272 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_269[0]`. -/
theorem class3_u28_r173282178 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (21660272 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 21660272) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 209326978 (mod 2^28)`, i.e. `w ≡ 26165872 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_25[0]`. -/
theorem class3_u28_r209326978 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (26165872 + 2^25 * t)) :=
  atom_3 (m := 25) (r := 26165872) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

end CollatzConjecture.Row314FloorAtomsCalled
