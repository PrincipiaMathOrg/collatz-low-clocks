import Collatz.Community.Ledger.Row314FloorAtomsCalledCore

/-! Called Floor atoms for cell-18 class1 (part lean-403cee9b5f1d), first half: 110 atoms.
Each is an unconditional `Swapped` at the Middle rank, via `Row314FloorAtomsCalled.atom_*`. -/

namespace CollatzConjecture.Row314FloorAtomsCalled
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

/-- `z ≡ 994100 (mod 2^20)`, i.e. `w ≡ 124262 (mod 2^17)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_28[1]`. -/
theorem class1_u20_r994100 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (124262 + 2^17 * t)) :=
  atom_1 (m := 17) (r := 124262) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 561380 (mod 2^21)`, i.e. `w ≡ 70172 (mod 2^18)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_64[0]`. -/
theorem class1_u21_r561380 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (70172 + 2^18 * t)) :=
  atom_1 (m := 18) (r := 70172) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1741028 (mod 2^22)`, i.e. `w ≡ 217628 (mod 2^19)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u22_r1741028 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (217628 + 2^19 * t)) :=
  atom_1 (m := 19) (r := 217628) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2000028 (mod 2^22)`, i.e. `w ≡ 250003 (mod 2^19)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_64[0]`. -/
theorem class1_u22_r2000028 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (250003 + 2^19 * t)) :=
  atom_1 (m := 19) (r := 250003) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 3501524 (mod 2^22)`, i.e. `w ≡ 437690 (mod 2^19)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u22_r3501524 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (437690 + 2^19 * t)) :=
  atom_1 (m := 19) (r := 437690) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 6132396 (mod 2^23)`, i.e. `w ≡ 766549 (mod 2^20)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_64[0]`. -/
theorem class1_u23_r6132396 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (766549 + 2^20 * t)) :=
  atom_1 (m := 20) (r := 766549) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4177540 (mod 2^23)`, i.e. `w ≡ 522192 (mod 2^20)`: `d` is Called via `of729_90` gate 0 and Foot gate `b729_491[12]`. -/
theorem class1_u23_r4177540 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (522192 + 2^20 * t)) :=
  atom_1 (m := 20) (r := 522192) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_491 (G := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4359324 (mod 2^23)`, i.e. `w ≡ 544915 (mod 2^20)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u23_r4359324 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (544915 + 2^20 * t)) :=
  atom_1 (m := 20) (r := 544915) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1860436 (mod 2^23)`, i.e. `w ≡ 232554 (mod 2^20)`: `d` is Called via `of729_656` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u23_r1860436 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (232554 + 2^20 * t)) :=
  atom_1 (m := 20) (r := 232554) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 14864612 (mod 2^24)`, i.e. `w ≡ 1858076 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_157[1]`. -/
theorem class1_u24_r14864612 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1858076 + 2^21 * t)) :=
  atom_1 (m := 21) (r := 1858076) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2724068 (mod 2^24)`, i.e. `w ≡ 340508 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_20[12]`. -/
theorem class1_u24_r2724068 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (340508 + 2^21 * t)) :=
  atom_1 (m := 21) (r := 340508) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 14078180 (mod 2^24)`, i.e. `w ≡ 1759772 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_492[15]`. -/
theorem class1_u24_r14078180 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1759772 + 2^21 * t)) :=
  atom_1 (m := 21) (r := 1759772) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 11899564 (mod 2^24)`, i.e. `w ≡ 1487445 (mod 2^21)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_28[0]`. -/
theorem class1_u24_r11899564 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1487445 + 2^21 * t)) :=
  atom_1 (m := 21) (r := 1487445) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8792884 (mod 2^24)`, i.e. `w ≡ 1099110 (mod 2^21)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u24_r8792884 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1099110 + 2^21 * t)) :=
  atom_1 (m := 21) (r := 1099110) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 7471412 (mod 2^24)`, i.e. `w ≡ 933926 (mod 2^21)`: `d` is Called via `of729_357` gate 0 and Foot gate `b81_73[0]`. -/
theorem class1_u24_r7471412 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (933926 + 2^21 * t)) :=
  atom_1 (m := 21) (r := 933926) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_73 (G := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 725220 (mod 2^25)`, i.e. `w ≡ 90652 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_22[0]`. -/
theorem class1_u25_r725220 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (90652 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 90652) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30429412 (mod 2^25)`, i.e. `w ≡ 3803676 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_212[29]`. -/
theorem class1_u25_r30429412 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3803676 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 3803676) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 25759972 (mod 2^25)`, i.e. `w ≡ 3219996 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b6561_3663[12]`. -/
theorem class1_u25_r25759972 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3219996 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 3219996) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 5750404 (mod 2^25)`, i.e. `w ≡ 718800 (mod 2^22)`: `d` is Called via `of729_90` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u25_r5750404 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (718800 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 718800) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 22217884 (mod 2^25)`, i.e. `w ≡ 2777235 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_157[1]`. -/
theorem class1_u25_r22217884 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2777235 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 2777235) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 31491228 (mod 2^25)`, i.e. `w ≡ 3936403 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b2187_20[12]`. -/
theorem class1_u25_r31491228 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3936403 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 3936403) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 20645020 (mod 2^25)`, i.e. `w ≡ 2580627 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b2187_492[15]`. -/
theorem class1_u25_r20645020 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2580627 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 2580627) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2228532 (mod 2^25)`, i.e. `w ≡ 278566 (mod 2^22)`: `d` is Called via `of729_357` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u25_r2228532 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (278566 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 278566) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 23457236 (mod 2^25)`, i.e. `w ≡ 2932154 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_22[0]`. -/
theorem class1_u25_r23457236 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2932154 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 2932154) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 27323860 (mod 2^25)`, i.e. `w ≡ 3415482 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_14[17]`. -/
theorem class1_u25_r27323860 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3415482 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 3415482) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_14 (G := Row314FootRank.b729_14[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 14937556 (mod 2^25)`, i.e. `w ≡ 1867194 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class1_u25_r14937556 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1867194 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 1867194) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 22605268 (mod 2^25)`, i.e. `w ≡ 2825658 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b59049_34521[15]`. -/
theorem class1_u25_r22605268 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2825658 + 2^22 * t)) :=
  atom_1 (m := 22) (r := 2825658) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_34521 (G := Row314FootRank.b59049_34521[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 13594100 (mod 2^26)`, i.e. `w ≡ 1699262 (mod 2^23)`: `d` is Called via `of729_48` gate 0 and Foot gate `b81_19[0]`. -/
theorem class1_u26_r13594100 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1699262 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 1699262) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_19 (G := Row314FootRank.b81_19[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30281956 (mod 2^26)`, i.e. `w ≡ 3785244 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_23[0]`. -/
theorem class1_u26_r30281956 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3785244 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 3785244) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 25137380 (mod 2^26)`, i.e. `w ≡ 3142172 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_188[0]`. -/
theorem class1_u26_r25137380 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3142172 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 3142172) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 54366436 (mod 2^26)`, i.e. `w ≡ 6795804 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_257[17]`. -/
theorem class1_u26_r54366436 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6795804 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 6795804) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 332004 (mod 2^26)`, i.e. `w ≡ 41500 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b19683_7263[5]`. -/
theorem class1_u26_r332004 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (41500 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 41500) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1610412 (mod 2^26)`, i.e. `w ≡ 201301 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_157[1]`. -/
theorem class1_u26_r1610412 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (201301 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 201301) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 57250476 (mod 2^26)`, i.e. `w ≡ 7156309 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b2187_20[12]`. -/
theorem class1_u26_r57250476 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (7156309 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 7156309) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 59282092 (mod 2^26)`, i.e. `w ≡ 7410261 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b2187_492[15]`. -/
theorem class1_u26_r59282092 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (7410261 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 7410261) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 27493532 (mod 2^26)`, i.e. `w ≡ 3436691 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_22[0]`. -/
theorem class1_u26_r27493532 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3436691 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 3436691) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 19793052 (mod 2^26)`, i.e. `w ≡ 2474131 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_212[29]`. -/
theorem class1_u26_r19793052 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2474131 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 2474131) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 35914908 (mod 2^26)`, i.e. `w ≡ 4489363 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_507[8]`. -/
theorem class1_u26_r35914908 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (4489363 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 4489363) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_507 (G := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 10454172 (mod 2^26)`, i.e. `w ≡ 1306771 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b6561_3663[12]`. -/
theorem class1_u26_r10454172 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1306771 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 1306771) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 44467356 (mod 2^26)`, i.e. `w ≡ 5558419 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b59049_49106[1]`. -/
theorem class1_u26_r44467356 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (5558419 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 5558419) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_49106 (G := Row314FootRank.b59049_49106[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 19459540 (mod 2^26)`, i.e. `w ≡ 2432442 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_23[0]`. -/
theorem class1_u26_r19459540 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2432442 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 2432442) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 43544020 (mod 2^26)`, i.e. `w ≡ 5443002 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[17]`. -/
theorem class1_u26_r43544020 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (5443002 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 5443002) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 10595796 (mod 2^26)`, i.e. `w ≡ 1324474 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_116[6]`. -/
theorem class1_u26_r10595796 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1324474 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 1324474) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_116 (G := Row314FootRank.b243_116[6]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 54485844 (mod 2^26)`, i.e. `w ≡ 6810730 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_22[0]`. -/
theorem class1_u26_r54485844 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6810730 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 6810730) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 10576724 (mod 2^26)`, i.e. `w ≡ 1322090 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_14[17]`. -/
theorem class1_u26_r10576724 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1322090 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 1322090) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_14 (G := Row314FootRank.b729_14[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 3367764 (mod 2^26)`, i.e. `w ≡ 420970 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class1_u26_r3367764 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (420970 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 420970) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 49374036 (mod 2^26)`, i.e. `w ≡ 6171754 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b59049_34521[15]`. -/
theorem class1_u26_r49374036 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6171754 + 2^23 * t)) :=
  atom_1 (m := 23) (r := 6171754) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_34521 (G := Row314FootRank.b59049_34521[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 11519460 (mod 2^27)`, i.e. `w ≡ 1439932 (mod 2^24)`: `d` is Called via `of729_13` gate 0 and Foot gate `b243_0[12]`. -/
theorem class1_u27_r11519460 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1439932 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 1439932) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_0 (G := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 118451700 (mod 2^27)`, i.e. `w ≡ 14806462 (mod 2^24)`: `d` is Called via `of729_48` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u27_r118451700 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (14806462 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 14806462) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 33689828 (mod 2^27)`, i.e. `w ≡ 4211228 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_69[0]`. -/
theorem class1_u27_r33689828 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (4211228 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 4211228) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 100241636 (mod 2^27)`, i.e. `w ≡ 12530204 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_27[0]`. -/
theorem class1_u27_r100241636 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (12530204 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 12530204) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 41455844 (mod 2^27)`, i.e. `w ≡ 5181980 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_130[8]`. -/
theorem class1_u27_r41455844 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (5181980 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 5181980) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1200356 (mod 2^27)`, i.e. `w ≡ 150044 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_328[0]`. -/
theorem class1_u27_r1200356 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (150044 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 150044) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 50974948 (mod 2^27)`, i.e. `w ≡ 6371868 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_47[14]`. -/
theorem class1_u27_r50974948 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6371868 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 6371868) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 14192868 (mod 2^27)`, i.e. `w ≡ 1774108 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_269[0]`. -/
theorem class1_u27_r14192868 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1774108 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 1774108) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 68260068 (mod 2^27)`, i.e. `w ≡ 8532508 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_25[0]`. -/
theorem class1_u27_r68260068 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (8532508 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 8532508) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 100373164 (mod 2^27)`, i.e. `w ≡ 12546645 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_22[0]`. -/
theorem class1_u27_r100373164 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (12546645 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 12546645) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 54170284 (mod 2^27)`, i.e. `w ≡ 6771285 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_212[29]`. -/
theorem class1_u27_r54170284 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6771285 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 6771285) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 132354732 (mod 2^27)`, i.e. `w ≡ 16544341 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b6561_3663[12]`. -/
theorem class1_u27_r132354732 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (16544341 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 16544341) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 35910484 (mod 2^27)`, i.e. `w ≡ 4488810 (mod 2^24)`: `d` is Called via `of729_87` gate 0 and Foot gate `b81_73[0]`. -/
theorem class1_u27_r35910484 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (4488810 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 4488810) Row314FootCallerCheap.Paired.of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_73 (G := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 10510004 (mod 2^27)`, i.e. `w ≡ 1313750 (mod 2^24)`: `d` is Called via `of729_185` gate 0 and Foot gate `b81_28[1]`. -/
theorem class1_u27_r10510004 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1313750 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 1313750) Row314FootCallerCheap.Paired.of729_185
    (g := Row314JointCheap.book729_185[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 71904052 (mod 2^27)`, i.e. `w ≡ 8988006 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_189[24]`. -/
theorem class1_u27_r71904052 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (8988006 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 8988006) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_189 (G := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 55061300 (mod 2^27)`, i.e. `w ≡ 6882662 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_22[0]`. -/
theorem class1_u27_r55061300 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6882662 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 6882662) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 20982580 (mod 2^27)`, i.e. `w ≡ 2622822 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class1_u27_r20982580 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2622822 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 2622822) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 86607004 (mod 2^27)`, i.e. `w ≡ 10825875 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_23[0]`. -/
theorem class1_u27_r86607004 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (10825875 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 10825875) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 76317852 (mod 2^27)`, i.e. `w ≡ 9539731 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_188[0]`. -/
theorem class1_u27_r76317852 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (9539731 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 9539731) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 558236 (mod 2^27)`, i.e. `w ≡ 69779 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_257[17]`. -/
theorem class1_u27_r558236 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (69779 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 69779) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 26707100 (mod 2^27)`, i.e. `w ≡ 3338387 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b19683_7263[5]`. -/
theorem class1_u27_r26707100 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3338387 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 3338387) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 115867956 (mod 2^27)`, i.e. `w ≡ 14483494 (mod 2^24)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_130[7]`. -/
theorem class1_u27_r115867956 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (14483494 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 14483494) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1048884 (mod 2^27)`, i.e. `w ≡ 131110 (mod 2^24)`: `d` is Called via `of729_357` gate 0 and Foot gate `b6561_342[2]`. -/
theorem class1_u27_r1048884 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (131110 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 131110) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_342 (G := Row314FootRank.b6561_342[2]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 89976276 (mod 2^27)`, i.e. `w ≡ 11247034 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_69[0]`. -/
theorem class1_u27_r89976276 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (11247034 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 11247034) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 22310356 (mod 2^27)`, i.e. `w ≡ 2788794 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_27[0]`. -/
theorem class1_u27_r22310356 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2788794 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 2788794) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 97742292 (mod 2^27)`, i.e. `w ≡ 12217786 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_184[13]`. -/
theorem class1_u27_r97742292 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (12217786 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 12217786) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_184 (G := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 57486804 (mod 2^27)`, i.e. `w ≡ 7185850 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_328[0]`. -/
theorem class1_u27_r57486804 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (7185850 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 7185850) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 107261396 (mod 2^27)`, i.e. `w ≡ 13407674 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_209[1]`. -/
theorem class1_u27_r107261396 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (13407674 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 13407674) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_209 (G := Row314FootRank.b729_209[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 70479316 (mod 2^27)`, i.e. `w ≡ 8809914 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_269[0]`. -/
theorem class1_u27_r70479316 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (8809914 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 8809914) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 124546516 (mod 2^27)`, i.e. `w ≡ 15568314 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_25[0]`. -/
theorem class1_u27_r124546516 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (15568314 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 15568314) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 76393940 (mod 2^27)`, i.e. `w ≡ 9549242 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_7[18]`. -/
theorem class1_u27_r76393940 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (9549242 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 9549242) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_7 (G := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 3190228 (mod 2^27)`, i.e. `w ≡ 398778 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[7]`. -/
theorem class1_u27_r3190228 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (398778 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 398778) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 24899028 (mod 2^27)`, i.e. `w ≡ 3112378 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_386[9]`. -/
theorem class1_u27_r24899028 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3112378 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 3112378) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_386 (G := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 100265428 (mod 2^27)`, i.e. `w ≡ 12533178 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_638[8]`. -/
theorem class1_u27_r100265428 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (12533178 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 12533178) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_638 (G := Row314FootRank.b729_638[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 117550548 (mod 2^27)`, i.e. `w ≡ 14693818 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_86[0]`. -/
theorem class1_u27_r117550548 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (14693818 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 14693818) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_86 (G := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30499668 (mod 2^27)`, i.e. `w ≡ 3812458 (mod 2^24)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_23[0]`. -/
theorem class1_u27_r30499668 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3812458 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 3812458) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 40788820 (mod 2^27)`, i.e. `w ≡ 5098602 (mod 2^24)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_257[17]`. -/
theorem class1_u27_r40788820 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (5098602 + 2^24 * t)) :=
  atom_1 (m := 24) (r := 5098602) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 154125796 (mod 2^28)`, i.e. `w ≡ 19265724 (mod 2^25)`: `d` is Called via `of729_13` gate 0 and Foot gate `b81_64[0]`. -/
theorem class1_u28_r154125796 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (19265724 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 19265724) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 179491044 (mod 2^28)`, i.e. `w ≡ 22436380 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_55[0]`. -/
theorem class1_u28_r179491044 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (22436380 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 22436380) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_55 (G := Row314FootRank.b243_55[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 140513508 (mod 2^28)`, i.e. `w ≡ 17564188 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_206[0]`. -/
theorem class1_u28_r140513508 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (17564188 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 17564188) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_206 (G := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 124326116 (mod 2^28)`, i.e. `w ≡ 15540764 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_452[0]`. -/
theorem class1_u28_r124326116 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (15540764 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 15540764) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_452 (G := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 92770532 (mod 2^28)`, i.e. `w ≡ 11596316 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b27_13[23]`. -/
theorem class1_u28_r92770532 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (11596316 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 11596316) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of27_13 (G := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 27988196 (mod 2^28)`, i.e. `w ≡ 3498524 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_88[17]`. -/
theorem class1_u28_r27988196 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3498524 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 3498524) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_88 (G := Row314FootRank.b243_88[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 218468580 (mod 2^28)`, i.e. `w ≡ 27308572 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_147[0]`. -/
theorem class1_u28_r218468580 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (27308572 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 27308572) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_147 (G := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 154505444 (mod 2^28)`, i.e. `w ≡ 19313180 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_65[0]`. -/
theorem class1_u28_r154505444 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (19313180 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 19313180) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_65 (G := Row314FootRank.b243_65[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 189075684 (mod 2^28)`, i.e. `w ≡ 23634460 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_124[19]`. -/
theorem class1_u28_r189075684 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (23634460 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 23634460) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_124 (G := Row314FootRank.b729_124[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 186618540 (mod 2^28)`, i.e. `w ≡ 23327317 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_23[0]`. -/
theorem class1_u28_r186618540 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (23327317 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 23327317) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 124883628 (mod 2^28)`, i.e. `w ≡ 15610453 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_188[0]`. -/
theorem class1_u28_r124883628 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (15610453 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 15610453) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 207196844 (mod 2^28)`, i.e. `w ≡ 25899605 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_257[17]`. -/
theorem class1_u28_r207196844 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (25899605 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 25899605) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 95654572 (mod 2^28)`, i.e. `w ≡ 11956821 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b19683_7263[5]`. -/
theorem class1_u28_r95654572 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (11956821 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 11956821) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 111407956 (mod 2^28)`, i.e. `w ≡ 13925994 (mod 2^25)`: `d` is Called via `of729_87` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u28_r111407956 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (13925994 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 13925994) Row314FootCallerCheap.Paired.of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 131841668 (mod 2^28)`, i.e. `w ≡ 16480208 (mod 2^25)`: `d` is Called via `of729_90` gate 0 and Foot gate `b243_22[0]`. -/
theorem class1_u28_r131841668 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (16480208 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 16480208) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 63684228 (mod 2^28)`, i.e. `w ≡ 7960528 (mod 2^25)`: `d` is Called via `of729_90` gate 0 and Foot gate `b2187_18[22]`. -/
theorem class1_u28_r63684228 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (7960528 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 7960528) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_18 (G := Row314FootRank.b2187_18[22]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 7702068 (mod 2^28)`, i.e. `w ≡ 962758 (mod 2^25)`: `d` is Called via `of729_131` gate 5 and Foot gate `b81_28[1]`. -/
theorem class1_u28_r7702068 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (962758 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 962758) Row314FootCallerCheap.Paired.of729_131
    (g := Row314JointCheap.book729_131[5]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 39070516 (mod 2^28)`, i.e. `w ≡ 4883814 (mod 2^25)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_23[0]`. -/
theorem class1_u28_r39070516 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (4883814 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 4883814) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 135408436 (mod 2^28)`, i.e. `w ≡ 16926054 (mod 2^25)`: `d` is Called via `of729_212` gate 0 and Foot gate `b729_257[17]`. -/
theorem class1_u28_r135408436 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (16926054 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 16926054) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 227640476 (mod 2^28)`, i.e. `w ≡ 28455059 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_69[0]`. -/
theorem class1_u28_r227640476 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (28455059 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 28455059) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 92308636 (mod 2^28)`, i.e. `w ≡ 11538579 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_27[0]`. -/
theorem class1_u28_r92308636 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (11538579 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 11538579) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 243172508 (mod 2^28)`, i.e. `w ≡ 30396563 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_130[8]`. -/
theorem class1_u28_r243172508 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (30396563 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 30396563) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 162661532 (mod 2^28)`, i.e. `w ≡ 20332691 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_328[0]`. -/
theorem class1_u28_r162661532 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (20332691 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 20332691) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 262210716 (mod 2^28)`, i.e. `w ≡ 32776339 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_47[14]`. -/
theorem class1_u28_r262210716 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (32776339 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 32776339) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 188646556 (mod 2^28)`, i.e. `w ≡ 23580819 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_269[0]`. -/
theorem class1_u28_r188646556 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (23580819 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 23580819) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 28345500 (mod 2^28)`, i.e. `w ≡ 3543187 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_25[0]`. -/
theorem class1_u28_r28345500 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3543187 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 3543187) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

end CollatzConjecture.Row314FloorAtomsCalled
