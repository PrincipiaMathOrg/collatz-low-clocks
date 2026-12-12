import Collatz.Community.Ledger.Row314FloorAtomsCalledCore

/-! Called Floor atoms for cell-18 class4 (part lean-403cee9b5f1d), first half: 110 atoms.
Each is an unconditional `Swapped` at the Middle rank, via `Row314FloorAtomsCalled.atom_*`. -/

namespace CollatzConjecture.Row314FloorAtomsCalled
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

/-- `z ≡ 690503 (mod 2^20)`, i.e. `w ≡ 86312 (mod 2^17)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_28[1]`. -/
theorem class4_u20_r690503 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (86312 + 2^17 * t)) :=
  atom_4 (m := 17) (r := 86312) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1373527 (mod 2^21)`, i.e. `w ≡ 171690 (mod 2^18)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_64[0]`. -/
theorem class4_u21_r1373527 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (171690 + 2^18 * t)) :=
  atom_4 (m := 18) (r := 171690) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2815319 (mod 2^22)`, i.e. `w ≡ 351914 (mod 2^19)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u22_r2815319 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (351914 + 2^19 * t)) :=
  atom_4 (m := 19) (r := 351914) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2669567 (mod 2^22)`, i.e. `w ≡ 333695 (mod 2^19)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_64[0]`. -/
theorem class4_u22_r2669567 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (333695 + 2^19 * t)) :=
  atom_4 (m := 19) (r := 333695) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1948455 (mod 2^22)`, i.e. `w ≡ 243556 (mod 2^19)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u22_r1948455 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (243556 + 2^19 * t)) :=
  atom_4 (m := 19) (r := 243556) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 26415 (mod 2^23)`, i.e. `w ≡ 3301 (mod 2^20)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_64[0]`. -/
theorem class4_u23_r26415 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3301 + 2^20 * t)) :=
  atom_4 (m := 20) (r := 3301) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 6789175 (mod 2^23)`, i.e. `w ≡ 848646 (mod 2^20)`: `d` is Called via `of729_90` gate 0 and Foot gate `b729_491[12]`. -/
theorem class4_u23_r6789175 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (848646 + 2^20 * t)) :=
  atom_4 (m := 20) (r := 848646) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_491 (G := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 5553151 (mod 2^23)`, i.e. `w ≡ 694143 (mod 2^20)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u23_r5553151 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (694143 + 2^20 * t)) :=
  atom_4 (m := 20) (r := 694143) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1110951 (mod 2^23)`, i.e. `w ≡ 138868 (mod 2^20)`: `d` is Called via `of729_656` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u23_r1110951 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (138868 + 2^20 * t)) :=
  atom_4 (m := 20) (r := 138868) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 13088087 (mod 2^24)`, i.e. `w ≡ 1636010 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_157[1]`. -/
theorem class4_u24_r13088087 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1636010 + 2^21 * t)) :=
  atom_4 (m := 21) (r := 1636010) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8910167 (mod 2^24)`, i.e. `w ≡ 1113770 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_20[12]`. -/
theorem class4_u24_r8910167 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1113770 + 2^21 * t)) :=
  atom_4 (m := 21) (r := 1113770) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 14923095 (mod 2^24)`, i.e. `w ≡ 1865386 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_492[15]`. -/
theorem class4_u24_r14923095 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1865386 + 2^21 * t)) :=
  atom_4 (m := 21) (r := 1865386) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 550703 (mod 2^24)`, i.e. `w ≡ 68837 (mod 2^21)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_28[0]`. -/
theorem class4_u24_r550703 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (68837 + 2^21 * t)) :=
  atom_4 (m := 21) (r := 68837) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4163911 (mod 2^24)`, i.e. `w ≡ 520488 (mod 2^21)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u24_r4163911 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (520488 + 2^21 * t)) :=
  atom_4 (m := 21) (r := 520488) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 16542535 (mod 2^24)`, i.e. `w ≡ 2067816 (mod 2^21)`: `d` is Called via `of729_357` gate 0 and Foot gate `b81_73[0]`. -/
theorem class4_u24_r16542535 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (2067816 + 2^21 * t)) :=
  atom_4 (m := 21) (r := 2067816) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_73 (G := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 21263703 (mod 2^25)`, i.e. `w ≡ 2657962 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_22[0]`. -/
theorem class4_u25_r21263703 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (2657962 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 2657962) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 23606615 (mod 2^25)`, i.e. `w ≡ 2950826 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_212[29]`. -/
theorem class4_u25_r23606615 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (2950826 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 2950826) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 27161943 (mod 2^25)`, i.e. `w ≡ 3395242 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b6561_3663[12]`. -/
theorem class4_u25_r27161943 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3395242 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 3395242) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 11507767 (mod 2^25)`, i.e. `w ≡ 1438470 (mod 2^22)`: `d` is Called via `of729_90` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u25_r11507767 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1438470 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 1438470) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 932863 (mod 2^25)`, i.e. `w ≡ 116607 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_157[1]`. -/
theorem class4_u25_r932863 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (116607 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 116607) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 26131455 (mod 2^25)`, i.e. `w ≡ 3266431 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b2187_20[12]`. -/
theorem class4_u25_r26131455 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3266431 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 3266431) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4602879 (mod 2^25)`, i.e. `w ≡ 575359 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b2187_492[15]`. -/
theorem class4_u25_r4602879 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (575359 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 575359) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 17591111 (mod 2^25)`, i.e. `w ≡ 2198888 (mod 2^22)`: `d` is Called via `of729_357` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u25_r17591111 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (2198888 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 2198888) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 24591143 (mod 2^25)`, i.e. `w ≡ 3073892 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_22[0]`. -/
theorem class4_u25_r24591143 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3073892 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 3073892) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30948135 (mod 2^25)`, i.e. `w ≡ 3868516 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_14[17]`. -/
theorem class4_u25_r30948135 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3868516 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 3868516) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_14 (G := Row314FootRank.b729_14[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30489383 (mod 2^25)`, i.e. `w ≡ 3811172 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class4_u25_r30489383 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3811172 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 3811172) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8403751 (mod 2^25)`, i.e. `w ≡ 1050468 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b59049_34521[15]`. -/
theorem class4_u25_r8403751 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1050468 + 2^22 * t)) :=
  atom_4 (m := 22) (r := 1050468) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_34521 (G := Row314FootRank.b59049_34521[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 13041031 (mod 2^26)`, i.e. `w ≡ 1630128 (mod 2^23)`: `d` is Called via `of729_48` gate 0 and Foot gate `b81_19[0]`. -/
theorem class4_u26_r13041031 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1630128 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 1630128) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_19 (G := Row314FootRank.b81_19[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 45970775 (mod 2^26)`, i.e. `w ≡ 5746346 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_23[0]`. -/
theorem class4_u26_r45970775 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (5746346 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 5746346) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 65664343 (mod 2^26)`, i.e. `w ≡ 8208042 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_188[0]`. -/
theorem class4_u26_r65664343 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (8208042 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 8208042) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 17036631 (mod 2^26)`, i.e. `w ≡ 2129578 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_257[17]`. -/
theorem class4_u26_r17036631 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (2129578 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 2129578) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 47347031 (mod 2^26)`, i.e. `w ≡ 5918378 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b19683_7263[5]`. -/
theorem class4_u26_r47347031 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (5918378 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 5918378) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 39937839 (mod 2^26)`, i.e. `w ≡ 4992229 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_157[1]`. -/
theorem class4_u26_r39937839 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (4992229 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 4992229) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 56911663 (mod 2^26)`, i.e. `w ≡ 7113957 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b2187_20[12]`. -/
theorem class4_u26_r56911663 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7113957 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 7113957) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 61957935 (mod 2^26)`, i.e. `w ≡ 7744741 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b2187_492[15]`. -/
theorem class4_u26_r61957935 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7744741 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 7744741) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 50838527 (mod 2^26)`, i.e. `w ≡ 6354815 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_22[0]`. -/
theorem class4_u26_r50838527 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (6354815 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 6354815) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 55524351 (mod 2^26)`, i.e. `w ≡ 6940543 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_212[29]`. -/
theorem class4_u26_r55524351 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (6940543 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 6940543) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 26295295 (mod 2^26)`, i.e. `w ≡ 3286911 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_507[8]`. -/
theorem class4_u26_r26295295 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3286911 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 3286911) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_507 (G := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 62635007 (mod 2^26)`, i.e. `w ≡ 7829375 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b6561_3663[12]`. -/
theorem class4_u26_r62635007 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7829375 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 7829375) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4242431 (mod 2^26)`, i.e. `w ≡ 530303 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b59049_49106[1]`. -/
theorem class4_u26_r4242431 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (530303 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 530303) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_49106 (G := Row314FootRank.b59049_49106[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 15743783 (mod 2^26)`, i.e. `w ≡ 1967972 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_23[0]`. -/
theorem class4_u26_r15743783 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1967972 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 1967972) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 53918503 (mod 2^26)`, i.e. `w ≡ 6739812 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[17]`. -/
theorem class4_u26_r53918503 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (6739812 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 6739812) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 40270631 (mod 2^26)`, i.e. `w ≡ 5033828 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_116[6]`. -/
theorem class4_u26_r40270631 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (5033828 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 5033828) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_116 (G := Row314FootRank.b243_116[6]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 19526567 (mod 2^26)`, i.e. `w ≡ 2440820 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_22[0]`. -/
theorem class4_u26_r19526567 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (2440820 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 2440820) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 57668519 (mod 2^26)`, i.e. `w ≡ 7208564 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_14[17]`. -/
theorem class4_u26_r57668519 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7208564 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 7208564) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_14 (G := Row314FootRank.b729_14[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 54916007 (mod 2^26)`, i.e. `w ≡ 6864500 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class4_u26_r54916007 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (6864500 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 6864500) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 56619943 (mod 2^26)`, i.e. `w ≡ 7077492 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b59049_34521[15]`. -/
theorem class4_u26_r56619943 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7077492 + 2^23 * t)) :=
  atom_4 (m := 23) (r := 7077492) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_34521 (G := Row314FootRank.b59049_34521[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 10478679 (mod 2^27)`, i.e. `w ≡ 1309834 (mod 2^24)`: `d` is Called via `of729_13` gate 0 and Foot gate `b243_0[12]`. -/
theorem class4_u27_r10478679 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1309834 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 1309834) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_0 (G := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 59178375 (mod 2^27)`, i.e. `w ≡ 7397296 (mod 2^24)`: `d` is Called via `of729_48` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u27_r59178375 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7397296 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 7397296) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 110720343 (mod 2^27)`, i.e. `w ≡ 13840042 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_69[0]`. -/
theorem class4_u27_r110720343 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (13840042 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 13840042) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 83359063 (mod 2^27)`, i.e. `w ≡ 10419882 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_27[0]`. -/
theorem class4_u27_r83359063 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (10419882 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 10419882) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 6616407 (mod 2^27)`, i.e. `w ≡ 827050 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_130[8]`. -/
theorem class4_u27_r6616407 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (827050 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 827050) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 5125463 (mod 2^27)`, i.e. `w ≡ 640682 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_328[0]`. -/
theorem class4_u27_r5125463 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (640682 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 640682) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 61650263 (mod 2^27)`, i.e. `w ≡ 7706282 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_47[14]`. -/
theorem class4_u27_r61650263 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7706282 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 7706282) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 25490775 (mod 2^27)`, i.e. `w ≡ 3186346 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_269[0]`. -/
theorem class4_u27_r25490775 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3186346 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 3186346) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 12580183 (mod 2^27)`, i.e. `w ≡ 1572522 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_25[0]`. -/
theorem class4_u27_r12580183 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1572522 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 1572522) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 3827503 (mod 2^27)`, i.e. `w ≡ 478437 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_22[0]`. -/
theorem class4_u27_r3827503 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (478437 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 478437) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 31942447 (mod 2^27)`, i.e. `w ≡ 3992805 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_212[29]`. -/
theorem class4_u27_r31942447 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3992805 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 3992805) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 74606383 (mod 2^27)`, i.e. `w ≡ 9325797 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b6561_3663[12]`. -/
theorem class4_u27_r74606383 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (9325797 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 9325797) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 46179239 (mod 2^27)`, i.e. `w ≡ 5772404 (mod 2^24)`: `d` is Called via `of729_87` gate 0 and Foot gate `b81_73[0]`. -/
theorem class4_u27_r46179239 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (5772404 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 5772404) Row314FootCallerCheap.Paired.of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_73 (G := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 109861831 (mod 2^27)`, i.e. `w ≡ 13732728 (mod 2^24)`: `d` is Called via `of729_185` gate 0 and Foot gate `b81_28[1]`. -/
theorem class4_u27_r109861831 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (13732728 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 13732728) Row314FootCallerCheap.Paired.of729_185
    (g := Row314JointCheap.book729_185[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 62425415 (mod 2^27)`, i.e. `w ≡ 7803176 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_189[24]`. -/
theorem class4_u27_r62425415 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7803176 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 7803176) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_189 (G := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 111511879 (mod 2^27)`, i.e. `w ≡ 13938984 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_22[0]`. -/
theorem class4_u27_r111511879 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (13938984 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 13938984) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 887111 (mod 2^27)`, i.e. `w ≡ 110888 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class4_u27_r887111 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (110888 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 110888) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 33143807 (mod 2^27)`, i.e. `w ≡ 4142975 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_23[0]`. -/
theorem class4_u27_r33143807 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (4142975 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 4142975) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 72530943 (mod 2^27)`, i.e. `w ≡ 9066367 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_188[0]`. -/
theorem class4_u27_r72530943 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (9066367 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 9066367) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 109493247 (mod 2^27)`, i.e. `w ≡ 13686655 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_257[17]`. -/
theorem class4_u27_r109493247 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (13686655 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 13686655) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 35896319 (mod 2^27)`, i.e. `w ≡ 4487039 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b19683_7263[5]`. -/
theorem class4_u27_r35896319 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (4487039 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 4487039) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 29256519 (mod 2^27)`, i.e. `w ≡ 3657064 (mod 2^24)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_130[7]`. -/
theorem class4_u27_r29256519 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3657064 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 3657064) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 129395527 (mod 2^27)`, i.e. `w ≡ 16174440 (mod 2^24)`: `d` is Called via `of729_357` gate 0 and Foot gate `b6561_342[2]`. -/
theorem class4_u27_r129395527 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (16174440 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 16174440) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_342 (G := Row314FootRank.b6561_342[2]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 13384487 (mod 2^27)`, i.e. `w ≡ 1673060 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_69[0]`. -/
theorem class4_u27_r13384487 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (1673060 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 1673060) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 120240935 (mod 2^27)`, i.e. `w ≡ 15030116 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_27[0]`. -/
theorem class4_u27_r120240935 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (15030116 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 15030116) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 43498279 (mod 2^27)`, i.e. `w ≡ 5437284 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_184[13]`. -/
theorem class4_u27_r43498279 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (5437284 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 5437284) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_184 (G := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 42007335 (mod 2^27)`, i.e. `w ≡ 5250916 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_328[0]`. -/
theorem class4_u27_r42007335 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (5250916 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 5250916) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 98532135 (mod 2^27)`, i.e. `w ≡ 12316516 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_209[1]`. -/
theorem class4_u27_r98532135 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (12316516 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 12316516) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_209 (G := Row314FootRank.b729_209[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 62372647 (mod 2^27)`, i.e. `w ≡ 7796580 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_269[0]`. -/
theorem class4_u27_r62372647 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7796580 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 7796580) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 49462055 (mod 2^27)`, i.e. `w ≡ 6182756 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_25[0]`. -/
theorem class4_u27_r49462055 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (6182756 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 6182756) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 82475815 (mod 2^27)`, i.e. `w ≡ 10309476 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_7[18]`. -/
theorem class4_u27_r82475815 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (10309476 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 10309476) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_7 (G := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 228135 (mod 2^27)`, i.e. `w ≡ 28516 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[7]`. -/
theorem class4_u27_r228135 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (28516 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 28516) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 85539623 (mod 2^27)`, i.e. `w ≡ 10692452 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_386[9]`. -/
theorem class4_u27_r85539623 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (10692452 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 10692452) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_386 (G := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 108215079 (mod 2^27)`, i.e. `w ≡ 13526884 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_638[8]`. -/
theorem class4_u27_r108215079 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (13526884 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 13526884) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_638 (G := Row314FootRank.b729_638[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 59144999 (mod 2^27)`, i.e. `w ≡ 7393124 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_86[0]`. -/
theorem class4_u27_r59144999 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7393124 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 7393124) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_86 (G := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 100660135 (mod 2^27)`, i.e. `w ≡ 12582516 (mod 2^24)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_23[0]`. -/
theorem class4_u27_r100660135 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (12582516 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 12582516) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 61272999 (mod 2^27)`, i.e. `w ≡ 7659124 (mod 2^24)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_257[17]`. -/
theorem class4_u27_r61272999 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (7659124 + 2^24 * t)) :=
  atom_4 (m := 24) (r := 7659124) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 35644503 (mod 2^28)`, i.e. `w ≡ 4455562 (mod 2^25)`: `d` is Called via `of729_13` gate 0 and Foot gate `b81_64[0]`. -/
theorem class4_u28_r35644503 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (4455562 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 4455562) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 255309143 (mod 2^28)`, i.e. `w ≡ 31913642 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_55[0]`. -/
theorem class4_u28_r255309143 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (31913642 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 31913642) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_55 (G := Row314FootRank.b243_55[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 194213207 (mod 2^28)`, i.e. `w ≡ 24276650 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_206[0]`. -/
theorem class4_u28_r194213207 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (24276650 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 24276650) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_206 (G := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 54424919 (mod 2^28)`, i.e. `w ≡ 6803114 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_452[0]`. -/
theorem class4_u28_r54424919 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (6803114 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 6803114) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_452 (G := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 142734679 (mod 2^28)`, i.e. `w ≡ 17841834 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b27_13[23]`. -/
theorem class4_u28_r142734679 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (17841834 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 17841834) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of27_13 (G := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 170161495 (mod 2^28)`, i.e. `w ≡ 21270186 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_88[17]`. -/
theorem class4_u28_r170161495 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (21270186 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 21270186) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_88 (G := Row314FootRank.b243_88[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 47969623 (mod 2^28)`, i.e. `w ≡ 5996202 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_147[0]`. -/
theorem class4_u28_r47969623 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (5996202 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 5996202) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_147 (G := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 174847319 (mod 2^28)`, i.e. `w ≡ 21855914 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_65[0]`. -/
theorem class4_u28_r174847319 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (21855914 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 21855914) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_65 (G := Row314FootRank.b243_65[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 76707159 (mod 2^28)`, i.e. `w ≡ 9588394 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_124[19]`. -/
theorem class4_u28_r76707159 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (9588394 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 9588394) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_124 (G := Row314FootRank.b729_124[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 166094639 (mod 2^28)`, i.e. `w ≡ 20761829 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_23[0]`. -/
theorem class4_u28_r166094639 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (20761829 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 20761829) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 133981999 (mod 2^28)`, i.e. `w ≡ 16747749 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_188[0]`. -/
theorem class4_u28_r133981999 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (16747749 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 16747749) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 87320367 (mod 2^28)`, i.e. `w ≡ 10915045 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_257[17]`. -/
theorem class4_u28_r87320367 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (10915045 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 10915045) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 182609711 (mod 2^28)`, i.e. `w ≡ 22826213 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b19683_7263[5]`. -/
theorem class4_u28_r182609711 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (22826213 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 22826213) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4236199 (mod 2^28)`, i.e. `w ≡ 529524 (mod 2^25)`: `d` is Called via `of729_87` gate 0 and Foot gate `b81_28[0]`. -/
theorem class4_u28_r4236199 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (529524 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 529524) Row314FootCallerCheap.Paired.of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 24877111 (mod 2^28)`, i.e. `w ≡ 3109638 (mod 2^25)`: `d` is Called via `of729_90` gate 0 and Foot gate `b243_22[0]`. -/
theorem class4_u28_r24877111 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3109638 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 3109638) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 72063031 (mod 2^28)`, i.e. `w ≡ 9007878 (mod 2^25)`: `d` is Called via `of729_90` gate 0 and Foot gate `b2187_18[22]`. -/
theorem class4_u28_r72063031 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (9007878 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 9007878) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_18 (G := Row314FootRank.b2187_18[22]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 159468103 (mod 2^28)`, i.e. `w ≡ 19933512 (mod 2^25)`: `d` is Called via `of729_131` gate 5 and Foot gate `b81_28[1]`. -/
theorem class4_u28_r159468103 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (19933512 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 19933512) Row314FootCallerCheap.Paired.of729_131
    (g := Row314JointCheap.book729_131[5]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 210340167 (mod 2^28)`, i.e. `w ≡ 26292520 (mod 2^25)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_23[0]`. -/
theorem class4_u28_r210340167 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (26292520 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 26292520) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 94603591 (mod 2^28)`, i.e. `w ≡ 11825448 (mod 2^25)`: `d` is Called via `of729_212` gate 0 and Foot gate `b729_257[17]`. -/
theorem class4_u28_r94603591 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (11825448 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 11825448) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 28425215 (mod 2^28)`, i.e. `w ≡ 3553151 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_69[0]`. -/
theorem class4_u28_r28425215 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (3553151 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 3553151) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 242138111 (mod 2^28)`, i.e. `w ≡ 30267263 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_27[0]`. -/
theorem class4_u28_r242138111 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (30267263 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 30267263) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 88652799 (mod 2^28)`, i.e. `w ≡ 11081599 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_130[8]`. -/
theorem class4_u28_r88652799 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (11081599 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 11081599) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 85670911 (mod 2^28)`, i.e. `w ≡ 10708863 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_328[0]`. -/
theorem class4_u28_r85670911 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (10708863 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 10708863) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 198720511 (mod 2^28)`, i.e. `w ≡ 24840063 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_47[14]`. -/
theorem class4_u28_r198720511 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (24840063 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 24840063) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 126401535 (mod 2^28)`, i.e. `w ≡ 15800191 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_269[0]`. -/
theorem class4_u28_r126401535 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (15800191 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 15800191) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 100580351 (mod 2^28)`, i.e. `w ≡ 12572543 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_25[0]`. -/
theorem class4_u28_r100580351 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (12572543 + 2^25 * t)) :=
  atom_4 (m := 25) (r := 12572543) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

end CollatzConjecture.Row314FloorAtomsCalled
