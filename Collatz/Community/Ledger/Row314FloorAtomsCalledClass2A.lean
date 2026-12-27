import Collatz.Community.Ledger.Row314FloorAtomsCalledCore

/-! Called Floor atoms for cell-18 class2 (part lean-403cee9b5f1d), first half: 110 atoms.
Each is an unconditional `Swapped` at the Middle rank, via `Row314FloorAtomsCalled.atom_*`. -/

namespace CollatzConjecture.Row314FloorAtomsCalled
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

/-- `z ≡ 1009969 (mod 2^20)`, i.e. `w ≡ 126246 (mod 2^17)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_28[1]`. -/
theorem class2_u20_r1009969 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (126246 + 2^17 * t)) :=
  atom_2 (m := 17) (r := 126246) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1914305 (mod 2^21)`, i.e. `w ≡ 239288 (mod 2^18)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_64[0]`. -/
theorem class2_u21_r1914305 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (239288 + 2^18 * t)) :=
  atom_2 (m := 18) (r := 239288) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 210369 (mod 2^22)`, i.e. `w ≡ 26296 (mod 2^19)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u22_r210369 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (26296 + 2^19 * t)) :=
  atom_2 (m := 19) (r := 26296) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 3092905 (mod 2^22)`, i.e. `w ≡ 386613 (mod 2^19)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_64[0]`. -/
theorem class2_u22_r3092905 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (386613 + 2^19 * t)) :=
  atom_2 (m := 19) (r := 386613) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 797201 (mod 2^22)`, i.e. `w ≡ 99650 (mod 2^19)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u22_r797201 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (99650 + 2^19 * t)) :=
  atom_2 (m := 19) (r := 99650) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 276057 (mod 2^23)`, i.e. `w ≡ 34507 (mod 2^20)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_64[0]`. -/
theorem class2_u23_r276057 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (34507 + 2^20 * t)) :=
  atom_2 (m := 20) (r := 34507) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2420641 (mod 2^23)`, i.e. `w ≡ 302580 (mod 2^20)`: `d` is Called via `of729_90` gate 0 and Foot gate `b729_491[12]`. -/
theorem class2_u23_r2420641 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (302580 + 2^20 * t)) :=
  atom_2 (m := 20) (r := 302580) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_491 (G := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8073641 (mod 2^23)`, i.e. `w ≡ 1009205 (mod 2^20)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u23_r8073641 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1009205 + 2^20 * t)) :=
  atom_2 (m := 20) (r := 1009205) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1648273 (mod 2^23)`, i.e. `w ≡ 206034 (mod 2^20)`: `d` is Called via `of729_656` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u23_r1648273 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (206034 + 2^20 * t)) :=
  atom_2 (m := 20) (r := 206034) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 390593 (mod 2^24)`, i.e. `w ≡ 48824 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_157[1]`. -/
theorem class2_u24_r390593 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (48824 + 2^21 * t)) :=
  atom_2 (m := 21) (r := 48824) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 13120961 (mod 2^24)`, i.e. `w ≡ 1640120 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_20[12]`. -/
theorem class2_u24_r13120961 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1640120 + 2^21 * t)) :=
  atom_2 (m := 21) (r := 1640120) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 128449 (mod 2^24)`, i.e. `w ≡ 16056 (mod 2^21)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_492[15]`. -/
theorem class2_u24_r128449 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (16056 + 2^21 * t)) :=
  atom_2 (m := 21) (r := 16056) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4994649 (mod 2^24)`, i.e. `w ≡ 624331 (mod 2^21)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_28[0]`. -/
theorem class2_u24_r4994649 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (624331 + 2^21 * t)) :=
  atom_2 (m := 21) (r := 624331) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 3959089 (mod 2^24)`, i.e. `w ≡ 494886 (mod 2^21)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u24_r3959089 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (494886 + 2^21 * t)) :=
  atom_2 (m := 21) (r := 494886) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 14703409 (mod 2^24)`, i.e. `w ≡ 1837926 (mod 2^21)`: `d` is Called via `of729_357` gate 0 and Foot gate `b81_73[0]`. -/
theorem class2_u24_r14703409 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1837926 + 2^21 * t)) :=
  atom_2 (m := 21) (r := 1837926) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_73 (G := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 23639489 (mod 2^25)`, i.e. `w ≡ 2954936 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_22[0]`. -/
theorem class2_u25_r23639489 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (2954936 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 2954936) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 11171265 (mod 2^25)`, i.e. `w ≡ 1396408 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_212[29]`. -/
theorem class2_u25_r11171265 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1396408 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 1396408) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 9614785 (mod 2^25)`, i.e. `w ≡ 1201848 (mod 2^22)`: `d` is Called via `of729_76` gate 0 and Foot gate `b6561_3663[12]`. -/
theorem class2_u25_r9614785 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1201848 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 1201848) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 2944929 (mod 2^25)`, i.e. `w ≡ 368116 (mod 2^22)`: `d` is Called via `of729_90` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u25_r2944929 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (368116 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 368116) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8434089 (mod 2^25)`, i.e. `w ≡ 1054261 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_157[1]`. -/
theorem class2_u25_r8434089 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1054261 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 1054261) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 340393 (mod 2^25)`, i.e. `w ≡ 42549 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b2187_20[12]`. -/
theorem class2_u25_r340393 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (42549 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 42549) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 7909801 (mod 2^25)`, i.e. `w ≡ 988725 (mod 2^22)`: `d` is Called via `of729_220` gate 0 and Foot gate `b2187_492[15]`. -/
theorem class2_u25_r7909801 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (988725 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 988725) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 24140593 (mod 2^25)`, i.e. `w ≡ 3017574 (mod 2^22)`: `d` is Called via `of729_357` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u25_r24140593 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (3017574 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 3017574) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 20032017 (mod 2^25)`, i.e. `w ≡ 2504002 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_22[0]`. -/
theorem class2_u25_r20032017 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (2504002 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 2504002) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 10136081 (mod 2^25)`, i.e. `w ≡ 1267010 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_14[17]`. -/
theorem class2_u25_r10136081 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1267010 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 1267010) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_14 (G := Row314FootRank.b729_14[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 6007313 (mod 2^25)`, i.e. `w ≡ 750914 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class2_u25_r6007313 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (750914 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 750914) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8563217 (mod 2^25)`, i.e. `w ≡ 1070402 (mod 2^22)`: `d` is Called via `of729_548` gate 0 and Foot gate `b59049_34521[15]`. -/
theorem class2_u25_r8563217 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1070402 + 2^22 * t)) :=
  atom_2 (m := 22) (r := 1070402) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_34521 (G := Row314FootRank.b59049_34521[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 16744305 (mod 2^26)`, i.e. `w ≡ 2093038 (mod 2^23)`: `d` is Called via `of729_48` gate 0 and Foot gate `b81_19[0]`. -/
theorem class2_u26_r16744305 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (2093038 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 2093038) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_19 (G := Row314FootRank.b81_19[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 44676545 (mod 2^26)`, i.e. `w ≡ 5584568 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_23[0]`. -/
theorem class2_u26_r44676545 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (5584568 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 5584568) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 20592065 (mod 2^26)`, i.e. `w ≡ 2574008 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_188[0]`. -/
theorem class2_u26_r20592065 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (2574008 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 2574008) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 52704705 (mod 2^26)`, i.e. `w ≡ 6588088 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_257[17]`. -/
theorem class2_u26_r52704705 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (6588088 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 6588088) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 57062849 (mod 2^26)`, i.e. `w ≡ 7132856 (mod 2^23)`: `d` is Called via `of729_76` gate 0 and Foot gate `b19683_7263[5]`. -/
theorem class2_u26_r57062849 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7132856 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 7132856) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 57488985 (mod 2^26)`, i.e. `w ≡ 7186123 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_157[1]`. -/
theorem class2_u26_r57488985 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7186123 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 7186123) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_157 (G := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8926809 (mod 2^26)`, i.e. `w ≡ 1115851 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b2187_20[12]`. -/
theorem class2_u26_r8926809 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1115851 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 1115851) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_20 (G := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 54343257 (mod 2^26)`, i.e. `w ≡ 6792907 (mod 2^23)`: `d` is Called via `of729_76` gate 15 and Foot gate `b2187_492[15]`. -/
theorem class2_u26_r54343257 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (6792907 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 6792907) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_492 (G := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 21377449 (mod 2^26)`, i.e. `w ≡ 2672181 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_22[0]`. -/
theorem class2_u26_r21377449 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (2672181 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 2672181) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 63549865 (mod 2^26)`, i.e. `w ≡ 7943733 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_212[29]`. -/
theorem class2_u26_r63549865 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7943733 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 7943733) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 1814953 (mod 2^26)`, i.e. `w ≡ 226869 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_507[8]`. -/
theorem class2_u26_r1814953 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (226869 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 226869) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_507 (G := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 60436905 (mod 2^26)`, i.e. `w ≡ 7554613 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b6561_3663[12]`. -/
theorem class2_u26_r60436905 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7554613 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 7554613) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4665769 (mod 2^26)`, i.e. `w ≡ 583221 (mod 2^23)`: `d` is Called via `of729_220` gate 0 and Foot gate `b59049_49106[1]`. -/
theorem class2_u26_r4665769 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (583221 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 583221) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_49106 (G := Row314FootRank.b59049_49106[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 41069073 (mod 2^26)`, i.e. `w ≡ 5133634 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_23[0]`. -/
theorem class2_u26_r41069073 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (5133634 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 5133634) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 49097233 (mod 2^26)`, i.e. `w ≡ 6137154 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[17]`. -/
theorem class2_u26_r49097233 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (6137154 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 6137154) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 60484113 (mod 2^26)`, i.e. `w ≡ 7560514 (mod 2^23)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_116[6]`. -/
theorem class2_u26_r60484113 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7560514 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 7560514) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_116 (G := Row314FootRank.b243_116[6]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8005265 (mod 2^26)`, i.e. `w ≡ 1000658 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_22[0]`. -/
theorem class2_u26_r8005265 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1000658 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 1000658) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 15738513 (mod 2^26)`, i.e. `w ≡ 1967314 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_14[17]`. -/
theorem class2_u26_r15738513 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1967314 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 1967314) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_14 (G := Row314FootRank.b729_14[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 58074769 (mod 2^26)`, i.e. `w ≡ 7259346 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class2_u26_r58074769 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7259346 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 7259346) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 6301329 (mod 2^26)`, i.e. `w ≡ 787666 (mod 2^23)`: `d` is Called via `of729_656` gate 0 and Foot gate `b59049_34521[15]`. -/
theorem class2_u26_r6301329 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (787666 + 2^23 * t)) :=
  atom_2 (m := 23) (r := 787666) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_34521 (G := Row314FootRank.b59049_34521[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 60792001 (mod 2^27)`, i.e. `w ≡ 7599000 (mod 2^24)`: `d` is Called via `of729_13` gate 0 and Foot gate `b243_0[12]`. -/
theorem class2_u27_r60792001 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7599000 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 7599000) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_0 (G := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 96436081 (mod 2^27)`, i.e. `w ≡ 12054510 (mod 2^24)`: `d` is Called via `of729_48` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u27_r96436081 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (12054510 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 12054510) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 23442881 (mod 2^27)`, i.e. `w ≡ 2930360 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_69[0]`. -/
theorem class2_u27_r23442881 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (2930360 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 2930360) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 45626817 (mod 2^27)`, i.e. `w ≡ 5703352 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_27[0]`. -/
theorem class2_u27_r45626817 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (5703352 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 5703352) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 26031553 (mod 2^27)`, i.e. `w ≡ 3253944 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_130[8]`. -/
theorem class2_u27_r26031553 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (3253944 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 3253944) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 12613057 (mod 2^27)`, i.e. `w ≡ 1576632 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_328[0]`. -/
theorem class2_u27_r12613057 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1576632 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 1576632) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 118683073 (mod 2^27)`, i.e. `w ≡ 14835384 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_47[14]`. -/
theorem class2_u27_r118683073 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (14835384 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 14835384) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 61683137 (mod 2^27)`, i.e. `w ≡ 7710392 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_269[0]`. -/
theorem class2_u27_r61683137 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7710392 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 7710392) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 79705537 (mod 2^27)`, i.e. `w ≡ 9963192 (mod 2^24)`: `d` is Called via `of729_76` gate 0 and Foot gate `b81_25[0]`. -/
theorem class2_u27_r79705537 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (9963192 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 9963192) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 931417 (mod 2^27)`, i.e. `w ≡ 116427 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_22[0]`. -/
theorem class2_u27_r931417 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (116427 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 116427) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 119748185 (mod 2^27)`, i.e. `w ≡ 14968523 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_212[29]`. -/
theorem class2_u27_r119748185 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (14968523 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 14968523) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_212 (G := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 101070425 (mod 2^27)`, i.e. `w ≡ 12633803 (mod 2^24)`: `d` is Called via `of729_76` gate 15 and Foot gate `b6561_3663[12]`. -/
theorem class2_u27_r101070425 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (12633803 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 12633803) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_3663 (G := Row314FootRank.b6561_3663[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 113661585 (mod 2^27)`, i.e. `w ≡ 14207698 (mod 2^24)`: `d` is Called via `of729_87` gate 0 and Foot gate `b81_73[0]`. -/
theorem class2_u27_r113661585 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (14207698 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 14207698) Row314FootCallerCheap.Paired.of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_73 (G := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 15716273 (mod 2^27)`, i.e. `w ≡ 1964534 (mod 2^24)`: `d` is Called via `of729_185` gate 0 and Foot gate `b81_28[1]`. -/
theorem class2_u27_r15716273 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1964534 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 1964534) Row314FootCallerCheap.Paired.of729_185
    (g := Row314JointCheap.book729_185[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 125659441 (mod 2^27)`, i.e. `w ≡ 15707430 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_189[24]`. -/
theorem class2_u27_r125659441 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (15707430 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 15707430) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_189 (G := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30566705 (mod 2^27)`, i.e. `w ≡ 3820838 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_22[0]`. -/
theorem class2_u27_r30566705 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (3820838 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 3820838) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 108685617 (mod 2^27)`, i.e. `w ≡ 13585702 (mod 2^24)`: `d` is Called via `of729_212` gate 0 and Foot gate `b2187_747[19]`. -/
theorem class2_u27_r108685617 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (13585702 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 13585702) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_747 (G := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 130560425 (mod 2^27)`, i.e. `w ≡ 16320053 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_23[0]`. -/
theorem class2_u27_r130560425 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (16320053 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 16320053) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 82391465 (mod 2^27)`, i.e. `w ≡ 10298933 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_188[0]`. -/
theorem class2_u27_r82391465 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (10298933 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 10298933) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 12399017 (mod 2^27)`, i.e. `w ≡ 1549877 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_257[17]`. -/
theorem class2_u27_r12399017 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1549877 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 1549877) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 21115305 (mod 2^27)`, i.e. `w ≡ 2639413 (mod 2^24)`: `d` is Called via `of729_220` gate 0 and Foot gate `b19683_7263[5]`. -/
theorem class2_u27_r21115305 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (2639413 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 2639413) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 95574833 (mod 2^27)`, i.e. `w ≡ 11946854 (mod 2^24)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_130[7]`. -/
theorem class2_u27_r95574833 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (11946854 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 11946854) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 57301809 (mod 2^27)`, i.e. `w ≡ 7162726 (mod 2^24)`: `d` is Called via `of729_357` gate 0 and Foot gate `b6561_342[2]`. -/
theorem class2_u27_r57301809 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7162726 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 7162726) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of6561_342 (G := Row314FootRank.b6561_342[2]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 86944273 (mod 2^27)`, i.e. `w ≡ 10868034 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_69[0]`. -/
theorem class2_u27_r86944273 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (10868034 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 10868034) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 109128209 (mod 2^27)`, i.e. `w ≡ 13641026 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_27[0]`. -/
theorem class2_u27_r109128209 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (13641026 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 13641026) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 89532945 (mod 2^27)`, i.e. `w ≡ 11191618 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_184[13]`. -/
theorem class2_u27_r89532945 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (11191618 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 11191618) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_184 (G := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 76114449 (mod 2^27)`, i.e. `w ≡ 9514306 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_328[0]`. -/
theorem class2_u27_r76114449 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (9514306 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 9514306) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 47966737 (mod 2^27)`, i.e. `w ≡ 5995842 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_209[1]`. -/
theorem class2_u27_r47966737 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (5995842 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 5995842) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_209 (G := Row314FootRank.b729_209[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 125184529 (mod 2^27)`, i.e. `w ≡ 15648066 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_269[0]`. -/
theorem class2_u27_r125184529 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (15648066 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 15648066) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 8989201 (mod 2^27)`, i.e. `w ≡ 1123650 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b81_25[0]`. -/
theorem class2_u27_r8989201 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1123650 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 1123650) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 37677585 (mod 2^27)`, i.e. `w ≡ 4709698 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_7[18]`. -/
theorem class2_u27_r37677585 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (4709698 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 4709698) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_7 (G := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 102754833 (mod 2^27)`, i.e. `w ≡ 12844354 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[7]`. -/
theorem class2_u27_r102754833 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (12844354 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 12844354) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 65251857 (mod 2^27)`, i.e. `w ≡ 8156482 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_386[9]`. -/
theorem class2_u27_r65251857 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (8156482 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 8156482) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_386 (G := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 895505 (mod 2^27)`, i.e. `w ≡ 111938 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_638[8]`. -/
theorem class2_u27_r895505 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (111938 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 111938) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_638 (G := Row314FootRank.b729_638[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 96135697 (mod 2^27)`, i.e. `w ≡ 12016962 (mod 2^24)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_86[0]`. -/
theorem class2_u27_r96135697 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (12016962 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 12016962) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_86 (G := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 67118737 (mod 2^27)`, i.e. `w ≡ 8389842 (mod 2^24)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_23[0]`. -/
theorem class2_u27_r67118737 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (8389842 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 8389842) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 115287697 (mod 2^27)`, i.e. `w ≡ 14410962 (mod 2^24)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_257[17]`. -/
theorem class2_u27_r115287697 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (14410962 + 2^24 * t)) :=
  atom_2 (m := 24) (r := 14410962) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 18848961 (mod 2^28)`, i.e. `w ≡ 2356120 (mod 2^25)`: `d` is Called via `of729_13` gate 0 and Foot gate `b81_64[0]`. -/
theorem class2_u28_r18848961 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (2356120 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 2356120) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 116782529 (mod 2^28)`, i.e. `w ≡ 14597816 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_55[0]`. -/
theorem class2_u28_r116782529 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (14597816 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 14597816) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_55 (G := Row314FootRank.b243_55[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 103790017 (mod 2^28)`, i.e. `w ≡ 12973752 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_206[0]`. -/
theorem class2_u28_r103790017 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (12973752 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 12973752) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_206 (G := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 187872705 (mod 2^28)`, i.e. `w ≡ 23484088 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_452[0]`. -/
theorem class2_u28_r187872705 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (23484088 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 23484088) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_452 (G := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 177354177 (mod 2^28)`, i.e. `w ≡ 22169272 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b27_13[23]`. -/
theorem class2_u28_r177354177 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (22169272 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 22169272) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of27_13 (G := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 155760065 (mod 2^28)`, i.e. `w ≡ 19470008 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_88[17]`. -/
theorem class2_u28_r155760065 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (19470008 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 19470008) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_88 (G := Row314FootRank.b243_88[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 129775041 (mod 2^28)`, i.e. `w ≡ 16221880 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_147[0]`. -/
theorem class2_u28_r129775041 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (16221880 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 16221880) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_147 (G := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 197932481 (mod 2^28)`, i.e. `w ≡ 24741560 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_65[0]`. -/
theorem class2_u28_r197932481 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (24741560 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 24741560) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_65 (G := Row314FootRank.b243_65[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 119977409 (mod 2^28)`, i.e. `w ≡ 14997176 (mod 2^25)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_124[19]`. -/
theorem class2_u28_r119977409 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (14997176 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 14997176) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_124 (G := Row314FootRank.b729_124[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 119158361 (mod 2^28)`, i.e. `w ≡ 14894795 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_23[0]`. -/
theorem class2_u28_r119158361 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (14894795 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 14894795) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 98580057 (mod 2^28)`, i.e. `w ≡ 12322507 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_188[0]`. -/
theorem class2_u28_r98580057 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (12322507 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 12322507) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_188 (G := Row314FootRank.b729_188[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 215496281 (mod 2^28)`, i.e. `w ≡ 26937035 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_257[17]`. -/
theorem class2_u28_r215496281 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (26937035 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 26937035) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 267794009 (mod 2^28)`, i.e. `w ≡ 33474251 (mod 2^25)`: `d` is Called via `of729_76` gate 15 and Foot gate `b19683_7263[5]`. -/
theorem class2_u28_r267794009 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (33474251 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 33474251) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of19683_7263 (G := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 4609681 (mod 2^28)`, i.e. `w ≡ 576210 (mod 2^25)`: `d` is Called via `of729_87` gate 0 and Foot gate `b81_28[0]`. -/
theorem class2_u28_r4609681 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (576210 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 576210) Row314FootCallerCheap.Paired.of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 190377889 (mod 2^28)`, i.e. `w ≡ 23797236 (mod 2^25)`: `d` is Called via `of729_90` gate 0 and Foot gate `b243_22[0]`. -/
theorem class2_u28_r190377889 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (23797236 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 23797236) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 78180257 (mod 2^28)`, i.e. `w ≡ 9772532 (mod 2^25)`: `d` is Called via `of729_90` gate 0 and Foot gate `b2187_18[22]`. -/
theorem class2_u28_r78180257 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (9772532 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 9772532) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_18 (G := Row314FootRank.b2187_18[22]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 59519537 (mod 2^28)`, i.e. `w ≡ 7439942 (mod 2^25)`: `d` is Called via `of729_131` gate 5 and Foot gate `b81_28[1]`. -/
theorem class2_u28_r59519537 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (7439942 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 7439942) Row314FootCallerCheap.Paired.of729_131
    (g := Row314JointCheap.book729_131[5]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 248932657 (mod 2^28)`, i.e. `w ≡ 31116582 (mod 2^25)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_23[0]`. -/
theorem class2_u28_r248932657 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (31116582 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 31116582) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 12609841 (mod 2^28)`, i.e. `w ≡ 1576230 (mod 2^25)`: `d` is Called via `of729_212` gate 0 and Foot gate `b729_257[17]`. -/
theorem class2_u28_r12609841 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (1576230 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 1576230) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 222310825 (mod 2^28)`, i.e. `w ≡ 27788853 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_69[0]`. -/
theorem class2_u28_r222310825 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (27788853 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 27788853) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 266678697 (mod 2^28)`, i.e. `w ≡ 33334837 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_27[0]`. -/
theorem class2_u28_r266678697 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (33334837 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 33334837) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 227488169 (mod 2^28)`, i.e. `w ≡ 28436021 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_130[8]`. -/
theorem class2_u28_r227488169 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (28436021 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 28436021) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 200651177 (mod 2^28)`, i.e. `w ≡ 25081397 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_328[0]`. -/
theorem class2_u28_r200651177 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (25081397 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 25081397) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 144355753 (mod 2^28)`, i.e. `w ≡ 18044469 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_47[14]`. -/
theorem class2_u28_r144355753 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (18044469 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 18044469) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 30355881 (mod 2^28)`, i.e. `w ≡ 3794485 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_269[0]`. -/
theorem class2_u28_r30355881 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (3794485 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 3794485) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 66400681 (mod 2^28)`, i.e. `w ≡ 8300085 (mod 2^25)`: `d` is Called via `of729_220` gate 0 and Foot gate `b81_25[0]`. -/
theorem class2_u28_r66400681 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (8300085 + 2^25 * t)) :=
  atom_2 (m := 25) (r := 8300085) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

end CollatzConjecture.Row314FloorAtomsCalled
