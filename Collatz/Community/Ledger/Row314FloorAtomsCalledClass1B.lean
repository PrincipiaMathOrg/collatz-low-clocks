import Collatz.Community.Ledger.Row314FloorAtomsCalledCore

/-! Called Floor atoms for cell-18 class1 (part lean-403cee9b5f1d), second half: 109 atoms.
Each is an unconditional `Swapped` at the Middle rank, via `Row314FloorAtomsCalled.atom_*`. -/

namespace CollatzConjecture.Row314FloorAtomsCalled
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

/-- `z ≡ 214711556 (mod 2^28)`, i.e. `w ≡ 26838944 (mod 2^25)`: `d` is Called via `of729_220` gate 3 and Foot gate `b81_64[0]`. -/
theorem class1_u28_r214711556 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (26838944 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 26838944) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_64 (G := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 179175732 (mod 2^28)`, i.e. `w ≡ 22396966 (mod 2^25)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_22[0]`. -/
theorem class1_u28_r179175732 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (22396966 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 22396966) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_22 (G := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 86769972 (mod 2^28)`, i.e. `w ≡ 10846246 (mod 2^25)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_77[14]`. -/
theorem class1_u28_r86769972 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (10846246 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 10846246) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_77 (G := Row314FootRank.b243_77[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 68026676 (mod 2^28)`, i.e. `w ≡ 8503334 (mod 2^25)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_125[1]`. -/
theorem class1_u28_r68026676 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (8503334 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 8503334) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_125 (G := Row314FootRank.b243_125[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 243138868 (mod 2^28)`, i.e. `w ≡ 30392358 (mod 2^25)`: `d` is Called via `of729_357` gate 0 and Foot gate `b2187_18[22]`. -/
theorem class1_u28_r243138868 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (30392358 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 30392358) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_18 (G := Row314FootRank.b2187_18[22]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 101559764 (mod 2^28)`, i.e. `w ≡ 12694970 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_55[0]`. -/
theorem class1_u28_r101559764 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (12694970 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 12694970) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_55 (G := Row314FootRank.b243_55[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 62582228 (mod 2^28)`, i.e. `w ≡ 7822778 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_206[0]`. -/
theorem class1_u28_r62582228 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (7822778 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 7822778) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_206 (G := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 193506772 (mod 2^28)`, i.e. `w ≡ 24188346 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_481[1]`. -/
theorem class1_u28_r193506772 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (24188346 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 24188346) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_481 (G := Row314FootRank.b729_481[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 46394836 (mod 2^28)`, i.e. `w ≡ 5799354 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_452[0]`. -/
theorem class1_u28_r46394836 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (5799354 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 5799354) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_452 (G := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 14839252 (mod 2^28)`, i.e. `w ≡ 1854906 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b27_13[23]`. -/
theorem class1_u28_r14839252 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1854906 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 1854906) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of27_13 (G := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 218492372 (mod 2^28)`, i.e. `w ≡ 27311546 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_88[17]`. -/
theorem class1_u28_r218492372 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (27311546 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 27311546) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_88 (G := Row314FootRank.b243_88[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 140537300 (mod 2^28)`, i.e. `w ≡ 17567162 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_147[0]`. -/
theorem class1_u28_r140537300 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (17567162 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 17567162) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_147 (G := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 111144404 (mod 2^28)`, i.e. `w ≡ 13893050 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_205[18]`. -/
theorem class1_u28_r111144404 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (13893050 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 13893050) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_205 (G := Row314FootRank.b243_205[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 42003924 (mod 2^28)`, i.e. `w ≡ 5250490 (mod 2^25)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_87[5]`. -/
theorem class1_u28_r42003924 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (5250490 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 5250490) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_87 (G := Row314FootRank.b729_87[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 50946900 (mod 2^28)`, i.e. `w ≡ 6368362 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b81_69[0]`. -/
theorem class1_u28_r50946900 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6368362 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 6368362) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 181822292 (mod 2^28)`, i.e. `w ≡ 22727786 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_27[0]`. -/
theorem class1_u28_r181822292 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (22727786 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 22727786) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 97542996 (mod 2^28)`, i.e. `w ≡ 12192874 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_184[13]`. -/
theorem class1_u28_r97542996 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (12192874 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 12192874) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_184 (G := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 124445524 (mod 2^28)`, i.e. `w ≡ 15555690 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_328[0]`. -/
theorem class1_u28_r124445524 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (15555690 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 15555690) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 154657620 (mod 2^28)`, i.e. `w ≡ 19332202 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_209[1]`. -/
theorem class1_u28_r154657620 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (19332202 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 19332202) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_209 (G := Row314FootRank.b729_209[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 202400596 (mod 2^28)`, i.e. `w ≡ 25300074 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_269[0]`. -/
theorem class1_u28_r202400596 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (25300074 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 25300074) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 258368340 (mod 2^28)`, i.e. `w ≡ 32296042 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b81_25[0]`. -/
theorem class1_u28_r258368340 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (32296042 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 32296042) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 237888340 (mod 2^28)`, i.e. `w ≡ 29736042 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_7[18]`. -/
theorem class1_u28_r237888340 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (29736042 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 29736042) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_7 (G := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 67101524 (mod 2^28)`, i.e. `w ≡ 8387690 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_257[7]`. -/
theorem class1_u28_r67101524 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (8387690 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 8387690) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 197354324 (mod 2^28)`, i.e. `w ≡ 24669290 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_386[9]`. -/
theorem class1_u28_r197354324 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (24669290 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 24669290) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_386 (G := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 112681812 (mod 2^28)`, i.e. `w ≡ 14085226 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_638[8]`. -/
theorem class1_u28_r112681812 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (14085226 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 14085226) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_638 (G := Row314FootRank.b729_638[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 216392532 (mod 2^28)`, i.e. `w ≡ 27049066 (mod 2^25)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_86[0]`. -/
theorem class1_u28_r216392532 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (27049066 + 2^25 * t)) :=
  atom_1 (m := 25) (r := 27049066) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_86 (G := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 36685284 (mod 2^29)`, i.e. `w ≡ 4585660 (mod 2^26)`: `d` is Called via `of729_13` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u29_r36685284 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (4585660 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 4585660) Row314FootCallerCheap.Paired.of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 404188660 (mod 2^29)`, i.e. `w ≡ 50523582 (mod 2^26)`: `d` is Called via `of729_48` gate 0 and Foot gate `b729_535[14]`. -/
theorem class1_u29_r404188660 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (50523582 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 50523582) Row314FootCallerCheap.Paired.of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_535 (G := Row314FootRank.b729_535[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 303419620 (mod 2^29)`, i.e. `w ≡ 37927452 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_102[9]`. -/
theorem class1_u29_r303419620 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (37927452 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 37927452) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_102 (G := Row314FootRank.b243_102[9]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 509087972 (mod 2^29)`, i.e. `w ≡ 63635996 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_297[0]`. -/
theorem class1_u29_r509087972 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (63635996 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 63635996) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_297 (G := Row314FootRank.b729_297[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 50172132 (mod 2^29)`, i.e. `w ≡ 6271516 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_573[0]`. -/
theorem class1_u29_r50172132 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6271516 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 6271516) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_573 (G := Row314FootRank.b729_573[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 24187108 (mod 2^29)`, i.e. `w ≡ 3023388 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_238[0]`. -/
theorem class1_u29_r24187108 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3023388 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 3023388) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_238 (G := Row314FootRank.b729_238[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 381374692 (mod 2^29)`, i.e. `w ≡ 47671836 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_194[18]`. -/
theorem class1_u29_r381374692 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (47671836 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 47671836) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_194 (G := Row314FootRank.b729_194[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 496095460 (mod 2^29)`, i.e. `w ≡ 62011932 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_494[0]`. -/
theorem class1_u29_r496095460 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (62011932 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 62011932) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_494 (G := Row314FootRank.b729_494[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 467980516 (mod 2^29)`, i.e. `w ≡ 58497564 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_646[0]`. -/
theorem class1_u29_r467980516 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (58497564 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 58497564) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_646 (G := Row314FootRank.b2187_646[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 85004516 (mod 2^29)`, i.e. `w ≡ 10625564 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_81[12]`. -/
theorem class1_u29_r85004516 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (10625564 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 10625564) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_81 (G := Row314FootRank.b243_81[12]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 526291172 (mod 2^29)`, i.e. `w ≡ 65786396 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_107[2]`. -/
theorem class1_u29_r526291172 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (65786396 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 65786396) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_107 (G := Row314FootRank.b243_107[2]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 238096612 (mod 2^29)`, i.e. `w ≡ 29762076 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b243_205[11]`. -/
theorem class1_u29_r238096612 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (29762076 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 29762076) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_205 (G := Row314FootRank.b243_205[11]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 413924 (mod 2^29)`, i.e. `w ≡ 51740 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_135[0]`. -/
theorem class1_u29_r413924 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (51740 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 51740) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_135 (G := Row314FootRank.b729_135[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 106352868 (mod 2^29)`, i.e. `w ≡ 13294108 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_153[15]`. -/
theorem class1_u29_r106352868 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (13294108 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 13294108) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_153 (G := Row314FootRank.b729_153[15]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 76157156 (mod 2^29)`, i.e. `w ≡ 9519644 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_179[0]`. -/
theorem class1_u29_r76157156 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (9519644 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 9519644) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_179 (G := Row314FootRank.b729_179[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 223252708 (mod 2^29)`, i.e. `w ≡ 27906588 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_257[18]`. -/
theorem class1_u29_r223252708 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (27906588 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 27906588) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 11194596 (mod 2^29)`, i.e. `w ≡ 1399324 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_435[0]`. -/
theorem class1_u29_r11194596 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (1399324 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 1399324) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_435 (G := Row314FootRank.b729_435[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 402821348 (mod 2^29)`, i.e. `w ≡ 50352668 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b729_540[3]`. -/
theorem class1_u29_r402821348 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (50352668 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 50352668) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_540 (G := Row314FootRank.b729_540[3]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 284692708 (mod 2^29)`, i.e. `w ≡ 35586588 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_114[0]`. -/
theorem class1_u29_r284692708 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (35586588 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 35586588) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_114 (G := Row314FootRank.b2187_114[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 115134692 (mod 2^29)`, i.e. `w ≡ 14391836 (mod 2^26)`: `d` is Called via `of729_76` gate 0 and Foot gate `b2187_1046[0]`. -/
theorem class1_u29_r115134692 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (14391836 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 14391836) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_1046 (G := Row314FootRank.b2187_1046[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 495948460 (mod 2^29)`, i.e. `w ≡ 61993557 (mod 2^26)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_69[0]`. -/
theorem class1_u29_r495948460 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (61993557 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 61993557) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 220828332 (mod 2^29)`, i.e. `w ≡ 27603541 (mod 2^26)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_27[0]`. -/
theorem class1_u29_r220828332 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (27603541 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 27603541) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 52269740 (mod 2^29)`, i.e. `w ≡ 6533717 (mod 2^26)`: `d` is Called via `of729_76` gate 15 and Foot gate `b243_130[8]`. -/
theorem class1_u29_r52269740 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6533717 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 6533717) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_130 (G := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 106074796 (mod 2^29)`, i.e. `w ≡ 13259349 (mod 2^26)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_328[0]`. -/
theorem class1_u29_r106074796 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (13259349 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 13259349) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 166498988 (mod 2^29)`, i.e. `w ≡ 20812373 (mod 2^26)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_47[14]`. -/
theorem class1_u29_r166498988 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (20812373 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 20812373) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_47 (G := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 261984940 (mod 2^29)`, i.e. `w ≡ 32748117 (mod 2^26)`: `d` is Called via `of729_76` gate 15 and Foot gate `b729_269[0]`. -/
theorem class1_u29_r261984940 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (32748117 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 32748117) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 373920428 (mod 2^29)`, i.e. `w ≡ 46740053 (mod 2^26)`: `d` is Called via `of729_76` gate 15 and Foot gate `b81_25[0]`. -/
theorem class1_u29_r373920428 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (46740053 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 46740053) Row314FootCallerCheap.Paired.of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 99860100 (mod 2^29)`, i.e. `w ≡ 12482512 (mod 2^26)`: `d` is Called via `of729_90` gate 0 and Foot gate `b243_23[0]`. -/
theorem class1_u29_r99860100 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (12482512 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 12482512) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 58703492 (mod 2^29)`, i.e. `w ≡ 7337936 (mod 2^26)`: `d` is Called via `of729_90` gate 0 and Foot gate `b243_107[0]`. -/
theorem class1_u29_r58703492 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (7337936 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 7337936) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_107 (G := Row314FootRank.b243_107[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 292535940 (mod 2^29)`, i.e. `w ≡ 36566992 (mod 2^26)`: `d` is Called via `of729_90` gate 0 and Foot gate `b729_257[17]`. -/
theorem class1_u29_r292535940 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (36566992 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 36566992) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 472104580 (mod 2^29)`, i.e. `w ≡ 59013072 (mod 2^26)`: `d` is Called via `of729_90` gate 0 and Foot gate `b729_621[8]`. -/
theorem class1_u29_r472104580 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (59013072 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 59013072) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_621 (G := Row314FootRank.b729_621[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 498450052 (mod 2^29)`, i.e. `w ≡ 62306256 (mod 2^26)`: `d` is Called via `of729_90` gate 0 and Foot gate `b729_155[10]`. -/
theorem class1_u29_r498450052 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (62306256 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 62306256) Row314FootCallerCheap.Paired.of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_155 (G := Row314FootRank.b729_155[10]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 348798900 (mod 2^29)`, i.e. `w ≡ 43599862 (mod 2^26)`: `d` is Called via `of729_131` gate 4 and Foot gate `b81_28[1]`. -/
theorem class1_u29_r348798900 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (43599862 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 43599862) Row314FootCallerCheap.Paired.of729_131
    (g := Row314JointCheap.book729_131[4]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 321137460 (mod 2^29)`, i.e. `w ≡ 40142182 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_69[0]`. -/
theorem class1_u29_r321137460 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (40142182 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 40142182) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_69 (G := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 50473780 (mod 2^29)`, i.e. `w ≡ 6309222 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_27[0]`. -/
theorem class1_u29_r50473780 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (6309222 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 6309222) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_27 (G := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 144780084 (mod 2^29)`, i.e. `w ≡ 18097510 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_206[10]`. -/
theorem class1_u29_r144780084 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (18097510 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 18097510) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_206 (G := Row314FootRank.b243_206[10]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 191179572 (mod 2^29)`, i.e. `w ≡ 23897446 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b729_328[0]`. -/
theorem class1_u29_r191179572 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (23897446 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 23897446) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_328 (G := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 243149620 (mod 2^29)`, i.e. `w ≡ 30393702 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b729_269[0]`. -/
theorem class1_u29_r243149620 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (30393702 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 30393702) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_269 (G := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 459418420 (mod 2^29)`, i.e. `w ≡ 57427302 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b81_25[0]`. -/
theorem class1_u29_r459418420 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (57427302 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 57427302) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_25 (G := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 266808116 (mod 2^29)`, i.e. `w ≡ 33351014 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b243_88[19]`. -/
theorem class1_u29_r266808116 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (33351014 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 33351014) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_88 (G := Row314FootRank.b243_88[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 362294068 (mod 2^29)`, i.e. `w ≡ 45286758 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b729_638[8]`. -/
theorem class1_u29_r362294068 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (45286758 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 45286758) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_638 (G := Row314FootRank.b729_638[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 431434548 (mod 2^29)`, i.e. `w ≡ 53929318 (mod 2^26)`: `d` is Called via `of729_212` gate 0 and Foot gate `b729_86[0]`. -/
theorem class1_u29_r431434548 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (53929318 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 53929318) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_86 (G := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 152979060 (mod 2^29)`, i.e. `w ≡ 19122382 (mod 2^26)`: `d` is Called via `of729_212` gate 6 and Foot gate `b81_28[1]`. -/
theorem class1_u29_r152979060 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (19122382 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 19122382) Row314FootCallerCheap.Paired.of729_212
    (g := Row314JointCheap.book729_212[6]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 378689204 (mod 2^29)`, i.e. `w ≡ 47336150 (mod 2^26)`: `d` is Called via `of729_218` gate 0 and Foot gate `b81_28[0]`. -/
theorem class1_u29_r378689204 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (47336150 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 47336150) Row314FootCallerCheap.Paired.of729_218
    (g := Row314JointCheap.book729_218[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 250807452 (mod 2^29)`, i.e. `w ≡ 31350931 (mod 2^26)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_55[0]`. -/
theorem class1_u29_r250807452 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (31350931 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 31350931) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_55 (G := Row314FootRank.b243_55[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 172852380 (mod 2^29)`, i.e. `w ≡ 21606547 (mod 2^26)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_206[0]`. -/
theorem class1_u29_r172852380 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (21606547 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 21606547) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_206 (G := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 140477596 (mod 2^29)`, i.e. `w ≡ 17559699 (mod 2^26)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_452[0]`. -/
theorem class1_u29_r140477596 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (17559699 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 17559699) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_452 (G := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 77366428 (mod 2^29)`, i.e. `w ≡ 9670803 (mod 2^26)`: `d` is Called via `of729_220` gate 0 and Foot gate `b27_13[23]`. -/
theorem class1_u29_r77366428 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (9670803 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 9670803) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of27_13 (G := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 484672668 (mod 2^29)`, i.e. `w ≡ 60584083 (mod 2^26)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_88[17]`. -/
theorem class1_u29_r484672668 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (60584083 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 60584083) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_88 (G := Row314FootRank.b243_88[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 328762524 (mod 2^29)`, i.e. `w ≡ 41095315 (mod 2^26)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_147[0]`. -/
theorem class1_u29_r328762524 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (41095315 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 41095315) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_147 (G := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 200836252 (mod 2^29)`, i.e. `w ≡ 25104531 (mod 2^26)`: `d` is Called via `of729_220` gate 0 and Foot gate `b243_65[0]`. -/
theorem class1_u29_r200836252 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (25104531 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 25104531) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_65 (G := Row314FootRank.b243_65[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 269976732 (mod 2^29)`, i.e. `w ≡ 33747091 (mod 2^26)`: `d` is Called via `of729_220` gate 0 and Foot gate `b729_124[19]`. -/
theorem class1_u29_r269976732 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (33747091 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 33747091) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_124 (G := Row314FootRank.b729_124[19]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 365706500 (mod 2^29)`, i.e. `w ≡ 45713312 (mod 2^26)`: `d` is Called via `of729_220` gate 3 and Foot gate `b81_28[0]`. -/
theorem class1_u29_r365706500 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (45713312 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 45713312) Row314FootCallerCheap.Paired.of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of81_28 (G := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 83231028 (mod 2^29)`, i.e. `w ≡ 10403878 (mod 2^26)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_23[0]`. -/
theorem class1_u29_r83231028 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (10403878 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 10403878) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_23 (G := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 496632116 (mod 2^29)`, i.e. `w ≡ 62079014 (mod 2^26)`: `d` is Called via `of729_357` gate 0 and Foot gate `b243_107[0]`. -/
theorem class1_u29_r496632116 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (62079014 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 62079014) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_107 (G := Row314FootRank.b243_107[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 124387636 (mod 2^29)`, i.e. `w ≡ 15548454 (mod 2^26)`: `d` is Called via `of729_357` gate 0 and Foot gate `b729_257[17]`. -/
theorem class1_u29_r124387636 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (15548454 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 15548454) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 405799220 (mod 2^29)`, i.e. `w ≡ 50724902 (mod 2^26)`: `d` is Called via `of729_357` gate 0 and Foot gate `b729_314[7]`. -/
theorem class1_u29_r405799220 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (50724902 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 50724902) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_314 (G := Row314FootRank.b729_314[7]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 126222644 (mod 2^29)`, i.e. `w ≡ 15777830 (mod 2^26)`: `d` is Called via `of729_357` gate 0 and Foot gate `b729_540[1]`. -/
theorem class1_u29_r126222644 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (15777830 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 15777830) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_540 (G := Row314FootRank.b729_540[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 205259060 (mod 2^29)`, i.e. `w ≡ 25657382 (mod 2^26)`: `d` is Called via `of729_357` gate 0 and Foot gate `b729_155[10]`. -/
theorem class1_u29_r205259060 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (25657382 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 25657382) Row314FootCallerCheap.Paired.of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_155 (G := Row314FootRank.b729_155[10]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 56454612 (mod 2^29)`, i.e. `w ≡ 7056826 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_189[25]`. -/
theorem class1_u29_r56454612 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (7056826 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 7056826) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_189 (G := Row314FootRank.b243_189[25]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 493923796 (mod 2^29)`, i.e. `w ≡ 61740474 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_102[9]`. -/
theorem class1_u29_r493923796 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (61740474 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 61740474) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_102 (G := Row314FootRank.b243_102[9]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 162721236 (mod 2^29)`, i.e. `w ≡ 20340154 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_297[0]`. -/
theorem class1_u29_r162721236 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (20340154 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 20340154) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_297 (G := Row314FootRank.b729_297[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 240676308 (mod 2^29)`, i.e. `w ≡ 30084538 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_573[0]`. -/
theorem class1_u29_r240676308 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (30084538 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 30084538) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_573 (G := Row314FootRank.b729_573[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 214691284 (mod 2^29)`, i.e. `w ≡ 26836410 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_238[0]`. -/
theorem class1_u29_r214691284 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (26836410 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 26836410) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_238 (G := Row314FootRank.b729_238[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 149728724 (mod 2^29)`, i.e. `w ≡ 18716090 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_494[0]`. -/
theorem class1_u29_r149728724 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (18716090 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 18716090) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_494 (G := Row314FootRank.b729_494[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 121613780 (mod 2^29)`, i.e. `w ≡ 15201722 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b2187_646[0]`. -/
theorem class1_u29_r121613780 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (15201722 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 15201722) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_646 (G := Row314FootRank.b2187_646[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 275508692 (mod 2^29)`, i.e. `w ≡ 34438586 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b243_0[10]`. -/
theorem class1_u29_r275508692 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (34438586 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 34438586) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_0 (G := Row314FootRank.b243_0[10]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 266661332 (mod 2^29)`, i.e. `w ≡ 33332666 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_179[0]`. -/
theorem class1_u29_r266661332 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (33332666 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 33332666) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_179 (G := Row314FootRank.b729_179[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 413756884 (mod 2^29)`, i.e. `w ≡ 51719610 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_257[18]`. -/
theorem class1_u29_r413756884 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (51719610 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 51719610) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_257 (G := Row314FootRank.b729_257[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 201698772 (mod 2^29)`, i.e. `w ≡ 25212346 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_435[0]`. -/
theorem class1_u29_r201698772 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (25212346 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 25212346) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_435 (G := Row314FootRank.b729_435[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 475196884 (mod 2^29)`, i.e. `w ≡ 59399610 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b2187_114[0]`. -/
theorem class1_u29_r475196884 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (59399610 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 59399610) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_114 (G := Row314FootRank.b2187_114[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 360902100 (mod 2^29)`, i.e. `w ≡ 45112762 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b729_45[4]`. -/
theorem class1_u29_r360902100 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (45112762 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 45112762) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_45 (G := Row314FootRank.b729_45[4]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 84766164 (mod 2^29)`, i.e. `w ≡ 10595770 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b2187_21[8]`. -/
theorem class1_u29_r84766164 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (10595770 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 10595770) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of2187_21 (G := Row314FootRank.b2187_21[8]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 405368276 (mod 2^29)`, i.e. `w ≡ 50671034 (mod 2^26)`: `d` is Called via `of729_548` gate 0 and Foot gate `b59049_41082[1]`. -/
theorem class1_u29_r405368276 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (50671034 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 50671034) Row314FootCallerCheap.Paired.of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of59049_41082 (G := Row314FootRank.b59049_41082[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 388883284 (mod 2^29)`, i.e. `w ≡ 48610410 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_55[0]`. -/
theorem class1_u29_r388883284 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (48610410 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 48610410) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_55 (G := Row314FootRank.b243_55[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 155018068 (mod 2^29)`, i.e. `w ≡ 19377258 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_206[0]`. -/
theorem class1_u29_r155018068 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (19377258 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 19377258) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_206 (G := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 403694420 (mod 2^29)`, i.e. `w ≡ 50461802 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_481[1]`. -/
theorem class1_u29_r403694420 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (50461802 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 50461802) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_481 (G := Row314FootRank.b729_481[1]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 57893716 (mod 2^29)`, i.e. `w ≡ 7236714 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_452[0]`. -/
theorem class1_u29_r57893716 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (7236714 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 7236714) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_452 (G := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 405431124 (mod 2^29)`, i.e. `w ≡ 50678890 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b27_13[23]`. -/
theorem class1_u29_r405431124 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (50678890 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 50678890) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of27_13 (G := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 16737108 (mod 2^29)`, i.e. `w ≡ 2092138 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_88[17]`. -/
theorem class1_u29_r16737108 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (2092138 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 2092138) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_88 (G := Row314FootRank.b243_88[17]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 85877588 (mod 2^29)`, i.e. `w ≡ 10734698 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_147[0]`. -/
theorem class1_u29_r85877588 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (10734698 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 10734698) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_147 (G := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 446391124 (mod 2^29)`, i.e. `w ≡ 55798890 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b243_205[18]`. -/
theorem class1_u29_r446391124 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (55798890 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 55798890) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of243_205 (G := Row314FootRank.b243_205[18]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

/-- `z ≡ 31548244 (mod 2^29)`, i.e. `w ≡ 3943530 (mod 2^26)`: `d` is Called via `of729_656` gate 0 and Foot gate `b729_87[5]`. -/
theorem class1_u29_r31548244 (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (3943530 + 2^26 * t)) :=
  atom_1 (m := 26) (r := 3943530) Row314FootCallerCheap.Paired.of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel)) (List.getElem_mem _)
    Row314FootRank.CompanionBook.of729_87 (G := Row314FootRank.b729_87[5]'(by decide +kernel))
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) L t

end CollatzConjecture.Row314FloorAtomsCalled
