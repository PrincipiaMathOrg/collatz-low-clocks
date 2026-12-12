import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage000
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage004
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage005
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage014
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage015
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage016
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage017
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage018
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage019
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage020
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage021
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage022

namespace CollatzConjecture.Row314TwoFamilyIndependentOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem node243_3 (z : ℕ) : CoveredAt (3+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 3+243*z=3+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_3 (z/3) included inv positive live unpriced below
  · have eqn : 3+243*z=246+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_246 (z/3) included inv positive live unpriced below
  · have eqn : 3+243*z=489+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_489 (z/3) included inv positive live unpriced below

theorem node243_84 (z : ℕ) : CoveredAt (84+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 84+243*z=84+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_84 (z/3) included inv positive live unpriced below
  · have eqn : 84+243*z=327+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_327 (z/3) included inv positive live unpriced below
  · have eqn : 84+243*z=570+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_570 (z/3) included inv positive live unpriced below

theorem node243_165 (z : ℕ) : CoveredAt (165+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 165+243*z=165+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_165 (z/3) included inv positive live unpriced below
  · have eqn : 165+243*z=408+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_408 (z/3) included inv positive live unpriced below
  · have eqn : 165+243*z=651+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_651 (z/3) included inv positive live unpriced below

theorem node81_3 (z : ℕ) : CoveredAt (3+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 3+81*z=3+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_3 (z/3) included inv positive live unpriced below
  · have eqn : 3+81*z=84+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_84 (z/3) included inv positive live unpriced below
  · have eqn : 3+81*z=165+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_165 (z/3) included inv positive live unpriced below

theorem node243_30 (z : ℕ) : CoveredAt (30+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 30+243*z=30+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_30 (z/3) included inv positive live unpriced below
  · have eqn : 30+243*z=273+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_273 (z/3) included inv positive live unpriced below
  · have eqn : 30+243*z=516+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_516 (z/3) included inv positive live unpriced below

theorem node243_111 (z : ℕ) : CoveredAt (111+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 111+243*z=111+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_111 (z/3) included inv positive live unpriced below
  · have eqn : 111+243*z=354+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_354 (z/3) included inv positive live unpriced below
  · have eqn : 111+243*z=597+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_597 (z/3) included inv positive live unpriced below

theorem node243_192 (z : ℕ) : CoveredAt (192+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 192+243*z=192+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_192 (z/3) included inv positive live unpriced below
  · have eqn : 192+243*z=435+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_435 (z/3) included inv positive live unpriced below
  · have eqn : 192+243*z=678+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_678 (z/3) included inv positive live unpriced below

theorem node81_30 (z : ℕ) : CoveredAt (30+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 30+81*z=30+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_30 (z/3) included inv positive live unpriced below
  · have eqn : 30+81*z=111+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_111 (z/3) included inv positive live unpriced below
  · have eqn : 30+81*z=192+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_192 (z/3) included inv positive live unpriced below

theorem node243_138 (z : ℕ) : CoveredAt (138+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 138+243*z=138+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_138 (z/3) included inv positive live unpriced below
  · have eqn : 138+243*z=381+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_381 (z/3) included inv positive live unpriced below
  · have eqn : 138+243*z=624+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_624 (z/3) included inv positive live unpriced below

theorem node243_219 (z : ℕ) : CoveredAt (219+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 219+243*z=219+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_219 (z/3) included inv positive live unpriced below
  · have eqn : 219+243*z=462+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_462 (z/3) included inv positive live unpriced below
  · have eqn : 219+243*z=705+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_705 (z/3) included inv positive live unpriced below

theorem node81_57 (z : ℕ) : CoveredAt (57+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 57+81*z=57+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_57 (z/3) included inv positive live unpriced below
  · have eqn : 57+81*z=138+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_138 (z/3) included inv positive live unpriced below
  · have eqn : 57+81*z=219+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_219 (z/3) included inv positive live unpriced below

theorem node27_3 (z : ℕ) : CoveredAt (3+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 3+27*z=3+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_3 (z/3) included inv positive live unpriced below
  · have eqn : 3+27*z=30+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_30 (z/3) included inv positive live unpriced below
  · have eqn : 3+27*z=57+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_57 (z/3) included inv positive live unpriced below

theorem node243_12 (z : ℕ) : CoveredAt (12+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 12+243*z=12+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_12 (z/3) included inv positive live unpriced below
  · have eqn : 12+243*z=255+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_255 (z/3) included inv positive live unpriced below
  · have eqn : 12+243*z=498+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_498 (z/3) included inv positive live unpriced below

theorem node243_93 (z : ℕ) : CoveredAt (93+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 93+243*z=93+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_93 (z/3) included inv positive live unpriced below
  · have eqn : 93+243*z=336+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_336 (z/3) included inv positive live unpriced below
  · have eqn : 93+243*z=579+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_579 (z/3) included inv positive live unpriced below

theorem node243_174 (z : ℕ) : CoveredAt (174+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 174+243*z=174+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_174 (z/3) included inv positive live unpriced below
  · have eqn : 174+243*z=417+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_417 (z/3) included inv positive live unpriced below
  · have eqn : 174+243*z=660+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_660 (z/3) included inv positive live unpriced below

theorem node81_12 (z : ℕ) : CoveredAt (12+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 12+81*z=12+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_12 (z/3) included inv positive live unpriced below
  · have eqn : 12+81*z=93+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_93 (z/3) included inv positive live unpriced below
  · have eqn : 12+81*z=174+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_174 (z/3) included inv positive live unpriced below

theorem node81_39 (z : ℕ) : CoveredAt (39+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 39+81*z=39+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_39 (z/3) included inv positive live unpriced below
  · have eqn : 39+81*z=120+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_120 (z/3) included inv positive live unpriced below
  · have eqn : 39+81*z=201+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_201 (z/3) included inv positive live unpriced below

theorem node243_228 (z : ℕ) : CoveredAt (228+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 228+243*z=228+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_228 (z/3) included inv positive live unpriced below
  · have eqn : 228+243*z=471+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_471 (z/3) included inv positive live unpriced below
  · have eqn : 228+243*z=714+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_714 (z/3) included inv positive live unpriced below

theorem node81_66 (z : ℕ) : CoveredAt (66+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 66+81*z=66+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_66 (z/3) included inv positive live unpriced below
  · have eqn : 66+81*z=147+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_147 (z/3) included inv positive live unpriced below
  · have eqn : 66+81*z=228+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_228 (z/3) included inv positive live unpriced below

theorem node27_12 (z : ℕ) : CoveredAt (12+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 12+27*z=12+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_12 (z/3) included inv positive live unpriced below
  · have eqn : 12+27*z=39+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_39 (z/3) included inv positive live unpriced below
  · have eqn : 12+27*z=66+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_66 (z/3) included inv positive live unpriced below

theorem node243_21 (z : ℕ) : CoveredAt (21+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 21+243*z=21+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_21 (z/3) included inv positive live unpriced below
  · have eqn : 21+243*z=264+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_264 (z/3) included inv positive live unpriced below
  · have eqn : 21+243*z=507+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_507 (z/3) included inv positive live unpriced below

theorem node243_102 (z : ℕ) : CoveredAt (102+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 102+243*z=102+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_102 (z/3) included inv positive live unpriced below
  · have eqn : 102+243*z=345+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_345 (z/3) included inv positive live unpriced below
  · have eqn : 102+243*z=588+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_588 (z/3) included inv positive live unpriced below

theorem node243_183 (z : ℕ) : CoveredAt (183+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 183+243*z=183+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_183 (z/3) included inv positive live unpriced below
  · have eqn : 183+243*z=426+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_426 (z/3) included inv positive live unpriced below
  · have eqn : 183+243*z=669+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_669 (z/3) included inv positive live unpriced below

theorem node81_21 (z : ℕ) : CoveredAt (21+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 21+81*z=21+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_21 (z/3) included inv positive live unpriced below
  · have eqn : 21+81*z=102+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_102 (z/3) included inv positive live unpriced below
  · have eqn : 21+81*z=183+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_183 (z/3) included inv positive live unpriced below

theorem node243_48 (z : ℕ) : CoveredAt (48+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 48+243*z=48+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_48 (z/3) included inv positive live unpriced below
  · have eqn : 48+243*z=291+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_291 (z/3) included inv positive live unpriced below
  · have eqn : 48+243*z=534+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_534 (z/3) included inv positive live unpriced below

theorem node81_48 (z : ℕ) : CoveredAt (48+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 48+81*z=48+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_48 (z/3) included inv positive live unpriced below
  · have eqn : 48+81*z=129+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_129 (z/3) included inv positive live unpriced below
  · have eqn : 48+81*z=210+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_210 (z/3) included inv positive live unpriced below

theorem node243_75 (z : ℕ) : CoveredAt (75+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 75+243*z=75+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_75 (z/3) included inv positive live unpriced below
  · have eqn : 75+243*z=318+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_318 (z/3) included inv positive live unpriced below
  · have eqn : 75+243*z=561+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_561 (z/3) included inv positive live unpriced below

theorem node243_156 (z : ℕ) : CoveredAt (156+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 156+243*z=156+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_156 (z/3) included inv positive live unpriced below
  · have eqn : 156+243*z=399+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_399 (z/3) included inv positive live unpriced below
  · have eqn : 156+243*z=642+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_642 (z/3) included inv positive live unpriced below

theorem node243_237 (z : ℕ) : CoveredAt (237+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 237+243*z=237+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_237 (z/3) included inv positive live unpriced below
  · have eqn : 237+243*z=480+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_480 (z/3) included inv positive live unpriced below
  · have eqn : 237+243*z=723+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_723 (z/3) included inv positive live unpriced below

theorem node81_75 (z : ℕ) : CoveredAt (75+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 75+81*z=75+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_75 (z/3) included inv positive live unpriced below
  · have eqn : 75+81*z=156+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_156 (z/3) included inv positive live unpriced below
  · have eqn : 75+81*z=237+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_237 (z/3) included inv positive live unpriced below

theorem node27_21 (z : ℕ) : CoveredAt (21+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 21+27*z=21+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_21 (z/3) included inv positive live unpriced below
  · have eqn : 21+27*z=48+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_48 (z/3) included inv positive live unpriced below
  · have eqn : 21+27*z=75+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_75 (z/3) included inv positive live unpriced below

theorem node9_3 (z : ℕ) : CoveredAt (3+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 3+9*z=3+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_3 (z/3) included inv positive live unpriced below
  · have eqn : 3+9*z=12+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_12 (z/3) included inv positive live unpriced below
  · have eqn : 3+9*z=21+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_21 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
