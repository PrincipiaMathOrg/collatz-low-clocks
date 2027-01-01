import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage000
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage001
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage006
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage007
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage013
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
theorem node243_1 (z : ℕ) : CoveredAt (1+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 1+243*z=1+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_1 (z/3) included inv positive live unpriced below
  · have eqn : 1+243*z=244+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_244 (z/3) included inv positive live unpriced below
  · have eqn : 1+243*z=487+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_487 (z/3) included inv positive live unpriced below

theorem node243_163 (z : ℕ) : CoveredAt (163+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 163+243*z=163+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_163 (z/3) included inv positive live unpriced below
  · have eqn : 163+243*z=406+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_406 (z/3) included inv positive live unpriced below
  · have eqn : 163+243*z=649+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_649 (z/3) included inv positive live unpriced below

theorem node81_1 (z : ℕ) : CoveredAt (1+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 1+81*z=1+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_1 (z/3) included inv positive live unpriced below
  · have eqn : 1+81*z=82+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_82 (z/3) included inv positive live unpriced below
  · have eqn : 1+81*z=163+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_163 (z/3) included inv positive live unpriced below

theorem node243_28 (z : ℕ) : CoveredAt (28+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 28+243*z=28+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_28 (z/3) included inv positive live unpriced below
  · have eqn : 28+243*z=271+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_271 (z/3) included inv positive live unpriced below
  · have eqn : 28+243*z=514+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_514 (z/3) included inv positive live unpriced below

theorem node243_109 (z : ℕ) : CoveredAt (109+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 109+243*z=109+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_109 (z/3) included inv positive live unpriced below
  · have eqn : 109+243*z=352+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_352 (z/3) included inv positive live unpriced below
  · have eqn : 109+243*z=595+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_595 (z/3) included inv positive live unpriced below

theorem node243_190 (z : ℕ) : CoveredAt (190+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 190+243*z=190+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_190 (z/3) included inv positive live unpriced below
  · have eqn : 190+243*z=433+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_433 (z/3) included inv positive live unpriced below
  · have eqn : 190+243*z=676+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_676 (z/3) included inv positive live unpriced below

theorem node81_28 (z : ℕ) : CoveredAt (28+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 28+81*z=28+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_28 (z/3) included inv positive live unpriced below
  · have eqn : 28+81*z=109+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_109 (z/3) included inv positive live unpriced below
  · have eqn : 28+81*z=190+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_190 (z/3) included inv positive live unpriced below

theorem node243_55 (z : ℕ) : CoveredAt (55+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 55+243*z=55+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_55 (z/3) included inv positive live unpriced below
  · have eqn : 55+243*z=298+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_298 (z/3) included inv positive live unpriced below
  · have eqn : 55+243*z=541+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_541 (z/3) included inv positive live unpriced below

theorem node243_136 (z : ℕ) : CoveredAt (136+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 136+243*z=136+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_136 (z/3) included inv positive live unpriced below
  · have eqn : 136+243*z=379+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_379 (z/3) included inv positive live unpriced below
  · have eqn : 136+243*z=622+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_622 (z/3) included inv positive live unpriced below

theorem node81_55 (z : ℕ) : CoveredAt (55+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 55+81*z=55+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_55 (z/3) included inv positive live unpriced below
  · have eqn : 55+81*z=136+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_136 (z/3) included inv positive live unpriced below
  · have eqn : 55+81*z=217+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_217 (z/3) included inv positive live unpriced below

theorem node27_1 (z : ℕ) : CoveredAt (1+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 1+27*z=1+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_1 (z/3) included inv positive live unpriced below
  · have eqn : 1+27*z=28+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_28 (z/3) included inv positive live unpriced below
  · have eqn : 1+27*z=55+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_55 (z/3) included inv positive live unpriced below

theorem node243_10 (z : ℕ) : CoveredAt (10+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 10+243*z=10+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_10 (z/3) included inv positive live unpriced below
  · have eqn : 10+243*z=253+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_253 (z/3) included inv positive live unpriced below
  · have eqn : 10+243*z=496+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_496 (z/3) included inv positive live unpriced below

theorem node243_172 (z : ℕ) : CoveredAt (172+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 172+243*z=172+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_172 (z/3) included inv positive live unpriced below
  · have eqn : 172+243*z=415+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_415 (z/3) included inv positive live unpriced below
  · have eqn : 172+243*z=658+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_658 (z/3) included inv positive live unpriced below

theorem node81_10 (z : ℕ) : CoveredAt (10+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 10+81*z=10+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_10 (z/3) included inv positive live unpriced below
  · have eqn : 10+81*z=91+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_91 (z/3) included inv positive live unpriced below
  · have eqn : 10+81*z=172+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_172 (z/3) included inv positive live unpriced below

theorem node243_64 (z : ℕ) : CoveredAt (64+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 64+243*z=64+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_64 (z/3) included inv positive live unpriced below
  · have eqn : 64+243*z=307+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_307 (z/3) included inv positive live unpriced below
  · have eqn : 64+243*z=550+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_550 (z/3) included inv positive live unpriced below

theorem node243_226 (z : ℕ) : CoveredAt (226+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 226+243*z=226+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_226 (z/3) included inv positive live unpriced below
  · have eqn : 226+243*z=469+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_469 (z/3) included inv positive live unpriced below
  · have eqn : 226+243*z=712+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_712 (z/3) included inv positive live unpriced below

theorem node81_64 (z : ℕ) : CoveredAt (64+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 64+81*z=64+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_64 (z/3) included inv positive live unpriced below
  · have eqn : 64+81*z=145+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_145 (z/3) included inv positive live unpriced below
  · have eqn : 64+81*z=226+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_226 (z/3) included inv positive live unpriced below

theorem node27_10 (z : ℕ) : CoveredAt (10+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 10+27*z=10+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_10 (z/3) included inv positive live unpriced below
  · have eqn : 10+27*z=37+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray81_37 (z/3) included inv positive live unpriced below
  · have eqn : 10+27*z=64+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_64 (z/3) included inv positive live unpriced below

theorem node243_19 (z : ℕ) : CoveredAt (19+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 19+243*z=19+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_19 (z/3) included inv positive live unpriced below
  · have eqn : 19+243*z=262+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_262 (z/3) included inv positive live unpriced below
  · have eqn : 19+243*z=505+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_505 (z/3) included inv positive live unpriced below

theorem node243_181 (z : ℕ) : CoveredAt (181+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 181+243*z=181+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_181 (z/3) included inv positive live unpriced below
  · have eqn : 181+243*z=424+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_424 (z/3) included inv positive live unpriced below
  · have eqn : 181+243*z=667+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_667 (z/3) included inv positive live unpriced below

theorem node81_19 (z : ℕ) : CoveredAt (19+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 19+81*z=19+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_19 (z/3) included inv positive live unpriced below
  · have eqn : 19+81*z=100+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_100 (z/3) included inv positive live unpriced below
  · have eqn : 19+81*z=181+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_181 (z/3) included inv positive live unpriced below

theorem node243_46 (z : ℕ) : CoveredAt (46+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 46+243*z=46+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_46 (z/3) included inv positive live unpriced below
  · have eqn : 46+243*z=289+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_289 (z/3) included inv positive live unpriced below
  · have eqn : 46+243*z=532+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_532 (z/3) included inv positive live unpriced below

theorem node243_208 (z : ℕ) : CoveredAt (208+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 208+243*z=208+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_208 (z/3) included inv positive live unpriced below
  · have eqn : 208+243*z=451+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_451 (z/3) included inv positive live unpriced below
  · have eqn : 208+243*z=694+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_694 (z/3) included inv positive live unpriced below

theorem node81_46 (z : ℕ) : CoveredAt (46+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 46+81*z=46+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_46 (z/3) included inv positive live unpriced below
  · have eqn : 46+81*z=127+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_127 (z/3) included inv positive live unpriced below
  · have eqn : 46+81*z=208+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_208 (z/3) included inv positive live unpriced below

theorem node243_154 (z : ℕ) : CoveredAt (154+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 154+243*z=154+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_154 (z/3) included inv positive live unpriced below
  · have eqn : 154+243*z=397+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_397 (z/3) included inv positive live unpriced below
  · have eqn : 154+243*z=640+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_640 (z/3) included inv positive live unpriced below

theorem node243_235 (z : ℕ) : CoveredAt (235+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 235+243*z=235+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_235 (z/3) included inv positive live unpriced below
  · have eqn : 235+243*z=478+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_478 (z/3) included inv positive live unpriced below
  · have eqn : 235+243*z=721+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_721 (z/3) included inv positive live unpriced below

theorem node81_73 (z : ℕ) : CoveredAt (73+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 73+81*z=73+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_73 (z/3) included inv positive live unpriced below
  · have eqn : 73+81*z=154+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_154 (z/3) included inv positive live unpriced below
  · have eqn : 73+81*z=235+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_235 (z/3) included inv positive live unpriced below

theorem node27_19 (z : ℕ) : CoveredAt (19+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 19+27*z=19+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_19 (z/3) included inv positive live unpriced below
  · have eqn : 19+27*z=46+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_46 (z/3) included inv positive live unpriced below
  · have eqn : 19+27*z=73+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_73 (z/3) included inv positive live unpriced below

theorem node9_1 (z : ℕ) : CoveredAt (1+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 1+9*z=1+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_1 (z/3) included inv positive live unpriced below
  · have eqn : 1+9*z=10+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_10 (z/3) included inv positive live unpriced below
  · have eqn : 1+9*z=19+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_19 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
