import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage002
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage011
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage012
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
theorem node243_5 (z : ℕ) : CoveredAt (5+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 5+243*z=5+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_5 (z/3) included inv positive live unpriced below
  · have eqn : 5+243*z=248+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_248 (z/3) included inv positive live unpriced below
  · have eqn : 5+243*z=491+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_491 (z/3) included inv positive live unpriced below

theorem node243_86 (z : ℕ) : CoveredAt (86+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 86+243*z=86+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_86 (z/3) included inv positive live unpriced below
  · have eqn : 86+243*z=329+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_329 (z/3) included inv positive live unpriced below
  · have eqn : 86+243*z=572+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_572 (z/3) included inv positive live unpriced below

theorem node243_167 (z : ℕ) : CoveredAt (167+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 167+243*z=167+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_167 (z/3) included inv positive live unpriced below
  · have eqn : 167+243*z=410+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_410 (z/3) included inv positive live unpriced below
  · have eqn : 167+243*z=653+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_653 (z/3) included inv positive live unpriced below

theorem node81_5 (z : ℕ) : CoveredAt (5+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 5+81*z=5+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_5 (z/3) included inv positive live unpriced below
  · have eqn : 5+81*z=86+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_86 (z/3) included inv positive live unpriced below
  · have eqn : 5+81*z=167+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_167 (z/3) included inv positive live unpriced below

theorem node243_32 (z : ℕ) : CoveredAt (32+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 32+243*z=32+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_32 (z/3) included inv positive live unpriced below
  · have eqn : 32+243*z=275+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_275 (z/3) included inv positive live unpriced below
  · have eqn : 32+243*z=518+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_518 (z/3) included inv positive live unpriced below

theorem node243_113 (z : ℕ) : CoveredAt (113+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 113+243*z=113+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_113 (z/3) included inv positive live unpriced below
  · have eqn : 113+243*z=356+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_356 (z/3) included inv positive live unpriced below
  · have eqn : 113+243*z=599+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_599 (z/3) included inv positive live unpriced below

theorem node243_194 (z : ℕ) : CoveredAt (194+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 194+243*z=194+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_194 (z/3) included inv positive live unpriced below
  · have eqn : 194+243*z=437+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_437 (z/3) included inv positive live unpriced below
  · have eqn : 194+243*z=680+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_680 (z/3) included inv positive live unpriced below

theorem node81_32 (z : ℕ) : CoveredAt (32+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 32+81*z=32+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_32 (z/3) included inv positive live unpriced below
  · have eqn : 32+81*z=113+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_113 (z/3) included inv positive live unpriced below
  · have eqn : 32+81*z=194+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_194 (z/3) included inv positive live unpriced below

theorem node243_59 (z : ℕ) : CoveredAt (59+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 59+243*z=59+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_59 (z/3) included inv positive live unpriced below
  · have eqn : 59+243*z=302+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_302 (z/3) included inv positive live unpriced below
  · have eqn : 59+243*z=545+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_545 (z/3) included inv positive live unpriced below

theorem node243_140 (z : ℕ) : CoveredAt (140+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 140+243*z=140+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_140 (z/3) included inv positive live unpriced below
  · have eqn : 140+243*z=383+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_383 (z/3) included inv positive live unpriced below
  · have eqn : 140+243*z=626+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_626 (z/3) included inv positive live unpriced below

theorem node243_221 (z : ℕ) : CoveredAt (221+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 221+243*z=221+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_221 (z/3) included inv positive live unpriced below
  · have eqn : 221+243*z=464+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_464 (z/3) included inv positive live unpriced below
  · have eqn : 221+243*z=707+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_707 (z/3) included inv positive live unpriced below

theorem node81_59 (z : ℕ) : CoveredAt (59+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 59+81*z=59+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_59 (z/3) included inv positive live unpriced below
  · have eqn : 59+81*z=140+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_140 (z/3) included inv positive live unpriced below
  · have eqn : 59+81*z=221+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_221 (z/3) included inv positive live unpriced below

theorem node27_5 (z : ℕ) : CoveredAt (5+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 5+27*z=5+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_5 (z/3) included inv positive live unpriced below
  · have eqn : 5+27*z=32+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_32 (z/3) included inv positive live unpriced below
  · have eqn : 5+27*z=59+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_59 (z/3) included inv positive live unpriced below

theorem node243_14 (z : ℕ) : CoveredAt (14+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 14+243*z=14+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_14 (z/3) included inv positive live unpriced below
  · have eqn : 14+243*z=257+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_257 (z/3) included inv positive live unpriced below
  · have eqn : 14+243*z=500+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_500 (z/3) included inv positive live unpriced below

theorem node243_95 (z : ℕ) : CoveredAt (95+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 95+243*z=95+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_95 (z/3) included inv positive live unpriced below
  · have eqn : 95+243*z=338+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_338 (z/3) included inv positive live unpriced below
  · have eqn : 95+243*z=581+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_581 (z/3) included inv positive live unpriced below

theorem node243_176 (z : ℕ) : CoveredAt (176+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 176+243*z=176+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_176 (z/3) included inv positive live unpriced below
  · have eqn : 176+243*z=419+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_419 (z/3) included inv positive live unpriced below
  · have eqn : 176+243*z=662+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_662 (z/3) included inv positive live unpriced below

theorem node81_14 (z : ℕ) : CoveredAt (14+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 14+81*z=14+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_14 (z/3) included inv positive live unpriced below
  · have eqn : 14+81*z=95+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_95 (z/3) included inv positive live unpriced below
  · have eqn : 14+81*z=176+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_176 (z/3) included inv positive live unpriced below

theorem node243_203 (z : ℕ) : CoveredAt (203+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 203+243*z=203+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_203 (z/3) included inv positive live unpriced below
  · have eqn : 203+243*z=446+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_446 (z/3) included inv positive live unpriced below
  · have eqn : 203+243*z=689+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_689 (z/3) included inv positive live unpriced below

theorem node81_41 (z : ℕ) : CoveredAt (41+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 41+81*z=41+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_41 (z/3) included inv positive live unpriced below
  · have eqn : 41+81*z=122+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_122 (z/3) included inv positive live unpriced below
  · have eqn : 41+81*z=203+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_203 (z/3) included inv positive live unpriced below

theorem node243_149 (z : ℕ) : CoveredAt (149+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 149+243*z=149+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_149 (z/3) included inv positive live unpriced below
  · have eqn : 149+243*z=392+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_392 (z/3) included inv positive live unpriced below
  · have eqn : 149+243*z=635+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_635 (z/3) included inv positive live unpriced below

theorem node243_230 (z : ℕ) : CoveredAt (230+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 230+243*z=230+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_230 (z/3) included inv positive live unpriced below
  · have eqn : 230+243*z=473+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_473 (z/3) included inv positive live unpriced below
  · have eqn : 230+243*z=716+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_716 (z/3) included inv positive live unpriced below

theorem node81_68 (z : ℕ) : CoveredAt (68+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 68+81*z=68+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_68 (z/3) included inv positive live unpriced below
  · have eqn : 68+81*z=149+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_149 (z/3) included inv positive live unpriced below
  · have eqn : 68+81*z=230+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_230 (z/3) included inv positive live unpriced below

theorem node27_14 (z : ℕ) : CoveredAt (14+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 14+27*z=14+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_14 (z/3) included inv positive live unpriced below
  · have eqn : 14+27*z=41+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_41 (z/3) included inv positive live unpriced below
  · have eqn : 14+27*z=68+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_68 (z/3) included inv positive live unpriced below

theorem node243_23 (z : ℕ) : CoveredAt (23+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 23+243*z=23+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_23 (z/3) included inv positive live unpriced below
  · have eqn : 23+243*z=266+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_266 (z/3) included inv positive live unpriced below
  · have eqn : 23+243*z=509+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_509 (z/3) included inv positive live unpriced below

theorem node243_104 (z : ℕ) : CoveredAt (104+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 104+243*z=104+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_104 (z/3) included inv positive live unpriced below
  · have eqn : 104+243*z=347+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_347 (z/3) included inv positive live unpriced below
  · have eqn : 104+243*z=590+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_590 (z/3) included inv positive live unpriced below

theorem node243_185 (z : ℕ) : CoveredAt (185+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 185+243*z=185+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_185 (z/3) included inv positive live unpriced below
  · have eqn : 185+243*z=428+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_428 (z/3) included inv positive live unpriced below
  · have eqn : 185+243*z=671+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_671 (z/3) included inv positive live unpriced below

theorem node81_23 (z : ℕ) : CoveredAt (23+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 23+81*z=23+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_23 (z/3) included inv positive live unpriced below
  · have eqn : 23+81*z=104+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_104 (z/3) included inv positive live unpriced below
  · have eqn : 23+81*z=185+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_185 (z/3) included inv positive live unpriced below

theorem node243_50 (z : ℕ) : CoveredAt (50+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 50+243*z=50+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_50 (z/3) included inv positive live unpriced below
  · have eqn : 50+243*z=293+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_293 (z/3) included inv positive live unpriced below
  · have eqn : 50+243*z=536+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_536 (z/3) included inv positive live unpriced below

theorem node243_131 (z : ℕ) : CoveredAt (131+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 131+243*z=131+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_131 (z/3) included inv positive live unpriced below
  · have eqn : 131+243*z=374+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_374 (z/3) included inv positive live unpriced below
  · have eqn : 131+243*z=617+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_617 (z/3) included inv positive live unpriced below

theorem node243_212 (z : ℕ) : CoveredAt (212+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 212+243*z=212+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_212 (z/3) included inv positive live unpriced below
  · have eqn : 212+243*z=455+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_455 (z/3) included inv positive live unpriced below
  · have eqn : 212+243*z=698+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_698 (z/3) included inv positive live unpriced below

theorem node81_50 (z : ℕ) : CoveredAt (50+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 50+81*z=50+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_50 (z/3) included inv positive live unpriced below
  · have eqn : 50+81*z=131+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_131 (z/3) included inv positive live unpriced below
  · have eqn : 50+81*z=212+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_212 (z/3) included inv positive live unpriced below

theorem node243_77 (z : ℕ) : CoveredAt (77+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 77+243*z=77+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_77 (z/3) included inv positive live unpriced below
  · have eqn : 77+243*z=320+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_320 (z/3) included inv positive live unpriced below
  · have eqn : 77+243*z=563+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_563 (z/3) included inv positive live unpriced below

theorem node243_239 (z : ℕ) : CoveredAt (239+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 239+243*z=239+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_239 (z/3) included inv positive live unpriced below
  · have eqn : 239+243*z=482+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_482 (z/3) included inv positive live unpriced below
  · have eqn : 239+243*z=725+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_725 (z/3) included inv positive live unpriced below

theorem node81_77 (z : ℕ) : CoveredAt (77+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 77+81*z=77+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_77 (z/3) included inv positive live unpriced below
  · have eqn : 77+81*z=158+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_158 (z/3) included inv positive live unpriced below
  · have eqn : 77+81*z=239+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_239 (z/3) included inv positive live unpriced below

theorem node27_23 (z : ℕ) : CoveredAt (23+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 23+27*z=23+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_23 (z/3) included inv positive live unpriced below
  · have eqn : 23+27*z=50+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_50 (z/3) included inv positive live unpriced below
  · have eqn : 23+27*z=77+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_77 (z/3) included inv positive live unpriced below

theorem node9_5 (z : ℕ) : CoveredAt (5+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 5+9*z=5+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_5 (z/3) included inv positive live unpriced below
  · have eqn : 5+9*z=14+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_14 (z/3) included inv positive live unpriced below
  · have eqn : 5+9*z=23+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_23 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
