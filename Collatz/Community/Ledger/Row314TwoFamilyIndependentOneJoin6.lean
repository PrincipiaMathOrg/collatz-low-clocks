import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage000
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage001
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage005
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage006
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
theorem node243_6 (z : ℕ) : CoveredAt (6+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 6+243*z=6+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_6 (z/3) included inv positive live unpriced below
  · have eqn : 6+243*z=249+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_249 (z/3) included inv positive live unpriced below
  · have eqn : 6+243*z=492+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_492 (z/3) included inv positive live unpriced below

theorem node243_87 (z : ℕ) : CoveredAt (87+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 87+243*z=87+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_87 (z/3) included inv positive live unpriced below
  · have eqn : 87+243*z=330+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_330 (z/3) included inv positive live unpriced below
  · have eqn : 87+243*z=573+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_573 (z/3) included inv positive live unpriced below

theorem node81_6 (z : ℕ) : CoveredAt (6+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 6+81*z=6+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_6 (z/3) included inv positive live unpriced below
  · have eqn : 6+81*z=87+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_87 (z/3) included inv positive live unpriced below
  · have eqn : 6+81*z=168+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_168 (z/3) included inv positive live unpriced below

theorem node243_33 (z : ℕ) : CoveredAt (33+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 33+243*z=33+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_33 (z/3) included inv positive live unpriced below
  · have eqn : 33+243*z=276+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_276 (z/3) included inv positive live unpriced below
  · have eqn : 33+243*z=519+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_519 (z/3) included inv positive live unpriced below

theorem node243_195 (z : ℕ) : CoveredAt (195+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 195+243*z=195+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_195 (z/3) included inv positive live unpriced below
  · have eqn : 195+243*z=438+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_438 (z/3) included inv positive live unpriced below
  · have eqn : 195+243*z=681+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_681 (z/3) included inv positive live unpriced below

theorem node81_33 (z : ℕ) : CoveredAt (33+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 33+81*z=33+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_33 (z/3) included inv positive live unpriced below
  · have eqn : 33+81*z=114+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_114 (z/3) included inv positive live unpriced below
  · have eqn : 33+81*z=195+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_195 (z/3) included inv positive live unpriced below

theorem node243_60 (z : ℕ) : CoveredAt (60+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 60+243*z=60+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_60 (z/3) included inv positive live unpriced below
  · have eqn : 60+243*z=303+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_303 (z/3) included inv positive live unpriced below
  · have eqn : 60+243*z=546+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_546 (z/3) included inv positive live unpriced below

theorem node243_141 (z : ℕ) : CoveredAt (141+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 141+243*z=141+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_141 (z/3) included inv positive live unpriced below
  · have eqn : 141+243*z=384+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_384 (z/3) included inv positive live unpriced below
  · have eqn : 141+243*z=627+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_627 (z/3) included inv positive live unpriced below

theorem node243_222 (z : ℕ) : CoveredAt (222+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 222+243*z=222+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_222 (z/3) included inv positive live unpriced below
  · have eqn : 222+243*z=465+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_465 (z/3) included inv positive live unpriced below
  · have eqn : 222+243*z=708+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_708 (z/3) included inv positive live unpriced below

theorem node81_60 (z : ℕ) : CoveredAt (60+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 60+81*z=60+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_60 (z/3) included inv positive live unpriced below
  · have eqn : 60+81*z=141+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_141 (z/3) included inv positive live unpriced below
  · have eqn : 60+81*z=222+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_222 (z/3) included inv positive live unpriced below

theorem node27_6 (z : ℕ) : CoveredAt (6+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 6+27*z=6+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_6 (z/3) included inv positive live unpriced below
  · have eqn : 6+27*z=33+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_33 (z/3) included inv positive live unpriced below
  · have eqn : 6+27*z=60+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_60 (z/3) included inv positive live unpriced below

theorem node243_96 (z : ℕ) : CoveredAt (96+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 96+243*z=96+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_96 (z/3) included inv positive live unpriced below
  · have eqn : 96+243*z=339+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_339 (z/3) included inv positive live unpriced below
  · have eqn : 96+243*z=582+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_582 (z/3) included inv positive live unpriced below

theorem node243_177 (z : ℕ) : CoveredAt (177+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 177+243*z=177+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_177 (z/3) included inv positive live unpriced below
  · have eqn : 177+243*z=420+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_420 (z/3) included inv positive live unpriced below
  · have eqn : 177+243*z=663+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_663 (z/3) included inv positive live unpriced below

theorem node81_15 (z : ℕ) : CoveredAt (15+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 15+81*z=15+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_15 (z/3) included inv positive live unpriced below
  · have eqn : 15+81*z=96+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_96 (z/3) included inv positive live unpriced below
  · have eqn : 15+81*z=177+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_177 (z/3) included inv positive live unpriced below

theorem node243_42 (z : ℕ) : CoveredAt (42+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 42+243*z=42+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_42 (z/3) included inv positive live unpriced below
  · have eqn : 42+243*z=285+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_285 (z/3) included inv positive live unpriced below
  · have eqn : 42+243*z=528+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_528 (z/3) included inv positive live unpriced below

theorem node243_123 (z : ℕ) : CoveredAt (123+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 123+243*z=123+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_123 (z/3) included inv positive live unpriced below
  · have eqn : 123+243*z=366+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_366 (z/3) included inv positive live unpriced below
  · have eqn : 123+243*z=609+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_609 (z/3) included inv positive live unpriced below

theorem node81_42 (z : ℕ) : CoveredAt (42+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 42+81*z=42+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_42 (z/3) included inv positive live unpriced below
  · have eqn : 42+81*z=123+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_123 (z/3) included inv positive live unpriced below
  · have eqn : 42+81*z=204+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_204 (z/3) included inv positive live unpriced below

theorem node243_69 (z : ℕ) : CoveredAt (69+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 69+243*z=69+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_69 (z/3) included inv positive live unpriced below
  · have eqn : 69+243*z=312+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_312 (z/3) included inv positive live unpriced below
  · have eqn : 69+243*z=555+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_555 (z/3) included inv positive live unpriced below

theorem node243_150 (z : ℕ) : CoveredAt (150+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 150+243*z=150+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_150 (z/3) included inv positive live unpriced below
  · have eqn : 150+243*z=393+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_393 (z/3) included inv positive live unpriced below
  · have eqn : 150+243*z=636+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_636 (z/3) included inv positive live unpriced below

theorem node243_231 (z : ℕ) : CoveredAt (231+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 231+243*z=231+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_231 (z/3) included inv positive live unpriced below
  · have eqn : 231+243*z=474+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_474 (z/3) included inv positive live unpriced below
  · have eqn : 231+243*z=717+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_717 (z/3) included inv positive live unpriced below

theorem node81_69 (z : ℕ) : CoveredAt (69+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 69+81*z=69+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_69 (z/3) included inv positive live unpriced below
  · have eqn : 69+81*z=150+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_150 (z/3) included inv positive live unpriced below
  · have eqn : 69+81*z=231+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_231 (z/3) included inv positive live unpriced below

theorem node27_15 (z : ℕ) : CoveredAt (15+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 15+27*z=15+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_15 (z/3) included inv positive live unpriced below
  · have eqn : 15+27*z=42+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_42 (z/3) included inv positive live unpriced below
  · have eqn : 15+27*z=69+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_69 (z/3) included inv positive live unpriced below

theorem node243_51 (z : ℕ) : CoveredAt (51+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 51+243*z=51+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_51 (z/3) included inv positive live unpriced below
  · have eqn : 51+243*z=294+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_294 (z/3) included inv positive live unpriced below
  · have eqn : 51+243*z=537+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_537 (z/3) included inv positive live unpriced below

theorem node243_132 (z : ℕ) : CoveredAt (132+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 132+243*z=132+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_132 (z/3) included inv positive live unpriced below
  · have eqn : 132+243*z=375+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_375 (z/3) included inv positive live unpriced below
  · have eqn : 132+243*z=618+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_618 (z/3) included inv positive live unpriced below

theorem node243_213 (z : ℕ) : CoveredAt (213+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 213+243*z=213+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_213 (z/3) included inv positive live unpriced below
  · have eqn : 213+243*z=456+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_456 (z/3) included inv positive live unpriced below
  · have eqn : 213+243*z=699+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_699 (z/3) included inv positive live unpriced below

theorem node81_51 (z : ℕ) : CoveredAt (51+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 51+81*z=51+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_51 (z/3) included inv positive live unpriced below
  · have eqn : 51+81*z=132+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_132 (z/3) included inv positive live unpriced below
  · have eqn : 51+81*z=213+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_213 (z/3) included inv positive live unpriced below

theorem node243_159 (z : ℕ) : CoveredAt (159+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 159+243*z=159+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_159 (z/3) included inv positive live unpriced below
  · have eqn : 159+243*z=402+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_402 (z/3) included inv positive live unpriced below
  · have eqn : 159+243*z=645+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_645 (z/3) included inv positive live unpriced below

theorem node243_240 (z : ℕ) : CoveredAt (240+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 240+243*z=240+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_240 (z/3) included inv positive live unpriced below
  · have eqn : 240+243*z=483+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_483 (z/3) included inv positive live unpriced below
  · have eqn : 240+243*z=726+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_726 (z/3) included inv positive live unpriced below

theorem node81_78 (z : ℕ) : CoveredAt (78+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 78+81*z=78+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_78 (z/3) included inv positive live unpriced below
  · have eqn : 78+81*z=159+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_159 (z/3) included inv positive live unpriced below
  · have eqn : 78+81*z=240+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_240 (z/3) included inv positive live unpriced below

theorem node27_24 (z : ℕ) : CoveredAt (24+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 24+27*z=24+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray81_24 (z/3) included inv positive live unpriced below
  · have eqn : 24+27*z=51+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_51 (z/3) included inv positive live unpriced below
  · have eqn : 24+27*z=78+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_78 (z/3) included inv positive live unpriced below

theorem node9_6 (z : ℕ) : CoveredAt (6+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 6+9*z=6+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_6 (z/3) included inv positive live unpriced below
  · have eqn : 6+9*z=15+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_15 (z/3) included inv positive live unpriced below
  · have eqn : 6+9*z=24+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_24 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
