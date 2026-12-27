import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage001
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage002
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage008
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage009
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage010
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage014
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage016
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage017
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage018
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage019
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage020
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage021
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage022
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage023

namespace CollatzConjecture.Row314TwoFamilyIndependentOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem node243_7 (z : ℕ) : CoveredAt (7+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 7+243*z=7+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_7 (z/3) included inv positive live unpriced below
  · have eqn : 7+243*z=250+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_250 (z/3) included inv positive live unpriced below
  · have eqn : 7+243*z=493+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_493 (z/3) included inv positive live unpriced below

theorem node243_88 (z : ℕ) : CoveredAt (88+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 88+243*z=88+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_88 (z/3) included inv positive live unpriced below
  · have eqn : 88+243*z=331+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_331 (z/3) included inv positive live unpriced below
  · have eqn : 88+243*z=574+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_574 (z/3) included inv positive live unpriced below

theorem node243_169 (z : ℕ) : CoveredAt (169+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 169+243*z=169+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_169 (z/3) included inv positive live unpriced below
  · have eqn : 169+243*z=412+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_412 (z/3) included inv positive live unpriced below
  · have eqn : 169+243*z=655+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_655 (z/3) included inv positive live unpriced below

theorem node81_7 (z : ℕ) : CoveredAt (7+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 7+81*z=7+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_7 (z/3) included inv positive live unpriced below
  · have eqn : 7+81*z=88+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_88 (z/3) included inv positive live unpriced below
  · have eqn : 7+81*z=169+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_169 (z/3) included inv positive live unpriced below

theorem node243_34 (z : ℕ) : CoveredAt (34+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 34+243*z=34+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_34 (z/3) included inv positive live unpriced below
  · have eqn : 34+243*z=277+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_277 (z/3) included inv positive live unpriced below
  · have eqn : 34+243*z=520+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_520 (z/3) included inv positive live unpriced below

theorem node243_115 (z : ℕ) : CoveredAt (115+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 115+243*z=115+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_115 (z/3) included inv positive live unpriced below
  · have eqn : 115+243*z=358+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_358 (z/3) included inv positive live unpriced below
  · have eqn : 115+243*z=601+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_601 (z/3) included inv positive live unpriced below

theorem node81_34 (z : ℕ) : CoveredAt (34+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 34+81*z=34+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_34 (z/3) included inv positive live unpriced below
  · have eqn : 34+81*z=115+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_115 (z/3) included inv positive live unpriced below
  · have eqn : 34+81*z=196+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_196 (z/3) included inv positive live unpriced below

theorem node243_223 (z : ℕ) : CoveredAt (223+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 223+243*z=223+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_223 (z/3) included inv positive live unpriced below
  · have eqn : 223+243*z=466+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_466 (z/3) included inv positive live unpriced below
  · have eqn : 223+243*z=709+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_709 (z/3) included inv positive live unpriced below

theorem node81_61 (z : ℕ) : CoveredAt (61+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 61+81*z=61+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_61 (z/3) included inv positive live unpriced below
  · have eqn : 61+81*z=142+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_142 (z/3) included inv positive live unpriced below
  · have eqn : 61+81*z=223+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_223 (z/3) included inv positive live unpriced below

theorem node27_7 (z : ℕ) : CoveredAt (7+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 7+27*z=7+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_7 (z/3) included inv positive live unpriced below
  · have eqn : 7+27*z=34+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_34 (z/3) included inv positive live unpriced below
  · have eqn : 7+27*z=61+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_61 (z/3) included inv positive live unpriced below

theorem node243_16 (z : ℕ) : CoveredAt (16+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 16+243*z=16+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_16 (z/3) included inv positive live unpriced below
  · have eqn : 16+243*z=259+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_259 (z/3) included inv positive live unpriced below
  · have eqn : 16+243*z=502+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_502 (z/3) included inv positive live unpriced below

theorem node729_97 (z : ℕ) : CoveredAt (97+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 97+729*z=97+2187*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray2187_97 (z/3) included inv positive live unpriced below
  · have eqn : 97+729*z=826+2187*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray2187_826 (z/3) included inv positive live unpriced below
  · have eqn : 97+729*z=1555+2187*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray2187_1555 (z/3) included inv positive live unpriced below

theorem node243_97 (z : ℕ) : CoveredAt (97+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 97+243*z=97+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node729_97 (z/3) included inv positive live unpriced below
  · have eqn : 97+243*z=340+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_340 (z/3) included inv positive live unpriced below
  · have eqn : 97+243*z=583+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_583 (z/3) included inv positive live unpriced below

theorem node243_178 (z : ℕ) : CoveredAt (178+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 178+243*z=178+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_178 (z/3) included inv positive live unpriced below
  · have eqn : 178+243*z=421+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_421 (z/3) included inv positive live unpriced below
  · have eqn : 178+243*z=664+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_664 (z/3) included inv positive live unpriced below

theorem node81_16 (z : ℕ) : CoveredAt (16+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 16+81*z=16+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_16 (z/3) included inv positive live unpriced below
  · have eqn : 16+81*z=97+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_97 (z/3) included inv positive live unpriced below
  · have eqn : 16+81*z=178+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_178 (z/3) included inv positive live unpriced below

theorem node243_43 (z : ℕ) : CoveredAt (43+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 43+243*z=43+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_43 (z/3) included inv positive live unpriced below
  · have eqn : 43+243*z=286+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_286 (z/3) included inv positive live unpriced below
  · have eqn : 43+243*z=529+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_529 (z/3) included inv positive live unpriced below

theorem node243_205 (z : ℕ) : CoveredAt (205+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 205+243*z=205+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_205 (z/3) included inv positive live unpriced below
  · have eqn : 205+243*z=448+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_448 (z/3) included inv positive live unpriced below
  · have eqn : 205+243*z=691+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_691 (z/3) included inv positive live unpriced below

theorem node81_43 (z : ℕ) : CoveredAt (43+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 43+81*z=43+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_43 (z/3) included inv positive live unpriced below
  · have eqn : 43+81*z=124+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_124 (z/3) included inv positive live unpriced below
  · have eqn : 43+81*z=205+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_205 (z/3) included inv positive live unpriced below

theorem node243_70 (z : ℕ) : CoveredAt (70+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 70+243*z=70+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_70 (z/3) included inv positive live unpriced below
  · have eqn : 70+243*z=313+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_313 (z/3) included inv positive live unpriced below
  · have eqn : 70+243*z=556+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_556 (z/3) included inv positive live unpriced below

theorem node243_232 (z : ℕ) : CoveredAt (232+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 232+243*z=232+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_232 (z/3) included inv positive live unpriced below
  · have eqn : 232+243*z=475+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_475 (z/3) included inv positive live unpriced below
  · have eqn : 232+243*z=718+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_718 (z/3) included inv positive live unpriced below

theorem node81_70 (z : ℕ) : CoveredAt (70+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 70+81*z=70+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_70 (z/3) included inv positive live unpriced below
  · have eqn : 70+81*z=151+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_151 (z/3) included inv positive live unpriced below
  · have eqn : 70+81*z=232+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_232 (z/3) included inv positive live unpriced below

theorem node27_16 (z : ℕ) : CoveredAt (16+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 16+27*z=16+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_16 (z/3) included inv positive live unpriced below
  · have eqn : 16+27*z=43+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_43 (z/3) included inv positive live unpriced below
  · have eqn : 16+27*z=70+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_70 (z/3) included inv positive live unpriced below

theorem node243_106 (z : ℕ) : CoveredAt (106+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 106+243*z=106+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_106 (z/3) included inv positive live unpriced below
  · have eqn : 106+243*z=349+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_349 (z/3) included inv positive live unpriced below
  · have eqn : 106+243*z=592+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_592 (z/3) included inv positive live unpriced below

theorem node243_187 (z : ℕ) : CoveredAt (187+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 187+243*z=187+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_187 (z/3) included inv positive live unpriced below
  · have eqn : 187+243*z=430+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_430 (z/3) included inv positive live unpriced below
  · have eqn : 187+243*z=673+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_673 (z/3) included inv positive live unpriced below

theorem node81_25 (z : ℕ) : CoveredAt (25+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 25+81*z=25+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_25 (z/3) included inv positive live unpriced below
  · have eqn : 25+81*z=106+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_106 (z/3) included inv positive live unpriced below
  · have eqn : 25+81*z=187+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_187 (z/3) included inv positive live unpriced below

theorem node243_52 (z : ℕ) : CoveredAt (52+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 52+243*z=52+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_52 (z/3) included inv positive live unpriced below
  · have eqn : 52+243*z=295+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_295 (z/3) included inv positive live unpriced below
  · have eqn : 52+243*z=538+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_538 (z/3) included inv positive live unpriced below

theorem node243_133 (z : ℕ) : CoveredAt (133+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 133+243*z=133+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_133 (z/3) included inv positive live unpriced below
  · have eqn : 133+243*z=376+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_376 (z/3) included inv positive live unpriced below
  · have eqn : 133+243*z=619+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_619 (z/3) included inv positive live unpriced below

theorem node243_214 (z : ℕ) : CoveredAt (214+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 214+243*z=214+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_214 (z/3) included inv positive live unpriced below
  · have eqn : 214+243*z=457+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_457 (z/3) included inv positive live unpriced below
  · have eqn : 214+243*z=700+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_700 (z/3) included inv positive live unpriced below

theorem node81_52 (z : ℕ) : CoveredAt (52+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 52+81*z=52+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_52 (z/3) included inv positive live unpriced below
  · have eqn : 52+81*z=133+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_133 (z/3) included inv positive live unpriced below
  · have eqn : 52+81*z=214+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_214 (z/3) included inv positive live unpriced below

theorem node243_79 (z : ℕ) : CoveredAt (79+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 79+243*z=79+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_79 (z/3) included inv positive live unpriced below
  · have eqn : 79+243*z=322+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_322 (z/3) included inv positive live unpriced below
  · have eqn : 79+243*z=565+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_565 (z/3) included inv positive live unpriced below

theorem node243_241 (z : ℕ) : CoveredAt (241+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 241+243*z=241+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_241 (z/3) included inv positive live unpriced below
  · have eqn : 241+243*z=484+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_484 (z/3) included inv positive live unpriced below
  · have eqn : 241+243*z=727+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_727 (z/3) included inv positive live unpriced below

theorem node81_79 (z : ℕ) : CoveredAt (79+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 79+81*z=79+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_79 (z/3) included inv positive live unpriced below
  · have eqn : 79+81*z=160+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_160 (z/3) included inv positive live unpriced below
  · have eqn : 79+81*z=241+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_241 (z/3) included inv positive live unpriced below

theorem node27_25 (z : ℕ) : CoveredAt (25+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 25+27*z=25+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_25 (z/3) included inv positive live unpriced below
  · have eqn : 25+27*z=52+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_52 (z/3) included inv positive live unpriced below
  · have eqn : 25+27*z=79+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_79 (z/3) included inv positive live unpriced below

theorem node9_7 (z : ℕ) : CoveredAt (7+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 7+9*z=7+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_7 (z/3) included inv positive live unpriced below
  · have eqn : 7+9*z=16+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_16 (z/3) included inv positive live unpriced below
  · have eqn : 7+9*z=25+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_25 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
