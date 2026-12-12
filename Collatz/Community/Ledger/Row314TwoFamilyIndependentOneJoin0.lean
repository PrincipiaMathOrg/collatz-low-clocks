import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage000
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage003
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage004
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage014
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage015
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage016
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage017
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage018
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage020
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage022

namespace CollatzConjecture.Row314TwoFamilyIndependentOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem node243_162 (z : ℕ) : CoveredAt (162+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 162+243*z=162+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_162 (z/3) included inv positive live unpriced below
  · have eqn : 162+243*z=405+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_405 (z/3) included inv positive live unpriced below
  · have eqn : 162+243*z=648+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_648 (z/3) included inv positive live unpriced below

theorem node81_0 (z : ℕ) : CoveredAt (0+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+81*z=0+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+81*z=81+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_81 (z/3) included inv positive live unpriced below
  · have eqn : 0+81*z=162+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_162 (z/3) included inv positive live unpriced below

theorem node243_27 (z : ℕ) : CoveredAt (27+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 27+243*z=27+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_27 (z/3) included inv positive live unpriced below
  · have eqn : 27+243*z=270+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_270 (z/3) included inv positive live unpriced below
  · have eqn : 27+243*z=513+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_513 (z/3) included inv positive live unpriced below

theorem node243_108 (z : ℕ) : CoveredAt (108+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 108+243*z=108+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_108 (z/3) included inv positive live unpriced below
  · have eqn : 108+243*z=351+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_351 (z/3) included inv positive live unpriced below
  · have eqn : 108+243*z=594+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_594 (z/3) included inv positive live unpriced below

theorem node243_189 (z : ℕ) : CoveredAt (189+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 189+243*z=189+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_189 (z/3) included inv positive live unpriced below
  · have eqn : 189+243*z=432+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_432 (z/3) included inv positive live unpriced below
  · have eqn : 189+243*z=675+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_675 (z/3) included inv positive live unpriced below

theorem node81_27 (z : ℕ) : CoveredAt (27+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 27+81*z=27+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_27 (z/3) included inv positive live unpriced below
  · have eqn : 27+81*z=108+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_108 (z/3) included inv positive live unpriced below
  · have eqn : 27+81*z=189+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_189 (z/3) included inv positive live unpriced below

theorem node243_135 (z : ℕ) : CoveredAt (135+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 135+243*z=135+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_135 (z/3) included inv positive live unpriced below
  · have eqn : 135+243*z=378+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_378 (z/3) included inv positive live unpriced below
  · have eqn : 135+243*z=621+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_621 (z/3) included inv positive live unpriced below

theorem node243_216 (z : ℕ) : CoveredAt (216+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 216+243*z=216+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_216 (z/3) included inv positive live unpriced below
  · have eqn : 216+243*z=459+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_459 (z/3) included inv positive live unpriced below
  · have eqn : 216+243*z=702+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_702 (z/3) included inv positive live unpriced below

theorem node81_54 (z : ℕ) : CoveredAt (54+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 54+81*z=54+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_54 (z/3) included inv positive live unpriced below
  · have eqn : 54+81*z=135+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_135 (z/3) included inv positive live unpriced below
  · have eqn : 54+81*z=216+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_216 (z/3) included inv positive live unpriced below

theorem node27_0 (z : ℕ) : CoveredAt (0+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+27*z=0+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+27*z=27+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_27 (z/3) included inv positive live unpriced below
  · have eqn : 0+27*z=54+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_54 (z/3) included inv positive live unpriced below

theorem node243_9 (z : ℕ) : CoveredAt (9+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 9+243*z=9+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_9 (z/3) included inv positive live unpriced below
  · have eqn : 9+243*z=252+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_252 (z/3) included inv positive live unpriced below
  · have eqn : 9+243*z=495+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_495 (z/3) included inv positive live unpriced below

theorem node243_90 (z : ℕ) : CoveredAt (90+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 90+243*z=90+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_90 (z/3) included inv positive live unpriced below
  · have eqn : 90+243*z=333+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_333 (z/3) included inv positive live unpriced below
  · have eqn : 90+243*z=576+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_576 (z/3) included inv positive live unpriced below

theorem node243_171 (z : ℕ) : CoveredAt (171+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 171+243*z=171+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_171 (z/3) included inv positive live unpriced below
  · have eqn : 171+243*z=414+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_414 (z/3) included inv positive live unpriced below
  · have eqn : 171+243*z=657+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_657 (z/3) included inv positive live unpriced below

theorem node81_9 (z : ℕ) : CoveredAt (9+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 9+81*z=9+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_9 (z/3) included inv positive live unpriced below
  · have eqn : 9+81*z=90+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_90 (z/3) included inv positive live unpriced below
  · have eqn : 9+81*z=171+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_171 (z/3) included inv positive live unpriced below

theorem node243_36 (z : ℕ) : CoveredAt (36+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 36+243*z=36+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_36 (z/3) included inv positive live unpriced below
  · have eqn : 36+243*z=279+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_279 (z/3) included inv positive live unpriced below
  · have eqn : 36+243*z=522+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_522 (z/3) included inv positive live unpriced below

theorem node243_198 (z : ℕ) : CoveredAt (198+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 198+243*z=198+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_198 (z/3) included inv positive live unpriced below
  · have eqn : 198+243*z=441+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_441 (z/3) included inv positive live unpriced below
  · have eqn : 198+243*z=684+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_684 (z/3) included inv positive live unpriced below

theorem node81_36 (z : ℕ) : CoveredAt (36+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 36+81*z=36+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_36 (z/3) included inv positive live unpriced below
  · have eqn : 36+81*z=117+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_117 (z/3) included inv positive live unpriced below
  · have eqn : 36+81*z=198+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_198 (z/3) included inv positive live unpriced below

theorem node243_63 (z : ℕ) : CoveredAt (63+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 63+243*z=63+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_63 (z/3) included inv positive live unpriced below
  · have eqn : 63+243*z=306+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_306 (z/3) included inv positive live unpriced below
  · have eqn : 63+243*z=549+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_549 (z/3) included inv positive live unpriced below

theorem node243_144 (z : ℕ) : CoveredAt (144+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 144+243*z=144+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_144 (z/3) included inv positive live unpriced below
  · have eqn : 144+243*z=387+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_387 (z/3) included inv positive live unpriced below
  · have eqn : 144+243*z=630+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_630 (z/3) included inv positive live unpriced below

theorem node81_63 (z : ℕ) : CoveredAt (63+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 63+81*z=63+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_63 (z/3) included inv positive live unpriced below
  · have eqn : 63+81*z=144+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_144 (z/3) included inv positive live unpriced below
  · have eqn : 63+81*z=225+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_225 (z/3) included inv positive live unpriced below

theorem node27_9 (z : ℕ) : CoveredAt (9+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 9+27*z=9+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_9 (z/3) included inv positive live unpriced below
  · have eqn : 9+27*z=36+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_36 (z/3) included inv positive live unpriced below
  · have eqn : 9+27*z=63+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_63 (z/3) included inv positive live unpriced below

theorem node243_180 (z : ℕ) : CoveredAt (180+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 180+243*z=180+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_180 (z/3) included inv positive live unpriced below
  · have eqn : 180+243*z=423+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_423 (z/3) included inv positive live unpriced below
  · have eqn : 180+243*z=666+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_666 (z/3) included inv positive live unpriced below

theorem node81_18 (z : ℕ) : CoveredAt (18+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 18+81*z=18+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_18 (z/3) included inv positive live unpriced below
  · have eqn : 18+81*z=99+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_99 (z/3) included inv positive live unpriced below
  · have eqn : 18+81*z=180+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_180 (z/3) included inv positive live unpriced below

theorem node243_45 (z : ℕ) : CoveredAt (45+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 45+243*z=45+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_45 (z/3) included inv positive live unpriced below
  · have eqn : 45+243*z=288+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_288 (z/3) included inv positive live unpriced below
  · have eqn : 45+243*z=531+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_531 (z/3) included inv positive live unpriced below

theorem node243_207 (z : ℕ) : CoveredAt (207+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 207+243*z=207+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_207 (z/3) included inv positive live unpriced below
  · have eqn : 207+243*z=450+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_450 (z/3) included inv positive live unpriced below
  · have eqn : 207+243*z=693+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_693 (z/3) included inv positive live unpriced below

theorem node81_45 (z : ℕ) : CoveredAt (45+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 45+81*z=45+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_45 (z/3) included inv positive live unpriced below
  · have eqn : 45+81*z=126+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_126 (z/3) included inv positive live unpriced below
  · have eqn : 45+81*z=207+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_207 (z/3) included inv positive live unpriced below

theorem node243_72 (z : ℕ) : CoveredAt (72+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 72+243*z=72+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_72 (z/3) included inv positive live unpriced below
  · have eqn : 72+243*z=315+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_315 (z/3) included inv positive live unpriced below
  · have eqn : 72+243*z=558+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_558 (z/3) included inv positive live unpriced below

theorem node243_153 (z : ℕ) : CoveredAt (153+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 153+243*z=153+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_153 (z/3) included inv positive live unpriced below
  · have eqn : 153+243*z=396+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_396 (z/3) included inv positive live unpriced below
  · have eqn : 153+243*z=639+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_639 (z/3) included inv positive live unpriced below

theorem node81_72 (z : ℕ) : CoveredAt (72+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 72+81*z=72+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_72 (z/3) included inv positive live unpriced below
  · have eqn : 72+81*z=153+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_153 (z/3) included inv positive live unpriced below
  · have eqn : 72+81*z=234+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_234 (z/3) included inv positive live unpriced below

theorem node27_18 (z : ℕ) : CoveredAt (18+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 18+27*z=18+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_18 (z/3) included inv positive live unpriced below
  · have eqn : 18+27*z=45+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_45 (z/3) included inv positive live unpriced below
  · have eqn : 18+27*z=72+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_72 (z/3) included inv positive live unpriced below

theorem node9_0 (z : ℕ) : CoveredAt (0+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+9*z=0+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+9*z=9+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_9 (z/3) included inv positive live unpriced below
  · have eqn : 0+9*z=18+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_18 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
