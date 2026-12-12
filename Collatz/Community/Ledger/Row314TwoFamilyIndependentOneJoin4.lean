import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage001
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage008
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage014
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage015
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage016
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage017
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage018
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage020
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage021

namespace CollatzConjecture.Row314TwoFamilyIndependentOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem node81_4 (z : ℕ) : CoveredAt (4+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 4+81*z=4+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_4 (z/3) included inv positive live unpriced below
  · have eqn : 4+81*z=85+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_85 (z/3) included inv positive live unpriced below
  · have eqn : 4+81*z=166+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_166 (z/3) included inv positive live unpriced below

theorem node243_112 (z : ℕ) : CoveredAt (112+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 112+243*z=112+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_112 (z/3) included inv positive live unpriced below
  · have eqn : 112+243*z=355+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_355 (z/3) included inv positive live unpriced below
  · have eqn : 112+243*z=598+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_598 (z/3) included inv positive live unpriced below

theorem node243_193 (z : ℕ) : CoveredAt (193+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 193+243*z=193+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_193 (z/3) included inv positive live unpriced below
  · have eqn : 193+243*z=436+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_436 (z/3) included inv positive live unpriced below
  · have eqn : 193+243*z=679+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_679 (z/3) included inv positive live unpriced below

theorem node81_31 (z : ℕ) : CoveredAt (31+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 31+81*z=31+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_31 (z/3) included inv positive live unpriced below
  · have eqn : 31+81*z=112+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_112 (z/3) included inv positive live unpriced below
  · have eqn : 31+81*z=193+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_193 (z/3) included inv positive live unpriced below

theorem node243_58 (z : ℕ) : CoveredAt (58+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 58+243*z=58+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_58 (z/3) included inv positive live unpriced below
  · have eqn : 58+243*z=301+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_301 (z/3) included inv positive live unpriced below
  · have eqn : 58+243*z=544+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_544 (z/3) included inv positive live unpriced below

theorem node243_139 (z : ℕ) : CoveredAt (139+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 139+243*z=139+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_139 (z/3) included inv positive live unpriced below
  · have eqn : 139+243*z=382+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_382 (z/3) included inv positive live unpriced below
  · have eqn : 139+243*z=625+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_625 (z/3) included inv positive live unpriced below

theorem node243_220 (z : ℕ) : CoveredAt (220+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 220+243*z=220+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_220 (z/3) included inv positive live unpriced below
  · have eqn : 220+243*z=463+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_463 (z/3) included inv positive live unpriced below
  · have eqn : 220+243*z=706+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_706 (z/3) included inv positive live unpriced below

theorem node81_58 (z : ℕ) : CoveredAt (58+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 58+81*z=58+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_58 (z/3) included inv positive live unpriced below
  · have eqn : 58+81*z=139+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_139 (z/3) included inv positive live unpriced below
  · have eqn : 58+81*z=220+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_220 (z/3) included inv positive live unpriced below

theorem node27_4 (z : ℕ) : CoveredAt (4+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 4+27*z=4+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_4 (z/3) included inv positive live unpriced below
  · have eqn : 4+27*z=31+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_31 (z/3) included inv positive live unpriced below
  · have eqn : 4+27*z=58+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_58 (z/3) included inv positive live unpriced below

theorem node243_13 (z : ℕ) : CoveredAt (13+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 13+243*z=13+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_13 (z/3) included inv positive live unpriced below
  · have eqn : 13+243*z=256+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_256 (z/3) included inv positive live unpriced below
  · have eqn : 13+243*z=499+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_499 (z/3) included inv positive live unpriced below

theorem node243_94 (z : ℕ) : CoveredAt (94+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 94+243*z=94+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_94 (z/3) included inv positive live unpriced below
  · have eqn : 94+243*z=337+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_337 (z/3) included inv positive live unpriced below
  · have eqn : 94+243*z=580+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_580 (z/3) included inv positive live unpriced below

theorem node243_175 (z : ℕ) : CoveredAt (175+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 175+243*z=175+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_175 (z/3) included inv positive live unpriced below
  · have eqn : 175+243*z=418+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_418 (z/3) included inv positive live unpriced below
  · have eqn : 175+243*z=661+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_661 (z/3) included inv positive live unpriced below

theorem node81_13 (z : ℕ) : CoveredAt (13+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 13+81*z=13+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_13 (z/3) included inv positive live unpriced below
  · have eqn : 13+81*z=94+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_94 (z/3) included inv positive live unpriced below
  · have eqn : 13+81*z=175+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_175 (z/3) included inv positive live unpriced below

theorem node243_40 (z : ℕ) : CoveredAt (40+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 40+243*z=40+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_40 (z/3) included inv positive live unpriced below
  · have eqn : 40+243*z=283+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_283 (z/3) included inv positive live unpriced below
  · have eqn : 40+243*z=526+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_526 (z/3) included inv positive live unpriced below

theorem node243_121 (z : ℕ) : CoveredAt (121+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 121+243*z=121+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_121 (z/3) included inv positive live unpriced below
  · have eqn : 121+243*z=364+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_364 (z/3) included inv positive live unpriced below
  · have eqn : 121+243*z=607+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_607 (z/3) included inv positive live unpriced below

theorem node81_40 (z : ℕ) : CoveredAt (40+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 40+81*z=40+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_40 (z/3) included inv positive live unpriced below
  · have eqn : 40+81*z=121+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_121 (z/3) included inv positive live unpriced below
  · have eqn : 40+81*z=202+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_202 (z/3) included inv positive live unpriced below

theorem node81_67 (z : ℕ) : CoveredAt (67+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 67+81*z=67+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_67 (z/3) included inv positive live unpriced below
  · have eqn : 67+81*z=148+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_148 (z/3) included inv positive live unpriced below
  · have eqn : 67+81*z=229+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_229 (z/3) included inv positive live unpriced below

theorem node27_13 (z : ℕ) : CoveredAt (13+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 13+27*z=13+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_13 (z/3) included inv positive live unpriced below
  · have eqn : 13+27*z=40+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_40 (z/3) included inv positive live unpriced below
  · have eqn : 13+27*z=67+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_67 (z/3) included inv positive live unpriced below

theorem node243_22 (z : ℕ) : CoveredAt (22+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 22+243*z=22+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_22 (z/3) included inv positive live unpriced below
  · have eqn : 22+243*z=265+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_265 (z/3) included inv positive live unpriced below
  · have eqn : 22+243*z=508+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_508 (z/3) included inv positive live unpriced below

theorem node243_184 (z : ℕ) : CoveredAt (184+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 184+243*z=184+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_184 (z/3) included inv positive live unpriced below
  · have eqn : 184+243*z=427+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_427 (z/3) included inv positive live unpriced below
  · have eqn : 184+243*z=670+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_670 (z/3) included inv positive live unpriced below

theorem node81_22 (z : ℕ) : CoveredAt (22+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 22+81*z=22+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_22 (z/3) included inv positive live unpriced below
  · have eqn : 22+81*z=103+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_103 (z/3) included inv positive live unpriced below
  · have eqn : 22+81*z=184+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_184 (z/3) included inv positive live unpriced below

theorem node243_49 (z : ℕ) : CoveredAt (49+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 49+243*z=49+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_49 (z/3) included inv positive live unpriced below
  · have eqn : 49+243*z=292+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_292 (z/3) included inv positive live unpriced below
  · have eqn : 49+243*z=535+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_535 (z/3) included inv positive live unpriced below

theorem node81_49 (z : ℕ) : CoveredAt (49+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 49+81*z=49+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_49 (z/3) included inv positive live unpriced below
  · have eqn : 49+81*z=130+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_130 (z/3) included inv positive live unpriced below
  · have eqn : 49+81*z=211+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_211 (z/3) included inv positive live unpriced below

theorem node243_76 (z : ℕ) : CoveredAt (76+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 76+243*z=76+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_76 (z/3) included inv positive live unpriced below
  · have eqn : 76+243*z=319+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_319 (z/3) included inv positive live unpriced below
  · have eqn : 76+243*z=562+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_562 (z/3) included inv positive live unpriced below

theorem node81_76 (z : ℕ) : CoveredAt (76+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 76+81*z=76+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_76 (z/3) included inv positive live unpriced below
  · have eqn : 76+81*z=157+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_157 (z/3) included inv positive live unpriced below
  · have eqn : 76+81*z=238+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_238 (z/3) included inv positive live unpriced below

theorem node27_22 (z : ℕ) : CoveredAt (22+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 22+27*z=22+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_22 (z/3) included inv positive live unpriced below
  · have eqn : 22+27*z=49+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_49 (z/3) included inv positive live unpriced below
  · have eqn : 22+27*z=76+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_76 (z/3) included inv positive live unpriced below

theorem node9_4 (z : ℕ) : CoveredAt (4+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 4+9*z=4+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_4 (z/3) included inv positive live unpriced below
  · have eqn : 4+9*z=13+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_13 (z/3) included inv positive live unpriced below
  · have eqn : 4+9*z=22+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_22 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
