import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage000
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage002
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage003
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage012
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage013
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage014
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage015
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage017
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage019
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
theorem node243_89 (z : ℕ) : CoveredAt (89+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 89+243*z=89+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_89 (z/3) included inv positive live unpriced below
  · have eqn : 89+243*z=332+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_332 (z/3) included inv positive live unpriced below
  · have eqn : 89+243*z=575+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_575 (z/3) included inv positive live unpriced below

theorem node81_8 (z : ℕ) : CoveredAt (8+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 8+81*z=8+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_8 (z/3) included inv positive live unpriced below
  · have eqn : 8+81*z=89+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_89 (z/3) included inv positive live unpriced below
  · have eqn : 8+81*z=170+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_170 (z/3) included inv positive live unpriced below

theorem node243_62 (z : ℕ) : CoveredAt (62+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 62+243*z=62+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_62 (z/3) included inv positive live unpriced below
  · have eqn : 62+243*z=305+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_305 (z/3) included inv positive live unpriced below
  · have eqn : 62+243*z=548+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_548 (z/3) included inv positive live unpriced below

theorem node243_143 (z : ℕ) : CoveredAt (143+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 143+243*z=143+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_143 (z/3) included inv positive live unpriced below
  · have eqn : 143+243*z=386+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_386 (z/3) included inv positive live unpriced below
  · have eqn : 143+243*z=629+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_629 (z/3) included inv positive live unpriced below

theorem node243_224 (z : ℕ) : CoveredAt (224+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 224+243*z=224+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_224 (z/3) included inv positive live unpriced below
  · have eqn : 224+243*z=467+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_467 (z/3) included inv positive live unpriced below
  · have eqn : 224+243*z=710+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_710 (z/3) included inv positive live unpriced below

theorem node81_62 (z : ℕ) : CoveredAt (62+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 62+81*z=62+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_62 (z/3) included inv positive live unpriced below
  · have eqn : 62+81*z=143+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_143 (z/3) included inv positive live unpriced below
  · have eqn : 62+81*z=224+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_224 (z/3) included inv positive live unpriced below

theorem node27_8 (z : ℕ) : CoveredAt (8+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 8+27*z=8+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_8 (z/3) included inv positive live unpriced below
  · have eqn : 8+27*z=35+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray81_35 (z/3) included inv positive live unpriced below
  · have eqn : 8+27*z=62+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_62 (z/3) included inv positive live unpriced below

theorem node243_17 (z : ℕ) : CoveredAt (17+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 17+243*z=17+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_17 (z/3) included inv positive live unpriced below
  · have eqn : 17+243*z=260+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_260 (z/3) included inv positive live unpriced below
  · have eqn : 17+243*z=503+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_503 (z/3) included inv positive live unpriced below

theorem node243_179 (z : ℕ) : CoveredAt (179+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 179+243*z=179+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_179 (z/3) included inv positive live unpriced below
  · have eqn : 179+243*z=422+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_422 (z/3) included inv positive live unpriced below
  · have eqn : 179+243*z=665+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_665 (z/3) included inv positive live unpriced below

theorem node81_17 (z : ℕ) : CoveredAt (17+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 17+81*z=17+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_17 (z/3) included inv positive live unpriced below
  · have eqn : 17+81*z=98+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_98 (z/3) included inv positive live unpriced below
  · have eqn : 17+81*z=179+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_179 (z/3) included inv positive live unpriced below

theorem node243_206 (z : ℕ) : CoveredAt (206+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 206+243*z=206+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_206 (z/3) included inv positive live unpriced below
  · have eqn : 206+243*z=449+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_449 (z/3) included inv positive live unpriced below
  · have eqn : 206+243*z=692+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_692 (z/3) included inv positive live unpriced below

theorem node81_44 (z : ℕ) : CoveredAt (44+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 44+81*z=44+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_44 (z/3) included inv positive live unpriced below
  · have eqn : 44+81*z=125+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_125 (z/3) included inv positive live unpriced below
  · have eqn : 44+81*z=206+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_206 (z/3) included inv positive live unpriced below

theorem node243_233 (z : ℕ) : CoveredAt (233+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 233+243*z=233+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_233 (z/3) included inv positive live unpriced below
  · have eqn : 233+243*z=476+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_476 (z/3) included inv positive live unpriced below
  · have eqn : 233+243*z=719+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_719 (z/3) included inv positive live unpriced below

theorem node81_71 (z : ℕ) : CoveredAt (71+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 71+81*z=71+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_71 (z/3) included inv positive live unpriced below
  · have eqn : 71+81*z=152+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_152 (z/3) included inv positive live unpriced below
  · have eqn : 71+81*z=233+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_233 (z/3) included inv positive live unpriced below

theorem node27_17 (z : ℕ) : CoveredAt (17+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 17+27*z=17+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_17 (z/3) included inv positive live unpriced below
  · have eqn : 17+27*z=44+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_44 (z/3) included inv positive live unpriced below
  · have eqn : 17+27*z=71+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_71 (z/3) included inv positive live unpriced below

theorem node243_26 (z : ℕ) : CoveredAt (26+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 26+243*z=26+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_26 (z/3) included inv positive live unpriced below
  · have eqn : 26+243*z=269+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_269 (z/3) included inv positive live unpriced below
  · have eqn : 26+243*z=512+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_512 (z/3) included inv positive live unpriced below

theorem node243_107 (z : ℕ) : CoveredAt (107+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 107+243*z=107+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_107 (z/3) included inv positive live unpriced below
  · have eqn : 107+243*z=350+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_350 (z/3) included inv positive live unpriced below
  · have eqn : 107+243*z=593+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_593 (z/3) included inv positive live unpriced below

theorem node81_26 (z : ℕ) : CoveredAt (26+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 26+81*z=26+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_26 (z/3) included inv positive live unpriced below
  · have eqn : 26+81*z=107+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_107 (z/3) included inv positive live unpriced below
  · have eqn : 26+81*z=188+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_188 (z/3) included inv positive live unpriced below

theorem node243_80 (z : ℕ) : CoveredAt (80+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 80+243*z=80+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_80 (z/3) included inv positive live unpriced below
  · have eqn : 80+243*z=323+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_323 (z/3) included inv positive live unpriced below
  · have eqn : 80+243*z=566+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_566 (z/3) included inv positive live unpriced below

theorem node243_242 (z : ℕ) : CoveredAt (242+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 242+243*z=242+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_242 (z/3) included inv positive live unpriced below
  · have eqn : 242+243*z=485+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_485 (z/3) included inv positive live unpriced below
  · have eqn : 242+243*z=728+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_728 (z/3) included inv positive live unpriced below

theorem node81_80 (z : ℕ) : CoveredAt (80+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 80+81*z=80+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_80 (z/3) included inv positive live unpriced below
  · have eqn : 80+81*z=161+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_161 (z/3) included inv positive live unpriced below
  · have eqn : 80+81*z=242+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_242 (z/3) included inv positive live unpriced below

theorem node27_26 (z : ℕ) : CoveredAt (26+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 26+27*z=26+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_26 (z/3) included inv positive live unpriced below
  · have eqn : 26+27*z=53+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray81_53 (z/3) included inv positive live unpriced below
  · have eqn : 26+27*z=80+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_80 (z/3) included inv positive live unpriced below

theorem node9_8 (z : ℕ) : CoveredAt (8+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 8+9*z=8+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_8 (z/3) included inv positive live unpriced below
  · have eqn : 8+9*z=17+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_17 (z/3) included inv positive live unpriced below
  · have eqn : 8+9*z=26+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_26 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
