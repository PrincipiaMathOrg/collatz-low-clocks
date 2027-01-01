import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage000
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage002
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage010
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage011
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage013
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOnePage014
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
theorem node243_2 (z : ℕ) : CoveredAt (2+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 2+243*z=2+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_2 (z/3) included inv positive live unpriced below
  · have eqn : 2+243*z=245+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_245 (z/3) included inv positive live unpriced below
  · have eqn : 2+243*z=488+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_488 (z/3) included inv positive live unpriced below

theorem node243_83 (z : ℕ) : CoveredAt (83+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 83+243*z=83+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_83 (z/3) included inv positive live unpriced below
  · have eqn : 83+243*z=326+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_326 (z/3) included inv positive live unpriced below
  · have eqn : 83+243*z=569+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_569 (z/3) included inv positive live unpriced below

theorem node81_2 (z : ℕ) : CoveredAt (2+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 2+81*z=2+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_2 (z/3) included inv positive live unpriced below
  · have eqn : 2+81*z=83+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_83 (z/3) included inv positive live unpriced below
  · have eqn : 2+81*z=164+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_164 (z/3) included inv positive live unpriced below

theorem node243_29 (z : ℕ) : CoveredAt (29+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 29+243*z=29+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_29 (z/3) included inv positive live unpriced below
  · have eqn : 29+243*z=272+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_272 (z/3) included inv positive live unpriced below
  · have eqn : 29+243*z=515+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_515 (z/3) included inv positive live unpriced below

theorem node243_191 (z : ℕ) : CoveredAt (191+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 191+243*z=191+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_191 (z/3) included inv positive live unpriced below
  · have eqn : 191+243*z=434+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_434 (z/3) included inv positive live unpriced below
  · have eqn : 191+243*z=677+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_677 (z/3) included inv positive live unpriced below

theorem node81_29 (z : ℕ) : CoveredAt (29+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 29+81*z=29+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_29 (z/3) included inv positive live unpriced below
  · have eqn : 29+81*z=110+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_110 (z/3) included inv positive live unpriced below
  · have eqn : 29+81*z=191+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_191 (z/3) included inv positive live unpriced below

theorem node243_56 (z : ℕ) : CoveredAt (56+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 56+243*z=56+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_56 (z/3) included inv positive live unpriced below
  · have eqn : 56+243*z=299+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_299 (z/3) included inv positive live unpriced below
  · have eqn : 56+243*z=542+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_542 (z/3) included inv positive live unpriced below

theorem node243_137 (z : ℕ) : CoveredAt (137+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 137+243*z=137+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_137 (z/3) included inv positive live unpriced below
  · have eqn : 137+243*z=380+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_380 (z/3) included inv positive live unpriced below
  · have eqn : 137+243*z=623+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_623 (z/3) included inv positive live unpriced below

theorem node81_56 (z : ℕ) : CoveredAt (56+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 56+81*z=56+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_56 (z/3) included inv positive live unpriced below
  · have eqn : 56+81*z=137+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_137 (z/3) included inv positive live unpriced below
  · have eqn : 56+81*z=218+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_218 (z/3) included inv positive live unpriced below

theorem node27_2 (z : ℕ) : CoveredAt (2+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 2+27*z=2+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_2 (z/3) included inv positive live unpriced below
  · have eqn : 2+27*z=29+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_29 (z/3) included inv positive live unpriced below
  · have eqn : 2+27*z=56+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_56 (z/3) included inv positive live unpriced below

theorem node243_11 (z : ℕ) : CoveredAt (11+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 11+243*z=11+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_11 (z/3) included inv positive live unpriced below
  · have eqn : 11+243*z=254+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_254 (z/3) included inv positive live unpriced below
  · have eqn : 11+243*z=497+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_497 (z/3) included inv positive live unpriced below

theorem node243_92 (z : ℕ) : CoveredAt (92+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 92+243*z=92+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_92 (z/3) included inv positive live unpriced below
  · have eqn : 92+243*z=335+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_335 (z/3) included inv positive live unpriced below
  · have eqn : 92+243*z=578+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_578 (z/3) included inv positive live unpriced below

theorem node243_173 (z : ℕ) : CoveredAt (173+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 173+243*z=173+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_173 (z/3) included inv positive live unpriced below
  · have eqn : 173+243*z=416+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_416 (z/3) included inv positive live unpriced below
  · have eqn : 173+243*z=659+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_659 (z/3) included inv positive live unpriced below

theorem node81_11 (z : ℕ) : CoveredAt (11+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 11+81*z=11+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_11 (z/3) included inv positive live unpriced below
  · have eqn : 11+81*z=92+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_92 (z/3) included inv positive live unpriced below
  · have eqn : 11+81*z=173+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_173 (z/3) included inv positive live unpriced below

theorem node243_38 (z : ℕ) : CoveredAt (38+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 38+243*z=38+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_38 (z/3) included inv positive live unpriced below
  · have eqn : 38+243*z=281+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_281 (z/3) included inv positive live unpriced below
  · have eqn : 38+243*z=524+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_524 (z/3) included inv positive live unpriced below

theorem node243_200 (z : ℕ) : CoveredAt (200+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 200+243*z=200+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_200 (z/3) included inv positive live unpriced below
  · have eqn : 200+243*z=443+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_443 (z/3) included inv positive live unpriced below
  · have eqn : 200+243*z=686+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_686 (z/3) included inv positive live unpriced below

theorem node81_38 (z : ℕ) : CoveredAt (38+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 38+81*z=38+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_38 (z/3) included inv positive live unpriced below
  · have eqn : 38+81*z=119+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_119 (z/3) included inv positive live unpriced below
  · have eqn : 38+81*z=200+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_200 (z/3) included inv positive live unpriced below

theorem node243_65 (z : ℕ) : CoveredAt (65+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 65+243*z=65+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_65 (z/3) included inv positive live unpriced below
  · have eqn : 65+243*z=308+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_308 (z/3) included inv positive live unpriced below
  · have eqn : 65+243*z=551+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_551 (z/3) included inv positive live unpriced below

theorem node243_146 (z : ℕ) : CoveredAt (146+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 146+243*z=146+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_146 (z/3) included inv positive live unpriced below
  · have eqn : 146+243*z=389+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_389 (z/3) included inv positive live unpriced below
  · have eqn : 146+243*z=632+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_632 (z/3) included inv positive live unpriced below

theorem node243_227 (z : ℕ) : CoveredAt (227+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 227+243*z=227+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_227 (z/3) included inv positive live unpriced below
  · have eqn : 227+243*z=470+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_470 (z/3) included inv positive live unpriced below
  · have eqn : 227+243*z=713+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_713 (z/3) included inv positive live unpriced below

theorem node81_65 (z : ℕ) : CoveredAt (65+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 65+81*z=65+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_65 (z/3) included inv positive live unpriced below
  · have eqn : 65+81*z=146+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_146 (z/3) included inv positive live unpriced below
  · have eqn : 65+81*z=227+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_227 (z/3) included inv positive live unpriced below

theorem node27_11 (z : ℕ) : CoveredAt (11+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 11+27*z=11+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_11 (z/3) included inv positive live unpriced below
  · have eqn : 11+27*z=38+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_38 (z/3) included inv positive live unpriced below
  · have eqn : 11+27*z=65+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_65 (z/3) included inv positive live unpriced below

theorem node243_128 (z : ℕ) : CoveredAt (128+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 128+243*z=128+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_128 (z/3) included inv positive live unpriced below
  · have eqn : 128+243*z=371+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_371 (z/3) included inv positive live unpriced below
  · have eqn : 128+243*z=614+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_614 (z/3) included inv positive live unpriced below

theorem node243_209 (z : ℕ) : CoveredAt (209+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 209+243*z=209+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_209 (z/3) included inv positive live unpriced below
  · have eqn : 209+243*z=452+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_452 (z/3) included inv positive live unpriced below
  · have eqn : 209+243*z=695+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_695 (z/3) included inv positive live unpriced below

theorem node81_47 (z : ℕ) : CoveredAt (47+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 47+81*z=47+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_47 (z/3) included inv positive live unpriced below
  · have eqn : 47+81*z=128+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_128 (z/3) included inv positive live unpriced below
  · have eqn : 47+81*z=209+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_209 (z/3) included inv positive live unpriced below

theorem node243_74 (z : ℕ) : CoveredAt (74+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 74+243*z=74+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_74 (z/3) included inv positive live unpriced below
  · have eqn : 74+243*z=317+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_317 (z/3) included inv positive live unpriced below
  · have eqn : 74+243*z=560+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_560 (z/3) included inv positive live unpriced below

theorem node243_155 (z : ℕ) : CoveredAt (155+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 155+243*z=155+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_155 (z/3) included inv positive live unpriced below
  · have eqn : 155+243*z=398+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_398 (z/3) included inv positive live unpriced below
  · have eqn : 155+243*z=641+729*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray729_641 (z/3) included inv positive live unpriced below

theorem node81_74 (z : ℕ) : CoveredAt (74+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 74+81*z=74+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_74 (z/3) included inv positive live unpriced below
  · have eqn : 74+81*z=155+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node243_155 (z/3) included inv positive live unpriced below
  · have eqn : 74+81*z=236+243*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray243_236 (z/3) included inv positive live unpriced below

theorem node27_20 (z : ℕ) : CoveredAt (20+27*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 20+27*z=20+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact ray81_20 (z/3) included inv positive live unpriced below
  · have eqn : 20+27*z=47+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_47 (z/3) included inv positive live unpriced below
  · have eqn : 20+27*z=74+81*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node81_74 (z/3) included inv positive live unpriced below

theorem node9_2 (z : ℕ) : CoveredAt (2+9*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 2+9*z=2+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_2 (z/3) included inv positive live unpriced below
  · have eqn : 2+9*z=11+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_11 (z/3) included inv positive live unpriced below
  · have eqn : 2+9*z=20+27*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node27_20 (z/3) included inv positive live unpriced below


end CollatzConjecture.Row314TwoFamilyIndependentOne
