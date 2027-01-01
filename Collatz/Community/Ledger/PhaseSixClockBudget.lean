import Collatz.Community.Ledger.MixedPhaseSixJoint
import Collatz.Community.Ledger.PhaseSixAdaptiveExtraction

namespace CollatzConjecture.PhaseSixClockBudget

open PhaseSixDirectReplay (replay contact_persists)

def w : ℕ := 510099

def v : ℕ := 2^5*(1707835+2^21)

theorem direct_first :
    replay 16 (243*w-1) 243 = replay 16 (w-1) 1 ∧
      ∀ k < 16, replay k (243*w-1) 243 ≠ replay k (w-1) 1 := by
  refine ⟨by decide +kernel,?_⟩
  intro k low hit
  have prev : replay 15 (243*w-1) 243 ≠ replay 15 (w-1) 1 := by decide +kernel
  have longer := contact_persists hit (15-k)
  rw [show k+(15-k)=15 by omega] at longer
  exact prev longer

theorem terminal_first :
    replay (5+20+4) (16*v-17) 1 = replay (5+20) (27*v-17) 27 ∧
      ∀ j < 20, replay (5+j+4) (16*v-17) 1 ≠ replay (5+j) (27*v-17) 27 := by
  refine ⟨by decide +kernel,?_⟩
  intro j low hit
  have prev : replay (5+19+4) (16*v-17) 1 ≠
      replay (5+19) (27*v-17) 27 := by decide +kernel
  have longer := contact_persists hit (19-j)
  rw [show 5+j+4+(19-j)=5+19+4 by omega,
    show 5+j+(19-j)=5+19 by omega] at longer
  exact prev longer

theorem existing_witness_budget36 :
    MixedPhaseSixJoint.Contact 16 20 0 MixedPhaseSixJoint.freshCofactor := by
  unfold MixedPhaseSixJoint.Contact PhaseSixDirectReplay.mersenneTest
    MixedPhaseSixJoint.terminalTestAt
  decide +kernel

#print axioms direct_first
#print axioms terminal_first
#print axioms existing_witness_budget36

end CollatzConjecture.PhaseSixClockBudget
