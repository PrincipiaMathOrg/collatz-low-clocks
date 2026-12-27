import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.TwoHelperCatalog
import Collatz.Community.Ledger.Row314IndependentUnitFloor
import Collatz.Community.Ledger.MultiHelperChainUniversal

namespace CollatzConjecture.Row314BallOneTwoFloor

open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open Row314IndependentUnitFloor (receiver receiver_live receiver_weight keep floor receiver_phase)
open Row314TariffBottom (parent Goal)
open Row314TwoFamilyIndependentFootprints (Checked Donors Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open MultiHelperChainUniversal (HelperChainValid helperChain_iff)
open private endpoint_value upper_value avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

def caller : Form := ⟨66666027826, 2^209*3^15⟩
def first : Form := ⟨7892904754, 2^177*3^35⟩
def second : Form := ⟨51972747058, 2^169*3^40⟩

def index (z : ℕ) : ℕ := 231479263+(2^204*3^13)*z

theorem caller_index (z : ℕ) : value caller z = parent (index z) := by
  unfold index parent value caller
  ring

private theorem receiver_form (v : ℕ) : receiver v=7892904754+(2^10*3^15)*v := by
  unfold receiver Row314IndependentUnitFloor.receiverIndex Row314IndependentUnitFloor.s
    Row314CommonRank.parent
  ring

theorem caller_ball (z : ℕ) : value caller z=receiver (4+2^199*z) := by
  rw [receiver_form]
  unfold value caller
  ring

theorem first_ball (z : ℕ) : value first z=receiver (2^167*3^20*z) := by
  rw [receiver_form]
  unfold value first
  ring

theorem second_ball (z : ℕ) : value second z=receiver (3+2^159*3^25*z) := by
  rw [receiver_form]
  unfold value second
  ring

private theorem key {E : ℕ → Prop} (L v : ℕ) :
    Row314MiddleRaise.weight E L (receiver v)=receiver v := by
  rw [Row314MiddleRaise.weight_eq (fun hit => hit.2.2.2.1 (floor v)) L]
  exact receiver_weight L v

private theorem strat_fee (v : ℕ) :
    Row314StratifiedPrice.price LowDonors Donors grade (receiver v)=1 := by
  obtain ⟨row,bits⟩ := receiver_phase v
  have ordinary : ¬Row314OwnThreeFourFive.Raised (receiver v) := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  exact Row314StratifiedPrice.at_floor grade row ordinary (keep v) (floor v)

private theorem lower_join : endpoint caller 158=endpoint (upper first) 126 := by decide +kernel
private theorem middle_join : endpoint first 177=endpoint (upper second) 169 := by decide +kernel
private theorem upper_join : endpoint second 131=endpoint (upper caller) 171 := by decide +kernel

theorem chain {E : ℕ→Prop} (L z : ℕ) :
    HelperChainValid (Row314MiddleRaise.weight E L) (value caller z) (value caller z)
      [(value first z,true),(value second z,true)] (9*value caller z-1) := by
  have smaller {f : Form} (base : f.constant<caller.constant) (scale : f.slope≤caller.slope) :
      value f z < value caller z := Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right z scale)
  have keyB : Row314MiddleRaise.weight E L (value caller z)=value caller z := by
    rw [caller_ball]; exact key L _
  have keyD : Row314MiddleRaise.weight E L (value first z)=value first z := by
    rw [first_ball]; exact key L _
  have keyF : Row314MiddleRaise.weight E L (value second z)=value second z := by
    rw [second_ball]; exact key L _
  have lessD : Row314MiddleRaise.weight E L (value first z)<Row314MiddleRaise.weight E L (value caller z) := by
    rw [keyD,keyB]; exact smaller (by decide +kernel) (by decide +kernel)
  have lessF : Row314MiddleRaise.weight E L (value second z)<Row314MiddleRaise.weight E L (value caller z) := by
    rw [keyF,keyB]; exact smaller (by decide +kernel) (by decide +kernel)
  have dpos : 0<value first z := by rw [first_ball,receiver_form]; omega
  have epos : 0<value second z := by rw [second_ball,receiver_form]; omega
  have dunit : value first z %9=1 := by rw [first_ball,receiver_form]; omega
  have eunit : value second z %9=1 := by rw [second_ball,receiver_form]; omega
  refine ⟨dpos,dunit,lessD,⟨158,126,?_⟩,epos,eunit,lessF,⟨177,169,?_⟩,⟨131,171,?_⟩⟩
  · change shortcutStep^[158] (value caller z)=shortcutStep^[126] (9*value first z-1)
    rw [←upper_value first z (by decide),endpoint_value caller 158 z (by decide +kernel),
      endpoint_value (upper first) 126 z (by decide +kernel),lower_join]
  · change shortcutStep^[177] (value first z)=shortcutStep^[169] (9*value second z-1)
    rw [←upper_value second z (by decide),endpoint_value first 177 z (by decide +kernel),
      endpoint_value (upper second) 169 z (by decide +kernel),middle_join]
  · change shortcutStep^[131] (value second z)=shortcutStep^[171] (9*value caller z-1)
    rw [←upper_value caller z (by decide),endpoint_value second 131 z (by decide +kernel),
      endpoint_value (upper caller) 171 z (by decide +kernel),upper_join]

theorem pay {P E : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ) :
    Goal (Row314MiddleRaise.weight E L) P (index z) := by
  intro below
  rw [←caller_index] at below ⊢
  exact helperChain_iff inv below (chain L z)

theorem not_checked (z : ℕ) : ¬Checked (index z) := by
  have odd : index z%2=1 := by unfold index; omega
  rintro (cheap|splice|inside|⟨v,eq,direct|virtual⟩)
  · have := cheap_even cheap; omega
  · have := splice_even splice; omega
  · have := interior_even inside; omega
  · have as_parent : 2098+2304*v = receiver (4+2^199*z) := by
      rw [←caller_ball,caller_index,eq]
      unfold parent
      omega
    have one : Row314StratifiedPrice.price LowDonors Donors grade (2098+2304*v)=1 := by
      rw [as_parent]
      exact strat_fee _
    rcases direct with head|tail
    · cases head <;> omega
    · cases tail <;> omega
  · have as_parent : 2098+2304*v = receiver (4+2^199*z) := by
      rw [←caller_ball,caller_index,eq]
      unfold parent
      omega
    have one : Row314StratifiedPrice.price LowDonors Donors grade (2098+2304*v)=1 := by
      rw [as_parent]
      exact strat_fee _
    cases virtual <;> omega

theorem scalar_floor (z : ℕ) :
    Row314StratifiedPrice.Floor LowDonors (parent (index z)) := by
  rw [←caller_index,caller_ball]
  exact floor _

theorem explicit {E : ℕ→Prop} (z : ℕ) :
    Row314TariffBottom.Tight Shield
      (fun b => Row314StratifiedPrice.Keep LowDonors Donors b ∧ ¬Row314MiddleRaise.Promoted E b) (index z) ∧
    index z%32768≠20871 ∧ ¬Row314CompSixCuts.Six (index z) ∧ ¬Checked (index z) := by
  have floorB := scalar_floor z
  have keepB : Row314StratifiedPrice.Keep LowDonors Donors (parent (index z)) := by
    rw [←caller_index,caller_ball]
    exact keep _
  refine ⟨Or.inr ⟨by unfold index; omega,keepB,fun t => t.2.2.2.1 floorB⟩,
    by unfold index; omega,?_,not_checked z⟩
  rintro ⟨t,e⟩
  unfold index at e
  rcases e with e|e|e|e|e|e <;> omega

theorem off_catalog (z : ℕ) (i : Fin 10) (t : ℕ) :
    parent (index z) ≠ TwoHelperCatalog.B i t := by
  have test : ∀ i : Fin 10, Avoids caller.constant caller.slope
      (TwoHelperCatalog.stepB i) (TwoHelperCatalog.baseB i % TwoHelperCatalog.stepB i) :=
    fun i => by fin_cases i <;> decide +kernel
  have no := avoids_at (test i) z
  intro eq
  rw [←caller_index] at eq
  change caller.constant+caller.slope*z=TwoHelperCatalog.B i t at eq
  rw [eq] at no
  exact no (by unfold TwoHelperCatalog.B; rw [Nat.add_mul_mod_self_left])

def Selected (h : ℕ) : Prop := ∃ z, h=index z

/-- Add the new purchase to any callback on the same protected Floor rank. -/
theorem callback_iff {P C E : ℕ→Prop} {L : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ h, C h → Goal (Row314MiddleRaise.weight E L) P h) ↔
      (∀ h, C h → ¬Selected h → Goal (Row314MiddleRaise.weight E L) P h) := by
  constructor
  · intro old h cond _
    exact old h cond
  intro next h cond
  by_cases yes : Selected h
  · obtain ⟨z,rfl⟩ := yes
    exact pay inv z
  exact next h cond yes

#print axioms chain
#print axioms pay
#print axioms explicit
#print axioms off_catalog
#print axioms callback_iff

end CollatzConjecture.Row314BallOneTwoFloor
