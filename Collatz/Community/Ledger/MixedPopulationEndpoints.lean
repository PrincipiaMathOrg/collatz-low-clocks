import Collatz.Community.Ledger.ExactGateNinetySeven
import Collatz.Community.Ledger.ExactGateHeightThree
namespace CollatzConjecture.MixedPopulationEndpoints
open Function
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
open private triple from Collatz.Community.Ledger.ExactGateHeightThree
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096

def parent (e d v : ℕ) := 2^e*v-d

private theorem split {a x i : ℕ} (hx : x≤a) (hi : i≤x) (v m : ℕ) :
    m*2^(x-i)*(2^(a-x)*v)=2^(a-i)*(m*v) := by
  have eq : (2:ℕ)^(x-i)*2^(a-x)=2^(a-i) := by rw [←pow_add];congr 1;omega
  rw [←eq];ring

def b97 (t v : ℕ) := parent (ExactGateNinetySeven.a t) (SeparatePilotLifts.centre 97) v
def b3 (t v : ℕ) := parent (ExactGateHeightThree.a t) ExactGateHeightThree.D v

theorem form97 (t v : ℕ) : b97 t v=SeparatePilotLifts.parent 97 732 (2^(ExactGateNinetySeven.a t-732)*v) := by
  unfold b97 parent SeparatePilotLifts.parent
  rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by unfold ExactGateNinetySeven.a;omega : 732≤ExactGateNinetySeven.a t)]

theorem endpoints97 (t v : ℕ) (pv : 0 < v) :
    shortcutStep^[ExactGateNinetySeven.a t] (b97 t v)+1=3^(1745+66*t)*v ∧
    shortcutStep^[ExactGateNinetySeven.a t] (9*b97 t v-1)+17=3^(1110+42*t)*v := by
  let A:=ExactGateNinetySeven.a t
  let z:=2^(A-732)*v
  have pz : 0 < z := by dsimp [z];positivity
  have form : b97 t v=SeparatePilotLifts.parent 97 732 z := form97 t v
  have base : 732≤A := by dsimp [A,ExactGateNinetySeven.a];omega
  have low : shortcutStep^[99] (b97 t v)=2^(A-99)*(3^1*v)-1 := by
    rw [form,(ExactGateNinetySeven.values97 pz).1]
    have prod:=split base (by decide : 99≤732) v (3^1)
    change 3^1*2^(732-99)*z=2^(A-99)*(3^1*v) at prod
    exact congrArg (·-1) prod
  let k:=101+6*t
  have ka : A=11*k+732 := by dsimp [A,ExactGateNinetySeven.a,k];omega
  have high : shortcutStep^[732] (9*b97 t v-1)=2^(11*k)*((9*3^401)*v)-17 := by
    rw [form,(ExactGateNinetySeven.values97 pz).2]
    have prod:=split base (by decide : 732≤732) v (9*3^401)
    change 9*3^401*2^(732-732)*z=2^(A-732)*((9*3^401)*v) at prod
    rw [show A-732=11*k by omega] at prod
    exact congrArg (·-17) prod
  constructor
  · change shortcutStep^[A] _+1=_
    have clock : A=A-99+99 := by omega
    conv_lhs => rw [clock,iterate_add_apply,low,run _ _ (by positivity)]
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0<3^(A-99)*(3^1*v))),←Nat.mul_assoc,←pow_add]
    rw [show A-99+1=1745+66*t by dsimp [A,ExactGateNinetySeven.a];omega]
  change shortcutStep^[A] _+17=_
  have pv1 := Nat.le_mul_of_pos_right (9*3^401) pv
  conv_lhs => rw [ka,iterate_add_apply,high,blocks _ _ (by omega)]
  have enough : 17≤2187^k*((9*3^401)*v) :=
    (by omega : 17≤(9*3^401)*v).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have cycle : (2187:ℕ)^k=3^(7*k) := by rw [pow_mul];rfl
  rw [Nat.sub_add_cancel enough,cycle,show (9:ℕ)*3^401=3^403 by decide +kernel,←Nat.mul_assoc,←pow_add,
    show 7*k+403=1110+42*t by dsimp [k];omega]

theorem form3 (t v : ℕ) : b3 t v=ExactGateHeightThree.ray (2^(ExactGateHeightThree.a t-464)*v) := by
  unfold b3 parent ExactGateHeightThree.ray
  rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by unfold ExactGateHeightThree.a;omega : 464≤ExactGateHeightThree.a t)]

theorem endpoints3 (t v : ℕ) (pv : 0 < v) :
    shortcutStep^[ExactGateHeightThree.a t] (b3 t v)+1=3^(545+6*t)*v ∧
    shortcutStep^[ExactGateHeightThree.a t] (9*b3 t v-1)+10=3^(447+4*t)*v := by
  let A:=ExactGateHeightThree.a t
  let z:=2^(A-464)*v
  have pz : 0 < z := by dsimp [z];positivity
  have form : b3 t v=ExactGateHeightThree.ray z := form3 t v
  have base : 464≤A := by dsimp [A,ExactGateHeightThree.a];omega
  have low : shortcutStep^[464] (b3 t v)=2^(A-464)*(3^230*v)-1 := by
    rw [form,ExactGateHeightThree.low pz]
    have prod:=split base (by decide : 464≤464) v (3^230)
    change 3^230*2^(464-464)*z=2^(A-464)*(3^230*v) at prod
    exact congrArg (·-1) prod
  let k:=149+2*t
  have ka : A=3*k+332 := by dsimp [A,ExactGateHeightThree.a,k];omega
  have high : shortcutStep^[332] (9*b3 t v-1)=2^(3*k)*((9*3^147)*v)-10 := by
    rw [form,ExactGateHeightThree.later pz]
    have prod:=split base (by decide : 332≤464) v (9*3^147)
    change 9*3^147*2^(464-332)*z=2^(A-332)*((9*3^147)*v) at prod
    rw [show A-332=3*k by omega] at prod
    exact congrArg (·-10) prod
  constructor
  · change shortcutStep^[A] _+1=_
    have clock : A=A-464+464 := by omega
    conv_lhs => rw [clock,iterate_add_apply,low,run _ _ (by positivity)]
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0<3^(A-464)*(3^230*v))),←Nat.mul_assoc,←pow_add]
    rw [show A-464+230=545+6*t by dsimp [A,ExactGateHeightThree.a];omega]
  change shortcutStep^[A] _+10=_
  have pv1 := Nat.le_mul_of_pos_right (9*3^147) pv
  conv_lhs => rw [ka,iterate_add_apply,high,triple _ _ (by omega)]
  have enough : 10≤9^k*((9*3^147)*v) :=
    (by omega : 10≤(9*3^147)*v).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have cycle : (9:ℕ)^k=3^(2*k) := by rw [pow_mul];rfl
  rw [Nat.sub_add_cancel enough,cycle,show (9:ℕ)*3^147=3^149 by decide +kernel,←Nat.mul_assoc,←pow_add,
    show 2*k+149=447+4*t by dsimp [k];omega]

#print axioms endpoints97
#print axioms endpoints3
end CollatzConjecture.MixedPopulationEndpoints
