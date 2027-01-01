import Collatz.Community.Ledger.FundedParentGeometry
import Collatz.Community.Ledger.FourthCofinalGeometry
import Collatz.Community.Ledger.ExactGateHeightThree
namespace CollatzConjecture.FundedPopulationStrip
open Function
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private triple from Collatz.Community.Ledger.ExactGateHeightThree
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option exponentiation.threshold 5000

def K : ℕ := 23698162860765431943225
def a (m : ℕ) := 786+432*m
def E (m : ℕ) := 1080*m
def lower (m : ℕ) := 773+432*m
def upper (m : ℕ) := 521+288*m
def b (m v : ℕ) := K*2^(a m)*v-101
def d (m : ℕ) := FourthCofinalGeometry.gate (28*m)

theorem shape (m v : ℕ) (pv : 0 < v) : 2*101<b m v ∧ b m v+101=2^(a m)*(K*v) := by
  have exp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 12≤a m)
  have mul:=Nat.le_mul_of_pos_right (2^(a m)) (by unfold K;omega : 0<K*v)
  unfold b;rw [show K*2^(a m)*v=2^(a m)*(K*v) by ring];omega

theorem gate (m : ℕ) : d m=1584*2^(a m+E m)-4310 := by
  unfold d FourthCofinalGeometry.gate FourthCofinalPrefix.D FourthCofinalGeometry.height
  rw [Nat.mul_assoc,←pow_add,show 120+(666+54*(28*m))=a m+E m by dsimp [a,E];omega]

private theorem strip (m v : ℕ) : b m v=FundedParentPrefix.D (2^(a m-300)*v) := by
  unfold b FundedParentPrefix.D
  have eq : (2:ℕ)^(a m)=2^300*2^(a m-300) := by rw [←pow_add,Nat.add_sub_of_le (by unfold a;omega : 300≤a m)]
  conv_lhs => rw [eq]
  unfold K;ring_nf

private theorem base (m : ℕ) : K*2^(a m)=FundedParentGeometry.outer (8*m)+101 := by
  have eq : FundedParentGeometry.outer (8*m)=b m 1 := by
    rw [strip];unfold FundedParentGeometry.outer FundedParentGeometry.height
    rw [Nat.mul_one,show a m-300=486+54*(8*m) by unfold a;omega]
  have pos:=(shape m 1 (by decide)).2
  rw [eq,pos,Nat.mul_one,Nat.mul_comm]

theorem address {m v : ℕ} (phase : v%27=1) : ∃ z,b m v=2555803+5308416*z := by
  obtain ⟨z,addr⟩:=FundedParentGeometry.address (8*m)
  have first:=base m
  rw [addr] at first
  have vform : v=1+27*(v/27) := by omega
  let j:=v/27
  refine ⟨z+13*j+27*z*j,?_⟩
  unfold b;rw [first]
  have eq : v=1+27*j := vform
  rw [eq]
  have poly : (2555803+5308416*z+101)*(1+27*j)=2555803+5308416*(z+13*j+27*z*j)+101 := by ring
  omega

theorem endpoints (m v : ℕ) (pv : 0 < v) :
    shortcutStep^[a m] (b m v)+1=3^(lower m)*(K*v) ∧
    shortcutStep^[a m] (9*b m v-1)+10=3^(upper m)*(K*v) := by
  let r:=a m-300
  let k:=162+144*m
  have clock : a m=r+300 := by dsimp [r,a];omega
  have span : r=3*k := by dsimp [a,r,k];omega
  obtain ⟨lo,hi⟩:=FundedParentPrefix.exits (2^r*v) (by positivity)
  rw [←strip] at lo hi
  have reL : 3^287*(23698162860765431943225*(2^r*v))=2^r*(3^287*(K*v)) := by unfold K;ring
  have reU : 3^195*(213283465746888887489025*(2^r*v))=2^(3*k)*((9*3^195)*(K*v)) := by rw [←span];unfold K;ring
  rw [reL] at lo;rw [reU] at hi
  have pk : 0<K*v := by unfold K;positivity
  constructor
  · conv_lhs => rw [clock,iterate_add_apply,lo,run _ _ (by positivity)]
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0<3^r*(3^287*(K*v)))),
      ←Nat.mul_assoc,←pow_add,show r+287=lower m by dsimp [r,a,lower];omega]
  have enough : 10≤(9*3^195)*(K*v) := by
    have z:=Nat.le_mul_of_pos_right (9*3^195) pk
    exact (by decide +kernel : 10≤9*3^195).trans z
  conv_lhs => rw [clock,iterate_add_apply,hi,span,triple _ _ enough]
  have big:=enough.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<(9:ℕ)^k))
  have cycle : (9:ℕ)^k=3^(2*k) := by rw [pow_mul];rfl
  rw [Nat.sub_add_cancel big,cycle,show (9:ℕ)*3^195=3^197 by decide +kernel,←Nat.mul_assoc,←pow_add,
    show 2*k+197=upper m by dsimp [k,upper];omega]

#print axioms gate
#print axioms address
#print axioms endpoints
end CollatzConjecture.FundedPopulationStrip
