import Collatz.Community.Ledger.PureExitSandwich
import Collatz.Community.Ledger.SuccessorExactEvenGate
import Collatz.Community.Ledger.PureCurrentIndices

namespace CollatzConjecture.PureSuccessorParityPrice
open Function PureExitOdds PureExitSandwich SuccessorExactEvenGate
open private lowPow highPow geometry parent_bounds
  from Collatz.Community.Ledger.PureExitSandwich

set_option exponentiation.threshold 2200
set_option maxHeartbeats 1400000

/-- Uniformly positive endpoints on the two exit trajectories. -/
private theorem positive (r u : ℕ) (hu : 0<u) : 0<shortcutStep^[r] u := by
  have p : 0<3^odds r u*u := by positivity
  have h := lower r u
  by_contra! nz
  rw [Nat.eq_zero_of_le_zero nz, Nat.mul_zero] at h
  omega

private theorem caller (t : ℕ) :
    ThreeHeightSixRank.W (MixedLateSquare.source t)=4617*MixedLateSquare.source t := by
  rw [PureCurrentIndices.shape t, callerPrice]

private theorem reject {b y d p m c : ℕ}
    (hp : 0<p) (bnd : b*d≤512*2^m*p) (grow : c*p≤d*y)
    (cmp : 4617*512*2^m < (rate*196321)*c) :
    4617*b<rate*ExactEvenGatePrice.last y := by
  have fy : 196321*y≤ExactEvenGatePrice.last y := by
    unfold ExactEvenGatePrice.last
    omega
  have h : (4617*b)*d<((rate*196321)*y)*d := calc
    _ = 4617*(b*d) := by ring
    _ ≤ 4617*(512*2^m*p) := Nat.mul_le_mul_left _ bnd
    _ = (4617*512*2^m)*p := by ring
    _ < ((rate*196321)*c)*p := Nat.mul_lt_mul_of_pos_right cmp hp
    _ = (rate*196321)*(c*p) := by ring
    _ ≤ (rate*196321)*(d*y) := Nat.mul_le_mul_left _ grow
    _ = _ := by ring
  have h' := Nat.lt_of_mul_lt_mul_right h
  exact h'.trans_le ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left rate fy))

/-- A clock at or below this parity-sensitive line fails the exact successor
gate test on the upper exit. The statement has no post-exit horizon restriction. -/
theorem upperReject (t r : ℕ)
    (h : 665*r≤63*MixedLateSquare.grade t+
      1054*odds r (U (MixedLateSquare.grade t))+665*461) :
    ThreeHeightSixRank.W (MixedLateSquare.source t)<
      rate*ExactEvenGatePrice.last (shortcutStep^[r] (U (MixedLateSquare.grade t))) := by
  let k:=MixedLateSquare.grade t
  let o:=odds r (U k)
  let p:=(3:ℕ)^(7*k+o)
  let b:=MixedLateSquare.source t
  let y:=shortcutStep^[r] (U k)
  have expo : 2^(11*k)*2^r≤2^461*p := by
    rw [←pow_add];exact lowPow k o r 461 h
  have bnd : b*2^r≤512*2^461*p := calc
    _ ≤ (512*2^(11*k))*2^r := Nat.mul_le_mul_right _ (parent_bounds k).2
    _ = 512*(2^(11*k)*2^r) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 512 expo).trans_eq (by ring)
  rw [caller]
  exact reject (by positivity : 0<p) bnd (geometry k r).1 (by decide +kernel)

/-- Above the sufficient line the exact successor gate test passes, up to the
same finite additive-error window as the original post-exit sandwich. -/
theorem upperAccept (t r : ℕ) (win : r≤11*MixedLateSquare.grade t)
    (h : 29*MixedLateSquare.grade t+
      485*odds r (U (MixedLateSquare.grade t))+306*462≤306*r) :
    rate*ExactEvenGatePrice.last (shortcutStep^[r] (U (MixedLateSquare.grade t)))<
      ThreeHeightSixRank.W (MixedLateSquare.source t) := by
  let k:=MixedLateSquare.grade t
  let o:=odds r (U k)
  let p:=(3:ℕ)^(7*k+o)
  let b:=MixedLateSquare.source t
  let y:=shortcutStep^[r] (U k)
  have expo : 2^462*p≤2^(11*k)*2^r := by
    rw [←pow_add];exact highPow k o r 462 h
  have up : 2^r*y<730*p := (geometry k r).2 win
  have yp : 0<y := positive r (U k) (by
    have h : 0<(3:ℕ)^(7*k) := by positivity
    unfold U
    rw [pow_add]
    omega)
  have last := (ExactEvenGatePrice.maximum yp).1
  have cost : 0<rate*196609 := by decide +kernel
  have threshold : rate*196609*730≤4617*500*2^462 := by decide +kernel
  have h' : ((rate*196609)*y)*2^r<(4617*b)*2^r := calc
    _ = (rate*196609)*(2^r*y) := by ring
    _ < (rate*196609)*(730*p) := Nat.mul_lt_mul_of_pos_left up cost
    _ = (rate*196609*730)*p := by ring
    _ ≤ (4617*500*2^462)*p := Nat.mul_le_mul_right _ threshold
    _ = (4617*500)*(2^462*p) := by ring
    _ ≤ (4617*500)*(2^(11*k)*2^r) := Nat.mul_le_mul_left _ expo
    _ = (4617*(500*2^(11*k)))*2^r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4617 (parent_bounds k).1)
  rw [caller]
  exact ((Nat.mul_le_mul_left rate last.le).trans_eq (by ring)).trans_lt
    (Nat.lt_of_mul_lt_mul_right h')

def lowerExit (t : ℕ) : ℕ := 3^(11*MixedLateSquare.grade t+5)-1

/-- The exact ordinary successor gate test also fails on the lower exit at or
below the stated parity-sensitive clock line. -/
theorem lowerReject (t r : ℕ)
    (h : 665*r≤4279*MixedLateSquare.grade t+1054*odds r (lowerExit t)+665*460) :
    ThreeHeightSixRank.W (MixedLateSquare.source t)<
      rate*ExactEvenGatePrice.last (shortcutStep^[r] (lowerExit t)) := by
  let k:=MixedLateSquare.grade t
  let u:=lowerExit t
  let o:=odds r u
  let p:=(3:ℕ)^(11*k+o)
  let b:=MixedLateSquare.source t
  let y:=shortcutStep^[r] u
  change 665*r≤4279*k+1054*o+665*460 at h
  have clock : 665*r≤63*k+1054*(4*k+o)+665*460 := by omega
  have expo : 2^(11*k)*2^r≤2^460*p := by
    rw [←pow_add,show p=(3:ℕ)^(7*k+(4*k+o)) by unfold p;congr 1;omega]
    exact lowPow k (4*k+o) r 460 clock
  have bnd : b*2^r≤512*2^460*p := calc
    _ ≤ (512*2^(11*k))*2^r := Nat.mul_le_mul_right _ (parent_bounds k).2
    _ = 512*(2^(11*k)*2^r) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 512 expo).trans_eq (by ring)
  have lo : 242*3^(11*k)≤u := by
    have q : 0<(3:ℕ)^(11*k) := by positivity
    unfold u lowerExit
    rw [pow_add]
    change 242*3^(11*k)≤3^(11*k)*243-1
    omega
  have grow : 242*p≤2^r*y := by
    unfold p
    rw [pow_add,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right (3^o) lo).trans ((Nat.mul_comm _ _).le.trans (lower r u))
  rw [caller]
  exact reject (by positivity : 0<p) bnd grow (by decide +kernel)

#print axioms upperReject
#print axioms upperAccept
#print axioms lowerReject
end CollatzConjecture.PureSuccessorParityPrice
