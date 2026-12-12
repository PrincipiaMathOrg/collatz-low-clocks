import Collatz.Community.Ledger.NineSingleTransfers
namespace CollatzConjecture.NineSingleExponents
open NineSingleTransfers
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
structure Leaf where
  r : Entry
  first : ℕ
  period : ℕ
def start (w : Leaf) := 244+576*w.r.k
def spacing (w : Leaf) := 576*w.r.stride
def valid (w : Leaf) : Bool := check w.r && decide (w.first%81=0 ∧ 0<w.period ∧
  w.period%81=0 ∧ w.first<w.period ∧ start w+12<spacing w ∧
  Nat.powMod 2 (770+54*w.first) (spacing w)=start w+12 ∧
  ((start w+12)*Nat.powMod 2 (54*w.period) (spacing w))%(spacing w)=start w+12)

theorem power {w : Leaf} (ok : valid w=true) (u : ℕ) :
    ∃ n,2^(770+54*(w.first+w.period*u))=244+576*(w.r.k+w.r.stride*n)+12 := by
  obtain ⟨_,ar⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,_,sm,init,step⟩:=of_decide_eq_true ar
  let x:=start w+12
  let m:=spacing w
  have base : 2^(770+54*w.first) ≡ x [MOD m] := by
    change _%m=x%m
    rw [Nat.mod_eq_of_lt sm]
    exact (Nat.powMod_def ..).symm.trans init
  have jump : x*2^(54*w.period) ≡ x [MOD m] := by
    have modpow : 2^(54*w.period) ≡ Nat.powMod 2 (54*w.period) m [MOD m] :=
      by rw [Nat.powMod_def];exact (Nat.mod_modEq ..).symm
    have hh : (x*Nat.powMod 2 (54*w.period) m)%m=x%m := step.trans (Nat.mod_eq_of_lt sm).symm
    exact (modpow.mul_left x).trans hh
  have phase : 2^(770+54*(w.first+w.period*u)) ≡ x [MOD m] := by
    induction u with
    | zero=>simpa using base
    | succ u ih=>
      rw [show 770+54*(w.first+w.period*(u+1))=(770+54*(w.first+w.period*u))+54*w.period by ring,pow_add]
      exact (ih.mul_right _).trans jump
  let y:=2^(770+54*(w.first+w.period*u))
  have hr : y%m=x := Eq.trans phase (Nat.mod_eq_of_lt sm)
  have split:=Nat.mod_add_div y m
  rw [hr] at split
  use y/m
  change start w+12+spacing w*(y/m)=y at split
  change y=244+576*(w.r.k+w.r.stride*(y/m))+12
  unfold start spacing at split
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega
#print axioms power
end CollatzConjecture.NineSingleExponents
