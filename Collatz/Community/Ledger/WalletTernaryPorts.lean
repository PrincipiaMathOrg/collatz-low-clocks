import Collatz.Community.Ledger.WalletCriticalDualPorts
import Collatz.Community.Ledger.WalletGateSynthesis
namespace CollatzConjecture.WalletTernaryPorts
open WalletCriticalSeeds (raw S bits)
open WalletLadderWords (C up)
open WalletDifferentPermanent (run eqT)
local notation "T" => shortcutStep
structure Cell where
  r : ℕ
  m : ℕ
  n : ℕ
  s : ℕ
  j : ℕ
  crossed : Bool
  deriving Repr
def owner (b:Bool) (e:Cell) (t:ℕ):ℕ:=raw b (e.r+e.m*t)
def donor (e:Cell) (t:ℕ):ℕ:=C (e.n+e.s*t)
def bs (b:Bool) (e:Cell):ℕ:=S b*e.m
def cs (e:Cell):ℕ:=61917364224*e.s
def arm (side:Bool) (v:ℕ):ℕ:=if side then up v else v
def speed (side:Bool) (v:ℕ):ℕ:=if side then 9*v else v
theorem shifted (side:Bool) {v:ℕ} (pos:0<v) (s t:ℕ):arm side (v+s*t)=arm side v+speed side s*t:=by
  cases side <;> simp [arm,speed,WalletDifferentSeeds.up_add _ _ pos,Nat.mul_assoc]
theorem dvds {n s} (h:n∣s) (side:Bool):n∣speed side s:=by
  cases side with
  | false=>exact h
  | true=>exact dvd_mul_of_dvd_right h 9
def pair (b:Bool) (e:Cell) (t:ℕ):Bool:=decide (
  run (bits b) (owner b e t)=run e.j (arm e.crossed (donor e t)) ∧
  run (bits b) (up (owner b e t))=run e.j (arm (!e.crossed) (donor e t)))
def check (b:Bool) (e:Cell):Bool:=decide (e.r<e.m ∧ e.m%2=1 ∧ 2^(bits b)∣bs b e ∧ 2^e.j∣cs e ∧
  0<owner b e 0 ∧ donor e 0<2^30*owner b e 0 ∧ cs e≤2^30*bs b e) && pair b e 0 && pair b e 1
theorem verified {b e} (valid:check b e=true) (t:ℕ):
    e.r<e.m ∧ e.m%2=1 ∧ donor e t<2^30*owner b e t ∧
    T^[bits b] (owner b e t)=T^[e.j] (arm e.crossed (donor e t)) ∧
    T^[bits b] (up (owner b e t))=T^[e.j] (arm (!e.crossed) (donor e t)):=by
  simp only [check,pair,Bool.and_eq_true,decide_eq_true_eq,eqT] at valid
  obtain ⟨⟨⟨r,m,sv,dv,op,pr,sl⟩,lo,hi⟩,lo1,hi1⟩:=valid
  have dp:0<donor e 0:=by unfold donor C;omega
  have os (u:ℕ):owner b e u=owner b e 0+bs b e*u:=by unfold owner raw bs;ring
  have ds (u:ℕ):donor e u=donor e 0+cs e*u:=by unfold donor C cs;ring
  have lift (side other:Bool)
      (v:T^[bits b] (arm side (owner b e 0))=T^[e.j] (arm other (donor e 0)))
      (w:T^[bits b] (arm side (owner b e 1))=T^[e.j] (arm other (donor e 1))) :
      T^[bits b] (arm side (owner b e t))=T^[e.j] (arm other (donor e t)):=by
    rw [os 1,ds 1,shifted side op,shifted other dp,Nat.mul_one,Nat.mul_one] at w
    rw [os t,ds t,shifted side op,shifted other dp]
    exact WalletGateSheet.equal_on_ray (dvds sv side) (dvds dv other) v w t
  refine ⟨r,m,?_,lift false _ lo lo1,lift true _ hi hi1⟩
  rw [os,ds,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le pr (Nat.mul_le_mul_right _ sl)
#print axioms verified
end CollatzConjecture.WalletTernaryPorts
