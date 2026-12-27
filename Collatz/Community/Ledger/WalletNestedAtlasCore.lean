import Collatz.Community.Ledger.WalletPumpedContacts
import Collatz.Community.Ledger.WalletTernaryPorts
namespace CollatzConjecture.WalletNestedAtlasCore
open WalletCriticalSampleCheck (Row S axis)
open WalletTernaryPorts (Cell donor cs arm shifted dvds)
open WalletPumpedContacts (clock)
open WalletLadderWords (C up)
open WalletDifferentPermanent (run eqT)
local notation "T" => shortcutStep

def owner (z:Row) (e:Cell) (t:ℕ):ℕ:=axis z (e.r+e.m*t)
def bs (z:Row) (e:Cell):ℕ:=S z*e.m
def pair (z:Row) (e:Cell) (t:ℕ):Bool:=decide
  (run (clock z) (owner z e t)=run e.j (arm e.crossed (donor e t)) ∧
   run (clock z) (up (owner z e t))=run e.j (arm (!e.crossed) (donor e t)))
def check (z:Row) (e:Cell):Bool:=decide
  (e.r<e.m ∧ e.m%2=1 ∧ 2^(clock z)∣bs z e ∧ 2^e.j∣cs e ∧
   0<owner z e 0 ∧ donor e 0<2^30*owner z e 0 ∧ cs e≤2^30*bs z e) && pair z e 0 && pair z e 1

theorem verified {z e} (valid:check z e=true) (t:ℕ):
    e.r<e.m ∧ e.m%2=1 ∧ donor e t<2^30*owner z e t ∧
    T^[clock z] (owner z e t)=T^[e.j] (arm e.crossed (donor e t)) ∧
    T^[clock z] (up (owner z e t))=T^[e.j] (arm (!e.crossed) (donor e t)):=by
  simp only [check,pair,Bool.and_eq_true,decide_eq_true_eq,eqT] at valid
  obtain ⟨⟨⟨r,m,sv,dv,op,pr,sl⟩,lo,hi⟩,lo1,hi1⟩:=valid
  have dp:0<donor e 0:=by unfold donor C;omega
  have os (u:ℕ):owner z e u=owner z e 0+bs z e*u:=by unfold owner axis bs;ring
  have ds (u:ℕ):donor e u=donor e 0+cs e*u:=by unfold donor C cs;ring
  have lift (side other:Bool)
      (v:T^[clock z] (arm side (owner z e 0))=T^[e.j] (arm other (donor e 0)))
      (w:T^[clock z] (arm side (owner z e 1))=T^[e.j] (arm other (donor e 1))) :
      T^[clock z] (arm side (owner z e t))=T^[e.j] (arm other (donor e t)):=by
    rw [os 1,ds 1,shifted side op,shifted other dp,Nat.mul_one,Nat.mul_one] at w
    rw [os t,ds t,shifted side op,shifted other dp]
    exact WalletGateSheet.equal_on_ray (dvds sv side) (dvds dv other) v w t
  refine ⟨r,m,?_,lift false _ lo lo1,lift true _ hi hi1⟩
  rw [os,ds,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le pr (Nat.mul_le_mul_right _ sl)

#print axioms verified
end CollatzConjecture.WalletNestedAtlasCore
