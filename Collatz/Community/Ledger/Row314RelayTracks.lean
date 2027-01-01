import Collatz.Community.Ledger.Row314RelayAim
import Collatz.Community.Ledger.Row314RelayLattice

/-!
Choose a whole progression of binary rotations. The rotated comparison
can be either a single physical gate or a vertical comparison. The
result is an identity along a multiplicative progression of stride m.
-/
namespace CollatzConjecture.Row314RelayTracks
open Row314CriticalTransfer (Inv)
open Row314RelayPositive (pair_pow double_pow)
open Row314RelayLattice (AtE F exchange)
open Row314RelayInterval (contact)
open Row314RelayTwin (binomial)
set_option maxRecDepth 36000
set_option maxHeartbeats 9800000
set_option exponentiation.threshold 8192

variable {P S : ℕ → Prop} {x y a b g k p t w r m v : ℕ}

def V (P : ℕ → Prop) (v : ℕ) := F P v ↔ F P (27*v)
def Track (P : ℕ → Prop) (x : ℕ) :=
  ∃ m c a : ℕ, 0< m ∧ ∀ j : ℕ, P x ↔ P (c+3^a*(3^(m*j)*x))
def Rich (S : ℕ → Prop) := ∃ a b g : ℕ, a%8=5 ∧ ∀ t, S (a+2^b*3^g*t)
def Repeat (S : ℕ → Prop) (x : ℕ) :=
  ∃ m k : ℕ, 0< m ∧ 7≤ k ∧ ∀ j : ℕ, ∃ w, S w ∧ 2^(k+2*(m*j))*x=1+129140163*w
def Column (S : ℕ → Prop) (w : ℕ) := ∃ p v : ℕ, S v ∧ w=27^p*v

theorem expand (D j : ℕ) : ∃ z : ℕ, 4^(3^D*j)=1+3^D*z := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨z,e⟩:=ih
    obtain ⟨u,f,_⟩:=binomial D
    refine ⟨z+3*u+3^D*z*(3*u),?_⟩
    rw [Nat.mul_succ,pow_add,e,f,pow_succ 3 D]
    ring

theorem stay (l : b≤ k)
    (h : 2^k*x=1+129140163*(27^p*(a+2^b*3^g*t))) :
    ∃ m : ℕ, 0< m ∧ ∀ j : ℕ, ∃ u : ℕ,
      2^(k+2*(m*j))*x=1+129140163*(27^p*(a+2^b*3^g*u)) := by
  let D:=17+3*p+g
  have d : 3^D=129140163*27^p*3^g := by
    dsimp [D]
    rw [pow_add,pow_add,pow_mul] <;> rfl
  obtain ⟨q,f⟩ : 2^b ∣ 2^k*x := dvd_mul_of_dvd_left (pow_dvd_pow _ l) x
  refine ⟨3^D,by positivity,fun j => ?_⟩
  obtain ⟨z,e⟩:=expand D j
  refine ⟨t+z*q,?_⟩
  rw [pow_add,pow_mul 2 2,show (2:ℕ)^2=4 by decide,e]
  calc
    _ = 2^k*x+3^D*z*(2^k*x) := by ring
    _ = 1+129140163*(27^p*(a+2^b*3^g*t))+3^D*z*(2^b*q) :=
      congrArg₂ Nat.add h (congrArg (fun z' => 3^D*z*z') f)
    _ = _ := by rw [d];ring

theorem rich (h : Rich S) (u : x%3≠0) : Repeat (Column S) x := by
  obtain ⟨a,b,g,f,l⟩:=h
  obtain ⟨p,k,t,big,e⟩:=Row314RelayAim.aim f b g (7+b) u
  obtain ⟨m,d,take⟩:=stay (b:=b) (by omega) e
  refine ⟨m,k,d,by omega,fun j => ?_⟩
  obtain ⟨v,hv⟩:=take j
  exact ⟨_,⟨p,_,l v,rfl⟩,hv⟩

def First (w : ℕ) := ∃ t, w=133+144*t

theorem first (u : x%3≠0) : Repeat First x := by
  obtain ⟨k,v,l,e⟩:=Row314RelayAim.turn_to u
    (show (1+129140163*133:ℕ)%3=1 by decide +kernel) 7 18
  have m : 16∣2^k*x := dvd_mul_of_dvd_left
    (pow_dvd_pow (2:ℕ) (show 4≤ k by omega)) _
  rw [e] at m
  have r : 16∣v := by
    change (16:ℕ) ∣ 17175641680+1162261467*v at m
    omega
  obtain ⟨t,rfl⟩:=r
  have b : 2^k*x=1+129140163*(27^0*(133+2^4*3^2*t)) := by rw [e];ring
  obtain ⟨d,h,take⟩:=stay (b:=4) (by omega) b
  refine ⟨d,k,h,l,fun j => ?_⟩
  obtain ⟨v,hv⟩:=take j
  refine ⟨27^0*(133+2^4*3^2*v),⟨v,?_⟩,hv⟩
  ring

def Low (w : ℕ) : Prop := 128 ∣ 1+129140163*w

theorem residue (h : Low w) : ∃ t, w=21+128*t := by
  have m : 1+129140163*w ≡ 1+129140163*21 [MOD 128] := by
    change (1+129140163*w)%128=0
    exact Nat.mod_eq_zero_of_dvd h
  have q : w ≡ 21 [MOD 128] :=
    Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 128 129140163=1 by decide +kernel)
      (Nat.ModEq.add_left_cancel' 1 m)
  change w%128=21 at q
  exact ⟨w/128,(Nat.mod_add_div w 128).symm.trans (by rw [q])⟩

theorem clock2 (i : Inv P) (m : Low w) (e : 1+129140163*w=4*y) :
    F P (162*w) ↔ P (1+y) := by
  obtain ⟨t,r⟩:=residue m
  have p : P (602654095+3673320192*t) ↔ P (677985857+4132485216*t) :=
    contact (x:=⟨602654095,3673320192⟩) (y:=⟨677985857,4132485216⟩) (i:=7) (j:=4)
      i (by decide +kernel) t
  unfold F
  have eq : y=677985856+4132485216*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
    rw [←e,r]
    ring
  rw [show 1+177147*(162*w)=602654095+3673320192*t by rw [r];ring,
      show 1+y=677985857+4132485216*t by rw [eq];ring]
  exact p

theorem clock6 (i : Inv P) (m : Low w) (e : 1+129140163*w=64*y) :
    F P (27*w) ↔ P (1+y) := by
  obtain ⟨t,r⟩:=residue m
  have p : P (100442350+306110016*(2*t)) ↔ P (42374117+129140163*(2*t)) :=
    contact (x:=⟨100442350,306110016⟩) (y:=⟨42374117,129140163⟩) (i:=6) (j:=0)
      i (by decide +kernel) (2*t)
  unfold F
  have eq : y=42374116+129140163*(2*t) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<64 by decide)
    rw [←e,r]
    ring
  rw [show 1+177147*(27*w)=100442350+306110016*(2*t) by rw [r];ring,
      show 1+y=42374117+129140163*(2*t) by rw [eq];ring]
  exact p

theorem normalize (i : Inv P) (p : 0< m)
    (h : ∀ j : ℕ, P x ↔ P (1+2^(r+2*(m*j))*x)) : Track P x := by
  let a:=r/2
  rcases (show r=2*a ∨ r=2*a+1 by dsimp [a];omega) with e|e
  · refine ⟨m,1,a,p,fun j => (h j).trans ?_⟩
    rw [e,←Nat.mul_add]
    have t:=pair_pow i (a+m*j) x
    rw [pow_add (3:ℕ) a,Nat.mul_assoc (3^a)] at t
    exact t
  refine ⟨m,2,1+a,p,fun j => (h j).trans ?_⟩
  have b:=pair_pow i (a+m*j) (2*x)
  rw [show r+2*(m*j)=2*(a+m*j)+1 by omega,pow_succ,Nat.mul_assoc]
  apply b.trans
  rw [Nat.mul_left_comm (3^(a+m*j)) 2,pow_add 3 a, Nat.mul_assoc (3^a),pow_add 3 1,
      Nat.mul_assoc (3^1)]
  exact contact (x:=⟨1,2⟩) (y:=⟨2,3⟩) (i:=1) (j:=0) i (by decide +kernel)
    (3^a*(3^(m*j)*x))

theorem realize (i : Inv P) (q : Repeat S x) (b : r≤7)
    (f : ∀ w, S w → Low w → ∀ y, 1+129140163*w=2^r*y →
      (F P (729*w) ↔ P (1+y))) : Track P x := by
  obtain ⟨m,k,p,l,h⟩:=q
  apply normalize (r:=k-r) i p
  intro j
  obtain ⟨w,g,e⟩:=h j
  have a : Low w := by
    unfold Low
    rw [←e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (show 7≤ k+2*(m*j) by omega)) _
  have u : P x ↔ F P (729*w) := by
    unfold F
    rw [show 1+177147*(729*w)=2^(k+2*(m*j))*x by rw [e];ring]
    exact (double_pow i _ _).symm
  apply u.trans
  apply f w g a
  rw [←e,←Nat.mul_assoc (2^r),←pow_add,show r+(k-r+2*(m*j))=k+2*(m*j) by omega]

theorem via_vertical (i : Inv P) (q : Repeat S x)
    (h : ∀ w, S w → Low w → V P (27*w)) : Track P x := by
  apply realize (r:=6) i q (by decide)
  intro w g a y e
  have v:=h w g a
  unfold V at v
  rw [show 27*(27*w)=729*w by omega] at v
  exact v.symm.trans (clock6 i a e)

theorem via_gate (i : Inv P) (q : Repeat S x)
    (h : ∀ w, S w → Low w → AtE P (162*w)) : Track P x := by
  apply realize (r:=2) i q (by decide)
  intro w g a y e
  have v:=h w g a
  have f:=exchange i (243*w)
  rw [show 4*(243*w)=6*(162*w) by omega,show 3*(243*w)=729*w by omega] at f
  exact (Iff.trans v f).symm.trans (clock2 i a e)

theorem narrow (v : First w) (b : Low w) : ∃ t : ℕ, w=277+1152*t := by
  obtain ⟨j,e⟩:=v
  obtain ⟨z,t⟩:=residue b
  exact ⟨w/1152,by omega⟩

theorem single (i : Inv P) (u : x%3≠0)
    (h : ∀ t : ℕ, AtE P (162*(277+1152*t))) : Track P x := by
  apply via_gate i (first u)
  intro w a b
  obtain ⟨t,rfl⟩:=narrow a b
  exact h t

#print axioms expand
#print axioms stay
#print axioms rich
#print axioms first
#print axioms residue
#print axioms clock2
#print axioms clock6
#print axioms normalize
#print axioms realize
#print axioms via_vertical
#print axioms via_gate
#print axioms narrow
#print axioms single
end CollatzConjecture.Row314RelayTracks
