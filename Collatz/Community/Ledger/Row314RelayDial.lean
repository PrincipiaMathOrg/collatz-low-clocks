import Collatz.Community.Ledger.Row314RelayTwin

/-!
Finite rotation with a prescribed trit and clock phase. For a unit x
one of 28+4j or 35+4j works, with 0 ≤ j < 3^17. The prescribed trit
selects the direction of the auxiliary column independently of x.
-/
namespace CollatzConjecture.Row314RelayDial
open Row314RelayTwin (binomial)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000
set_option exponentiation.threshold 8192

variable {x y e n z j w a : ℕ}

theorem growth (n : ℕ) :
    ∃ u : ℕ, 16^(3^n)=1+3^(n+1)*u ∧ u%3=2 := by
  obtain ⟨v,c,p⟩:=binomial n
  refine ⟨2*v+3^(n+1)*v^2,?_,?_⟩
  · rw [show (16:ℕ)^(3^n)=(4^(3^n))^2 by
          rw [←pow_mul,Nat.mul_comm _ 2,pow_mul] <;> rfl,c]
    ring
  rw [pow_succ' 3 n,Nat.mul_assoc]
  omega

theorem spin (x : ℕ) (hx : x%3=1) (n : ℕ) :
    ∃ j v : ℕ, j<3^n ∧ 16^j*x=1+3^(n+1)*v := by
  induction n with
  | zero => exact ⟨0,x/3,by decide,by simp only [pow_zero,one_mul];omega⟩
  | succ n ih =>
    obtain ⟨k,z,l,r⟩:=ih
    obtain ⟨u,w,v⟩:=growth n
    let m:=3^(n+1)
    have mv : m%3=0 := by unfold m;rw [pow_succ];omega
    have shift (j y : ℕ) (eq : 16^j*x=1+m*y) :
        ∃ b : ℕ, 16^(3^n+j)*x=1+m*b ∧ b%3=(y+2)%3 := by
      refine ⟨u+y+m*u*y,?_,?_⟩
      · rw [pow_add,w,Nat.mul_assoc,eq]
        unfold m
        ring
      have d : (m*u*y)%3=0 := by rw [Nat.mul_assoc,Nat.mul_mod,mv,Nat.zero_mul]
      omega
    have finish (j y : ℕ) (b : j<3^n*3) (eq : 16^j*x=1+m*y) (e : y%3=0) :
        ∃ j v : ℕ, j<3^(n+1) ∧ 16^j*x=1+3^(n+1+1)*v := by
      refine ⟨j,y/3,by rwa [pow_succ],?_⟩
      rw [pow_succ 3 (n+1),Nat.mul_assoc,show 3*(y/3)=y by omega]
      exact eq
    obtain ⟨a,h,s⟩:=shift k z r
    obtain ⟨b,g,t⟩:=shift _ _ h
    by_cases z0 : z%3=0
    · exact finish k z (by omega) r z0
    by_cases a0 : a%3=0
    · exact finish (3^n+k) a (by omega) h a0
    exact finish (3^n+(3^n+k)) b (by omega) g (by omega)

theorem target (p : x%3=1) (q : y%3=1) (l : y≤ x) (n : ℕ) :
    ∃ j v : ℕ, j<3^n ∧ 16^j*x=y+3^(n+1)*v := by
  obtain ⟨e,_,_,c⟩:=spin y q n
  have m (k : ℕ) : 16^k%3=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ];omega
  have z : 16^e*x%3=1 := by rw [Nat.mul_mod,m,p]
  obtain ⟨j,_,u,h⟩:=spin _ z n
  rw [Nat.mul_left_comm] at h
  have a : 16^e*y ≡ 16^e*(16^j*x) [MOD 3^(n+1)] := by
    change (16^e*y)%3^(n+1)=(16^e*(16^j*x))%3^(n+1)
    rw [c,h,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  have d : Nat.Coprime (3^(n+1)) (16^e) :=
    ((by decide : Nat.Coprime 3 16).pow_left _).pow_right _
  have v : y ≡ 16^j*x [MOD 3^(n+1)] := Nat.ModEq.cancel_left_of_coprime d a
  have b:=l.trans (Nat.le_mul_of_pos_left x (by positivity : 0<16^j))
  obtain ⟨t,g⟩:=(Nat.modEq_iff_dvd' b).mp v
  exact ⟨j,t,u,by omega⟩

def Rot (a w : ℕ) := w%8192=3349 ∧ w%3=a

theorem low (c : 8192 ∣ 1+129140163*w) : w%8192=3349 := by
  have m : 1+129140163*w ≡ 1+129140163*3349 [MOD 8192] := by
    change (1+129140163*w)%8192=0
    exact Nat.mod_eq_zero_of_dvd c
  exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 8192 129140163=1 by decide +kernel)
    (Nat.ModEq.add_left_cancel' 1 m)

theorem choose_rot (p : (2^e*x)%3=1) (l : 28≤ e) (r : a=1 ∨ a=2) :
    ∃ j w : ℕ, j<129140163 ∧ Rot a w ∧ 2^(e+4*j)*x=1+129140163*w := by
  have b : 1+129140163*a≤2^e*x := by
    have f:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) l
    have z : 0< x := by
      by_contra! h
      rw [show x=0 by omega,mul_zero] at p
      omega
    have g:=f.trans (Nat.le_mul_of_pos_right (2^e) z)
    change 268435456≤2^e*x at g
    omega
  have c : (1+129140163*a)%3=1 := by
    rw [Nat.add_mod,Nat.mul_mod,show (129140163:ℕ)%3=0 by decide +kernel,zero_mul]
    rfl
  obtain ⟨j,v,u,q⟩:=target p c b 17
  have z : 2^(e+4*j)*x=1+129140163*(a+3*v) := by
    rw [pow_add,pow_mul 2 4,Nat.mul_comm (2^e),Nat.mul_assoc]
    change 16^j*(2^e*x)=_
    rw [q]
    ring
  refine ⟨j,a+3*v,u,⟨low ?_,by omega⟩,z⟩
  rw [←z]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (show 13≤ e+4*j by omega)) _

theorem one (p : x%3=1) (r : a=1 ∨ a=2) :
    ∃ j w : ℕ, j<129140163 ∧ Rot a w ∧ 2^(28+4*j)*x=1+129140163*w := by
  refine choose_rot ?_ (by decide) r
  rw [Nat.mul_mod,p]
  decide +kernel

theorem two (p : x%3=2) (r : a=1 ∨ a=2) :
    ∃ j w : ℕ, j<129140163 ∧ Rot a w ∧ 2^(35+4*j)*x=1+129140163*w := by
  refine choose_rot ?_ (by decide) r
  rw [Nat.mul_mod,p]
  decide +kernel

#print axioms growth
#print axioms spin
#print axioms target
#print axioms low
#print axioms choose_rot
#print axioms one
#print axioms two
end CollatzConjecture.Row314RelayDial
