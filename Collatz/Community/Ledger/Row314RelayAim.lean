import Collatz.Community.Ledger.Row314RelayAlign

/-!
A prescribed arithmetic progression can absorb every rotation.
The only binary condition on its base a is a = 5 mod 8.
-/
namespace CollatzConjecture.Row314RelayAim
open Row314RelayPositive (unit_pow)
open Row314RelayTwin (rotate)
set_option maxRecDepth 38000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

variable {a x y : ℕ}

theorem binary_step (n : ℕ) : ∃ v : ℕ, 729^(2^n)=1+2^(n+3)*v ∧ v%2=1 := by
  induction n with
  | zero => exact ⟨91,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨v,e,h⟩:=ih
    refine ⟨v+2^(n+2)*v^2,?_,?_⟩
    · rw [pow_succ (2:ℕ) n,pow_mul,e,show n+1+3=n+2+2 by omega,
        show n+3=n+2+1 by omega,pow_add 2 (n+2) 2,pow_succ (2:ℕ) (n+2)]
      ring
    rw [pow_succ' (2:ℕ) (n+1),Nat.mul_assoc]
    omega

theorem binary_turn (h : x%8=7) (n : ℕ) :
    ∃ j v : ℕ, 1+729^j*x=2^(n+3)*v := by
  induction n with
  | zero => exact ⟨0,x/8+1,by simp only [pow_zero,one_mul];change 1+x=8*(x/8+1);omega⟩
  | succ n ih =>
    obtain ⟨j,v,e⟩:=ih
    have odd : (729^j*x)%2=1 := by
      have g:=e
      rw [pow_succ' (2:ℕ) (n+2),Nat.mul_assoc] at g
      omega
    by_cases p : v%2=0
    · refine ⟨j,v/2,?_⟩
      rw [show n+1+3=n+3+1 by omega,pow_succ (2:ℕ) (n+3),Nat.mul_assoc,
          show 2*(v/2)=v by omega]
      exact e
    obtain ⟨u,b,o⟩:=binary_step n
    have r : (729^j*x*u)%2=1 := by rw [Nat.mul_mod,odd,o]
    obtain ⟨w,z⟩ : ∃ w, v+729^j*x*u=2*w := ⟨(v+729^j*x*u)/2,by omega⟩
    refine ⟨j+2^n,w,?_⟩
    rw [pow_add,b,show n+1+3=n+3+1 by omega,pow_succ (2:ℕ) (n+3)]
    calc
      _ = (1+729^j*x)+2^(n+3)*(729^j*x*u) := by ring
      _ = _ := by rw [e,←Nat.mul_add,z,Nat.mul_assoc (2^(n+3)) 2 w]

theorem turn_to (p : x%3≠0) (q : y%3=1) (L n : ℕ) :
    ∃ k v : ℕ, L≤ k ∧ 2^k*x=y+3^(n+1)*v := by
  obtain ⟨e,f,c⟩:=rotate y q n
  let b:=Nat.log 2 y+1+L
  have z : 4^e*(2^b*x)%3≠0 := by
    rw [show (4:ℕ)^e=2^(2*e) by rw [pow_mul] <;> rfl,←Nat.mul_assoc,←pow_add]
    exact unit_pow p _
  obtain ⟨_,a⟩:=Row314RelayAlign.turn n
  obtain ⟨j,_,r,h⟩:=a _ z
  let k:=j+b
  have l : L≤ k := by dsimp [k,b];omega
  have u : y≤2^k*x :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) y).le.trans
      ((Nat.pow_le_pow_right (by decide) (show Nat.log 2 y+1≤ k by dsimp [k,b];omega)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0< x)))
  rw [Nat.mul_left_comm,←Nat.mul_assoc (2^j),←pow_add] at h
  have m : 4^e*y ≡ 4^e*(2^k*x) [MOD 3^(n+1)] := by
    change (4^e*y)%3^(n+1)=(4^e*(2^(j+b)*x))%3^(n+1)
    rw [c,h,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  have d : Nat.Coprime (3^(n+1)) (4^e) :=
    ((by decide : Nat.Coprime 3 4).pow_left _).pow_right _
  have v : y ≡ 2^k*x [MOD 3^(n+1)] := Nat.ModEq.cancel_left_of_coprime d m
  obtain ⟨w,z⟩:=(Nat.modEq_iff_dvd' u).mp v
  exact ⟨k,w,l,by omega⟩

theorem aim (h : a%8=5) (b g L : ℕ) (u : x%3≠0) :
    ∃ p k t : ℕ, L≤ k ∧ 2^k*x=1+129140163*(27^p*(a+2^b*3^g*t)) := by
  obtain ⟨j,v,c⟩:=binary_turn (show 129140163*a%8=7 by omega) b
  let p:=2*j
  let r:=17+3*p
  have s : 3^r=129140163*27^p := by
    dsimp [r]
    rw [pow_add,pow_mul] <;> rfl
  have q : 1+3^r*a=2^(b+3)*v := by
    rw [s,show (27:ℕ)^p=729^j by dsimp [p];rw [pow_mul] <;> rfl,
        Nat.mul_comm 129140163, Nat.mul_assoc]
    exact c
  have m : (1+3^r*a)%3=1 := by
    rw [show r=16+3*p+1 by dsimp [r];omega,pow_succ',Nat.mul_assoc]
    omega
  obtain ⟨k,w,l,e⟩:=turn_to u m (L+b) (16+3*p+g)
  rw [show 16+3*p+g+1=r+g by dsimp [r];omega] at e
  have big : 2^b ∣ 2^k*x := dvd_mul_of_dvd_left
    (pow_dvd_pow 2 (show b≤ k by omega)) _
  have small : 2^b ∣ 1+3^r*a := by
    rw [q]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have d : 2^b ∣ 3^(r+g)*w := by
    rw [e] at big
    exact (Nat.dvd_add_iff_right small).mpr big
  have t : Nat.Coprime (2^b) (3^(r+g)) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨z,rfl⟩:=t.dvd_of_dvd_mul_left d
  refine ⟨p,k,z,by omega,?_⟩
  rw [e,pow_add 3 r g,s]
  ring

#print axioms binary_step
#print axioms binary_turn
#print axioms turn_to
#print axioms aim
end CollatzConjecture.Row314RelayAim
