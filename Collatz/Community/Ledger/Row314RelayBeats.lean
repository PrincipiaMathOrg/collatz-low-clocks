import Collatz.Community.Ledger.Row314RelayPositive
import Collatz.Community.Ledger.WalletPairedAll

/-!
Move through the trit powers in any positive stride. Compatible
affine forms agree synchronously at some member of that sequence
for every odd input. This uses the paired word theorem pointwise.
-/
namespace CollatzConjecture.Row314RelayBeats

open Row314CriticalTransfer (Inv)
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible)
open OneFamilyChainEndToEnd (label_iterate)
open Row314RelayPositive (pow_mod_three)
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

variable {P : ℕ → Prop} {x y b m n r d : ℕ}

def Liftable (b d : ℕ) := ∃ u : ℕ, b=1+2^d*u ∧ u%2=1

theorem square (h : Liftable b d) (l : 2≤ d) : Liftable (b^2) (d+1) := by
  obtain ⟨u,rfl,o⟩:=h
  obtain ⟨a,rfl⟩ : ∃ a, d=a+2 := ⟨d-2,by omega⟩
  refine ⟨u+2^(a+1)*u^2,?_,?_⟩
  · rw [pow_add 2 a 2,pow_succ (2:ℕ) a,show a+2+1=a+3 by omega,pow_add 2 a 3]
    ring
  rw [pow_succ' (2:ℕ) a,Nat.mul_assoc]
  omega

theorem powers (h : Liftable b d) (l : 2≤ d) (n : ℕ) :
    Liftable (b^(2^n)) (d+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ (2:ℕ) n,pow_mul,←Nat.add_assoc d n 1]
    exact square ih (by omega)

theorem odd (h : Liftable b d) (l : 2≤ d) (a : x%2=1) (j : ℕ) :
    (b^j*x)%2=1 := by
  have q : b%2=1 := by
    obtain ⟨u,e,_⟩:=h
    obtain ⟨r,rfl⟩ : ∃ r, d=r+1 := ⟨d-1,by omega⟩
    rw [pow_succ',Nat.mul_assoc] at e
    omega
  induction j with
  | zero => simpa using a
  | succ j ih => rw [pow_succ',Nat.mul_assoc,Nat.mul_mod,q,ih]

theorem lift_bits (h : Liftable b d) (l : 2≤ d) (a : x%2=1)
    (n r : ℕ) (w : r<2^n) :
    ∃ j t, b^j*x=x+2^d*(r+2^n*t) := by
  induction n generalizing r with
  | zero =>
    have e : r=0 := by rw [pow_zero] at w;omega
    exact ⟨0,0,by simp [e]⟩
  | succ n ih =>
    rw [pow_succ] at w
    obtain ⟨z,f,g,q⟩ : ∃ z f, z<2^n ∧ r=z+2^n*f ∧ f≤1 := by
      by_cases s : r<2^n
      · exact ⟨r,0,s,by simp,by decide⟩
      exact ⟨r-2^n,1,by omega,by simp only [mul_one];omega,by decide⟩
    obtain ⟨e,small⟩:=q
    obtain ⟨j,t,c⟩:=ih z g
    have finish (k u : ℕ) (y : b^k*x=x+2^d*(z+2^n*u)) (p : u%2=f) :
        ∃ k t, b^k*x=x+2^d*(r+2^(n+1)*t) := by
      obtain ⟨v,s⟩ : ∃ v, u=f+2*v := ⟨u/2,by omega⟩
      refine ⟨k,v,?_⟩
      rw [y,e,s,pow_succ (2:ℕ) n]
      ring
    by_cases ok : t%2=f
    · exact finish _ _ c ok
    obtain ⟨u,v,p⟩:=powers h l n
    have parity : (u*(b^j*x))%2=1 := by rw [Nat.mul_mod,p,odd h l a j]
    refine finish (2^n+j) (t+u*(b^j*x)) ?_ (by omega)
    rw [pow_add 2 d n] at v
    rw [pow_add b,v,Nat.mul_assoc (1+2^d*2^n*u)]
    calc
      _ = b^j*x+2^d*2^n*(u*(b^j*x)) := by ring
      _ = (x+2^d*(z+2^n*t))+2^d*2^n*(u*(b^j*x)) :=
        congrArg (fun y => y+2^d*2^n*(u*(b^j*x))) c
      _ = _ := by ring

theorem suitable (p : 0< m) : ∃ d, 2≤ d ∧ Liftable (9^m) d := by
  have l : 1<9^m := one_lt_pow₀ (by decide : (1:ℕ)<9) p.ne'
  have e : 9^m%4=1 := by
    clear l p
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ];omega
  obtain ⟨j,u,o,g⟩:=Nat.exists_eq_two_pow_mul_odd (show (9^m-1)/4≠0 by omega)
  refine ⟨2+j,by omega,u,?_,Nat.odd_iff.mp o⟩
  rw [pow_add,Nat.mul_assoc,←g]
  change 9^m=1+4*((9^m-1)/4)
  omega

theorem hit {p q : Arm} (h : Compatible p q) (a : 0< m) (o : x%2=1) :
    ∃ j k : ℕ, shortcutStep^[k] (val p (3^(m*j)*x))=
                shortcutStep^[k] (val q (3^(m*j)*x)) := by
  obtain ⟨d,l,c⟩:=suitable a
  obtain ⟨k,r,u,w⟩:=WalletPairedAll.every h d x 1 (by decide)
  obtain ⟨j,v,e⟩:=lift_bits c l o k r u
  refine ⟨2*j,k+d,?_⟩
  rw [show (3:ℕ)^(m*(2*j))=(9^m)^j by
        rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_mul]
        rw [Nat.mul_left_comm m 2 j],e]
  simpa only [mul_one] using w v

theorem agree (i : Inv P) (a : 0< m) (o : x%2=1) (u v A B : ℕ) :
    ∃ j : ℕ, P (u+3^A*(3^(m*j)*x)) ↔ P (v+3^B*(3^(m*j)*x)) := by
  let p : Arm:=⟨u,3^A,Nat.odd_iff.mpr (pow_mod_three A)⟩
  let q : Arm:=⟨v,3^B,Nat.odd_iff.mpr (pow_mod_three B)⟩
  have c : Compatible p q := ⟨B,A,Nat.mul_comm _ _⟩
  obtain ⟨j,k,e⟩:=hit c a o
  have t:=label_iterate i k (val p (3^(m*j)*x))
  rw [e] at t
  exact ⟨j,t.trans (label_iterate i k (val q (3^(m*j)*x))).symm⟩

theorem constant (i : Inv P) (a : 0< m) (o : x%2=1)
    (u v A B : ℕ)
    (s : ∀ j, P (u+3^A*x) ↔ P (u+3^A*(3^(m*j)*x)))
    (t : ∀ j, P (v+3^B*x) ↔ P (v+3^B*(3^(m*j)*x))) :
    P (u+3^A*x) ↔ P (v+3^B*x) := by
  obtain ⟨j,e⟩:=agree i a o u v A B
  exact (s j).trans (e.trans (t j).symm)

#print axioms square
#print axioms powers
#print axioms odd
#print axioms lift_bits
#print axioms suitable
#print axioms hit
#print axioms agree
#print axioms constant
end CollatzConjecture.Row314RelayBeats
