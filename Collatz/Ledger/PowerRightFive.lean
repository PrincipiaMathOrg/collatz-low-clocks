import Collatz.Ledger.PowerBridgePorts

/-!
# Arbitrary entries to the negative five-cycle on the right

The price is charged on the actual index remaining after complete
signed laps. Such an index may exceed the old right buyer's limit.
-/
namespace CollatzConjecture.PowerRightFive
open PowerSignedEntry (Cycle atTime odds)
open PowerSignedLifts (Entry need level height size)
open PowerBridgePorts (Port Test covered)
open PowerCofactorJoins (B left right)
open PowerDoorTree (grade gradeL gradeR)
open PowerRightReserve (rank cap capL capR)
open PowerNormalizedDoors (Kind)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private contact from Collatz.Ledger.PowerSignedLifts
set_option maxHeartbeats 4600000
set_option maxRecDepth 62000

variable {P : ℕ → Prop} {m H z w u x a : ℕ}

def Five (m z H : ℕ) := ∃ a, atTime a m=5 ∧ a≤H ∧ 63≤level H a 3 2 m z

theorem cycle : Cycle 5 3 2 := .inr (.inl ⟨rfl,rfl,rfl⟩)

theorem entry (f : Five m z H) : Entry m z H := by
  obtain ⟨a,h,k,b⟩:=f
  exact ⟨a,5,3,2,cycle,h,k,b⟩

theorem charge (k : 63≤a) (b : a≤H+1) (j : z<2)
    (e : 2^H*w≤4*(3^42*u)) : 2^(a-63)*(3^z*w)≤2048*u := by
  have l : 3^z≤3 := by
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;> decide
  have r : 2^a*w ≤ 2* (2^H*w) := by
    have q:=Nat.mul_le_mul_right w (Nat.pow_le_pow_right (show 0<2 by decide) b)
    rw [pow_succ',mul_assoc] at q
    exact q
  have h:=Nat.mul_le_mul_right (2^a*w) l
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 63)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le k,mul_left_comm]
  omega

theorem port (f : Five m z H) (small : z≤1) (p : 0<w) (e : x+m=2^H*(3^z*w))
    (h : 2^H*w≤4*(3^42*u)) : Port (2048*u) w x := by
  obtain ⟨a,b,k,t⟩:=f
  have l:=height cycle b k small
  have g:=contact cycle b k t p e
  refine Port.five (k:=level H a 3 2 m z-63) (m:=(odds a m+z)%2) ?_
    (charge t (by omega) (Nat.mod_lt _ (by decide)) h)
  unfold B
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le t]
  exact g

#print axioms port

private theorem lift3 (n : ℕ) (p : 9≤n) (m : ℕ) :
    3*n-25+(3*m+10)=3*(n-5+m) := by omega

theorem both (p : 0<u) (q : 0<w) (f : Five m 0 H) (g : Five (3*m+10) 1 H)
    (e : 3^42*u-5+m=2^H*w) : Test (right u) := by
  have a:=(size (entry f)).2
  have b:=Nat.le_mul_of_pos_right (2^H) q
  have h : 2^H*w≤4*(3^42*u) := by omega
  refine ⟨.R,u,rfl,p,w,q,?_,?_⟩
  · change Port (2048*u) w (3^42*u-5)
    exact port f (by decide) q (by rw [pow_zero,one_mul];exact e) h
  change Port (2048*u) w (3*(3^42*u)-25)
  have big : 9≤3^42*u := le_trans (by decide : 9≤3^42) (Nat.le_mul_of_pos_right _ p)
  have e2 : 3*(3^42*u)-25+(3*m+10)=2^H*(3^1*w) := by
    rw [lift3 _ big,e,pow_one,mul_left_comm (2^H) 3 w]
  exact port g (by decide) q e2 h

#print axioms both

theorem paid (p : 0<u) (q : 0<w) (f : Five m 0 H) (g : Five (3*m+10) 1 H)
    (e : 3^42*u-5+m=2^H*w) (i : Inv P) (l : Below rank P (right u)) : Q P (right u) :=
  covered (both p q f g e) i l

/-- A whole class with centres -10 and -40. -/
theorem negative (p : 0<u) (q : 0<w) (h : 66≤H)
    (e : 3^42*u+5=2^H*w) : Test (right u) := by
  have a : Five 10 0 H := by
    refine ⟨1,by decide,by omega,?_⟩
    change 63≤H-1+0
    omega
  have b : Five 40 1 H := by
    refine ⟨3,by decide,by omega,?_⟩
    change 63≤H-3+0
    omega
  exact both p q a b (by rw [←e];clear e;omega)

#print axioms negative

private theorem fees (v : ℕ) (p : 0<u) (z : 0<v) (e : 3^42*u=6+2^62*v) :
    9*right u<8*left v ∧ 8*left v<36864*right u := by
  have b : 20*u<v ∧ v<30*u := by
    constructor <;> linarith only [p,e]
  clear e
  unfold left right
  omega

/-- For the mixed centre +1,-7 the exact post-lap B index is
2^(H-62) w. The old grade cannot directly pay even its left edge. -/
theorem old_short (p : 0<u) (q : 0<w) (h : 62≤H)
    (e : 3^42*u=6+2^H*w) :
    grade (right u)<grade (left (2^(H-62)*w)) ∧
      cap (left (2^(H-62)*w))<cap (right u) := by
  have f : 0<2^(H-62)*w := by positivity
  have a : 2^H*w=2^62*(2^(H-62)*w) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]
  rw [gradeR p,gradeL f,capL f,capR p]
  exact fees _ p f (e.trans (congrArg (6+·) a))

#print axioms charge
#print axioms paid
#print axioms old_short
end CollatzConjecture.PowerRightFive
