import Collatz.Ledger.PowerCofactorRank
import Collatz.Ledger.PowerSignedEntry

/-!
# Uniform lifting at any signed integer centre with two certified entries

The signed entry clocks are independent, as are the two cycle types.
After reversing full cycles, only an exponent smaller than the number
of odd steps in that cycle remains. Both resulting powers are affordable
at the original buyer. The theorem assumes the entries, never that all
negative trajectories are known to reach one of these cycles.
-/
namespace CollatzConjecture.PowerSignedLifts
open PowerSignedEntry (Cycle atTime odds)
open PowerCofactorRank (X Y line Cut Eligible rank)
open PowerCofactorPaths (Fits Door)
open PowerCofactorJoins (A B C)
open Row314SmallerTransfers (Meets)
open Row314CriticalTransfer (Active Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 8192

def need (r : ℕ) : ℕ := if r=1 then 40 else if r=5 then 63 else 67

def level (H a p i m z : ℕ) := H-a+p*((odds a m+z)/i)

def Entry (m z H : ℕ) := ∃ a r p i, Cycle r p i ∧ atTime a m=r ∧
  a ≤ H ∧ need r ≤ level H a p i m z

variable {m z H a r p i u t x v N : ℕ} {P : ℕ → Prop}

theorem sufficient (c : Cycle r p i) (h : atTime a m=r)
    (k : a+67 ≤ H) (z : ℕ) : Entry m z H := by
  refine ⟨a,r,p,i,c,h,by omega,?_⟩
  unfold need level
  split_ifs <;> omega

theorem height (c : Cycle r p i) (h : atTime a m=r) (k : a ≤ H) (s : z ≤ 1) :
    level H a p i m z ≤ H+z := by
  have b := PowerSignedEntry.bound c h
  unfold level
  rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem size (f : Entry m 0 H) : 40 ≤ H ∧ 4*m ≤ 2^H := by
  obtain ⟨a,r,p,i,c,h,k,t⟩:=f
  have bound := height c h k (show 0 ≤ 1 by decide)
  have l : 40 ≤ level H a p i m 0 :=
    le_trans (show 40 ≤ need r by unfold need; split_ifs <;> omega) t
  have add : a+7 ≤ H+odds a m := by
    unfold level at l
    rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have higher := Nat.pow_le_pow_right (show 0<2 by decide) add
  rw [pow_add,pow_add] at higher
  have s:=PowerSignedEntry.scaled a m
  rw [h] at s
  have small : r ≤ 17 := by rcases c with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide
  have q:=s.trans (Nat.mul_le_mul_left _ small)
  refine ⟨by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (odds a m))
  rw [Nat.mul_left_comm (2^(odds a m)) 4, Nat.mul_comm (2^(odds a m)) (2^H)]
  omega

private theorem contact (c : Cycle r p i) (h : atTime a m=r) (k : a ≤ H)
    (s : need r ≤ level H a p i m z) (up : 0<u) (e : x+m=2^H*(3^z*u)) :
    Meets x (2^(level H a p i m z)*(3^((odds a m+z)%i)*u)-r) := by
  let q := (odds a m+z)/i
  let j := (odds a m+z)%i
  let D := level H a p i m z
  have base : r ≤ 2^D := by
    have n : 40 ≤ D := le_trans (show 40 ≤ need r by unfold need; split_ifs <;> omega) s
    have w:=Nat.pow_le_pow_right (show 0<2 by decide) n
    rcases c with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega
  have d : x+m=2^a*(2^(H-a)*(3^z*u)) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le k]
    exact e
  have f := PowerSignedEntry.lift d
  rw [h] at f
  have g : (2^D*(3^j*u)-r)+r=2^(p*q)*(2^(H-a)*(3^j*u)) := by
    rw [Nat.sub_add_cancel (base.trans (Nat.le_mul_of_pos_right _ (by positivity : 0<3^j*u)))]
    change 2^(H-a+p*q)*(3^j*u)=_
    rw [pow_add]
    ring
  have b:=PowerSignedEntry.lift g
  obtain ⟨z1,z2⟩:=PowerSignedEntry.laps c q
  rw [z1,z2] at b
  refine ⟨a,p*q,?_⟩
  apply Nat.add_right_cancel (m:=r)
  rw [f,b]
  have eq : 3^(odds a m)*3^z=3^(i*q)*3^j := by
    rw [←pow_add,←pow_add, add_comm (i*q)]
    exact congrArg (fun n : ℕ => 3^n) (Nat.mod_add_div (odds a m+z) i).symm
  calc
    _ = 3^(odds a m)*3^z*(2^(H-a)*u) := by ring
    _ = _ := by rw [eq]; ring

private theorem classify (c : Cycle r p i) (s : need r ≤ N) (b : 2^N*u ≤ v)
    (l : z < i) (e : Meets x (2^N*(3^z*u)-r)) : Fits v u x := by
  rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · change 40 ≤ N at s
    have zz : z=0 := by omega
    refine ⟨N-40,z,.inl ⟨?_,?_⟩⟩
    · unfold A
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le s]
      exact e
    rw [zz,add_zero,←mul_assoc,←pow_add,Nat.add_sub_of_le s]
    exact b
  · change 63 ≤ N at s
    refine ⟨N-63,z,.inr (.inl ⟨?_,?_⟩)⟩
    · unfold B
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le s]
      exact e
    rw [Nat.div_eq_of_lt l,mul_zero,add_zero,←mul_assoc,←pow_add,Nat.add_sub_of_le s]
    exact b
  change 67 ≤ N at s
  refine ⟨N-67,z,.inr (.inr ⟨?_,?_⟩)⟩
  · unfold C
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le s]
    exact e
  rw [Nat.div_eq_of_lt l,mul_zero,add_zero,←mul_assoc,←pow_add,Nat.add_sub_of_le s]
  exact b

theorem fits (f : Entry m z H) (small : z ≤ 1) (up : 0<u)
    (e : x+m=2^H*(3^z*u)) (room : 2^(H+1)*u ≤ v) : Fits v u x := by
  obtain ⟨a,r,p,i,c,h,k,t⟩:=f
  have hi := (height c h k small).trans (Nat.add_le_add_left small H)
  have enough := (Nat.mul_le_mul_right u
    (Nat.pow_le_pow_right (show 0<2 by decide) hi)).trans room
  have pos : 0 < i := by rcases c with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide
  exact classify c t enough (Nat.mod_lt _ pos) (contact c h k t up e)

theorem both (f : Entry m 0 H) (g : Entry (3*m+2) 1 H)
    (up : 0<u) (e : X t+m=2^H*u) :
    2^43 ≤ line t ∧ Fits (line t) u (X t) ∧ Fits (line t) u (Y t) := by
  obtain ⟨high,l⟩:=size f
  have b:=Nat.le_mul_of_pos_right (2^H) up
  have a:=Nat.pow_le_pow_right (show 0<2 by decide) high
  have h : 14*X t ≤ line t := by unfold X line; omega
  have room : 2^(H+1)*u ≤ line t := by rw [pow_succ',mul_assoc]; omega
  refine ⟨by omega,fits f (by decide) up ?_ room,fits g (by decide) up ?_ room⟩
  · simpa using e
  rw [pow_one,Nat.mul_left_comm,←e]
  unfold X Y
  omega

theorem uniform (f : Entry m 0 H) (g : Entry (3*m+2) 1 H)
    (off : ¬Door (line t)) (hit : 2^H ∣ X t+m) : Cut (line t) := by
  obtain ⟨u,e⟩:=hit
  have up : 0<u := by
    by_contra h
    rw [show u=0 by omega,mul_zero] at e
    unfold X at e
    omega
  obtain ⟨b,h,k⟩:=both f g up e
  exact PowerCofactorRank.normalized ⟨b,off⟩ up h k

theorem no_door (f : Entry m 0 H) (away : m%4≠3) (hit : 2^H ∣ X t+m) :
    ¬Door (line t) := by
  intro h
  have p:=(PowerCofactorRank.target h).1
  have r : 4 ∣ X t+m := dvd_trans (show 2^2 ∣ 2^H from pow_dvd_pow 2
    (le_trans (by decide : 2 ≤ 40) (size f).1)) hit
  unfold X at r
  unfold line at p
  omega

theorem cylinder {a' r' p' i' : ℕ} (c : Cycle r p i) (h : atTime a m=r)
    (c' : Cycle r' p' i') (h' : atTime a' (3*m+2)=r')
    (away : m%4≠3) (depth : max a a'+67 ≤ H) (hit : 2^H ∣ X t+m)
    (inv : Inv P) (low : Below rank P (line t)) : Q P (line t) := by
  have f:=sufficient c h (show a+67 ≤ H by omega) 0
  have g:=sufficient c' h' (show a'+67 ≤ H by omega) 1
  exact PowerCofactorRank.pay (uniform f g (no_door f away hit) hit)
    (by unfold Row314CriticalTransfer.Valid line; constructor <;> omega) inv low

theorem excluded (a : Active rank (line t)) (f : Entry m 0 H) (g : Entry (3*m+2) 1 H)
    (off : ¬Door (line t)) : ¬2^H ∣ X t+m :=
  fun hit => PowerBoundaryRank.Plan.outside (S:=PowerCofactorRank.plan) a (uniform f g off hit)

#print axioms height
#print axioms size
#print axioms fits
#print axioms both
#print axioms uniform
#print axioms cylinder
#print axioms excluded
end CollatzConjecture.PowerSignedLifts
