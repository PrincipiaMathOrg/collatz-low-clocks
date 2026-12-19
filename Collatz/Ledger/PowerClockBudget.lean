import Collatz.Ledger.PowerDoorOrder

/-!
# Signed entry after independent ordinary clocks, with arbitrary trit counts

Either arm may first move to any ordinary relative. The effective bill
at this new position is bounded both by the full displacement and by
36 times the displacement divided by the signed centre's magnitude.
The funding test always uses the original caller.
-/
namespace CollatzConjecture.PowerClockBudget
open PowerSignedEntry (Cycle atTime odds)
open PowerSignedLifts (level need Entry)
open PowerCofactorRank (X Y line)
open PowerCofactorPaths (Door Supply Fits)
open PowerDoorOrder (rank valid)
open Row314SmallerTransfers (Meets)
open Row314CriticalTransfer (Active Inv Valid)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private classify contact from Collatz.Ledger.PowerSignedLifts
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 2600000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {H z a m r p i x u v t d y f g k b : ℕ} {P : ℕ → Prop}

private theorem compare (c : Cycle r p i) (l : a ≤ H)
    (h : 2^(p*odds a m)*f^i ≤ 2^(i*a)*g^i) (z : ℕ) :
    2^(level H a p i m z)*f ≤ (2^H*3^z)*g := by
  have nz : i≠0 := by rcases c with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide
  have ex : level H a p i m z*i+i*a ≤ H*i+p*z+p*odds a m := by
    unfold level
    rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have pow : 2^(p*z) ≤ (3^z)^i := by
    have e : 2^p ≤ (3:ℕ)^i := by
      rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
    rw [←pow_mul (3:ℕ),Nat.mul_comm z,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left e _
  apply (Nat.pow_le_pow_iff_left nz).mp
  rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (i*a))
  calc
    _ = 2^(level H a p i m z*i+i*a)*f^i := by rw [pow_add]; ring
    _ ≤ 2^(H*i+p*z+p*odds a m)*f^i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ex)
    _ = (2^(H*i)*2^(p*z))*(2^(p*odds a m)*f^i) := by rw [pow_add,pow_add]; ring
    _ ≤ (2^(H*i)*(3^z)^i)*(2^(i*a)*g^i) := Nat.mul_le_mul (Nat.mul_le_mul_left _ pow) h
    _ = _ := by ring

theorem costs (c : Cycle r p i) (h : atTime a m=r) (l : a ≤ H)
    (e : x+m=2^H*(3^z*u)) :
    2^(level H a p i m z)*u ≤ x+m ∧
    2^(level H a p i m z)*u*m ≤ 36*(x+m) := by
  have f:=compare (f:=1) (g:=1) (m:=m) c l
    (by simpa using Nat.pow_le_pow_right (by decide : 0<2) (PowerSignedEntry.bound c h)) z
  have g:=compare c l (PowerSignedBudget.saving c h) z
  rw [e,←mul_assoc]
  simp only [Nat.mul_one] at f
  refine ⟨Nat.mul_le_mul_right _ f,?_⟩
  calc
    _ = 2^(level H a p i m z)*m*u := by ring
    _ ≤ 2^H*3^z*36*u := Nat.mul_le_mul_right _ g
    _ = _ := by ring

theorem small (f : Entry m z H) (up : 0<u) (e : x+m=2^H*(3^z*u)) :
    2^40 ≤ x+m ∧ 2^40*m ≤ 36*(x+m) := by
  obtain ⟨a,r,p,i,c,h,l,t⟩:=f
  have q : 40 ≤ level H a p i m z :=
    (show 40 ≤ need r by unfold need; split_ifs <;> omega).trans t
  have b:=(Nat.pow_le_pow_right (show 0<2 by decide) q).trans (Nat.le_mul_of_pos_right _ up)
  obtain ⟨g,k⟩:=costs c h l e
  exact ⟨b.trans g,(Nat.mul_le_mul_right m b).trans k⟩

def Room (v x m : ℕ) := x+m ≤ v ∨ (0 < m ∧ 36*(x+m) ≤ v*m)

theorem fits (f : Entry m z H) (up : 0<u) (e : x+m=2^H*(3^z*u))
    (room : Room v x m) : Fits v u x := by
  obtain ⟨a,r,p,i,c,h,l,t⟩:=f
  have pos : 0 < i := by rcases c with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide
  refine classify c t ?_ (Nat.mod_lt _ pos) (contact c h l t up e)
  obtain ⟨g,k⟩:=costs c h l e
  rcases room with j|⟨mp,j⟩
  · exact g.trans j
  exact Nat.le_of_mul_le_mul_right (k.trans j) mp

noncomputable def cap (d : ℕ) := by
  classical
  exact if Door d then d/2^46 else d

theorem off (o : ¬Door d) : cap d=d := by unfold cap; exact ite_eq_right o
theorem on_door (o : Door d) : cap d=d/2^46 := by unfold cap; exact ite_eq_left o

theorem sponsored (ok : Valid d) (h : 2^43 ≤ d)
    (imp : ∀ P, Row314CriticalTransfer.Inv P → Supply (cap d) P → Q P d)
    (i : Inv P) (l : Below rank P d) : Q P d := by
  by_cases o : Door d
  · rw [on_door o] at imp
    by_contra bad
    exact bad (imp P i (PowerDoorOrder.half ⟨ok,P,i,l,bad⟩ o l))
  rw [off o] at imp
  exact PowerDoorOrder.retain ⟨⟨h,o⟩,fun P j _ s => imp P j s⟩ ok i l

def Reach (v u x : ℕ) := ∃ y, Meets x y ∧ Fits v u y

theorem shifted (f : Entry m z H) (u0 : 0<u) (w : Meets x y)
    (e : y+m=2^H*(3^z*u)) (room : Room v y m) : Reach v u x :=
  ⟨y,w,fits f u0 e room⟩

def Join (t : ℕ) := ∃ u, 0<u ∧ Reach (cap (line t)) u (X t) ∧ Reach (cap (line t)) u (Y t)

theorem pay (h : 2^43 ≤ line t) (j : Join t) (i : Inv P)
    (l : Below rank P (line t)) : Q P (line t) := by
  apply sponsored (by unfold Valid line; constructor <;> omega) h _ i l
  obtain ⟨u,p,⟨x,a,f⟩,⟨y,b,g⟩⟩:=j
  intro P inv all
  exact (PowerFiveHundredTwelfthRank.normalize inv t).mpr
    ((meet_labels inv a).trans ((PowerCofactorRank.align inv all p f g).trans
      (meet_labels inv b).symm))

theorem excluded (h : 2^43 ≤ line t) (a : Active rank (line t)) : ¬Join t := by
  obtain ⟨_,_,i,l,bad⟩:=a
  exact fun j => bad (pay h j i l)

#print axioms costs
#print axioms small
#print axioms fits
#print axioms sponsored
#print axioms shifted
#print axioms pay
#print axioms excluded
end CollatzConjecture.PowerClockBudget
