import Collatz.Ledger.PowerPairedColumnCut

/-!
# Moving against the old direction of a column

An exit at 3 mod 4 makes every earlier call on the same tower
tautological. Switch to downward adjacent implications at the actual
paid prices. The other steps use the old two-premise rule.
-/
namespace CollatzConjecture.PowerPairedBackstep
open PowerPairTransfer (Inv)
open PowerPairedHeight (Early Index)
open PowerPairedColumn (Exit)
open PowerPairedUnit (one_mod edge)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (zero_line)
open PowerAdjacentWalk (Zone In ok modulus)
open PowerAdjacentRules (Slot Prior)
set_option maxHeartbeats 4700000
set_option maxRecDepth 64000
variable {P : ℕ → Prop} {a b t r A X m w q D Y : ℕ} {z : Zone}

theorem signs (a : ℕ) : (2^a%3=1 ∧ 3^a%4=1) ∨ (2^a%3=2 ∧ 3^a%4=3) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ,pow_succ,Nat.mul_mod (2^a) 2 3,Nat.mul_mod (3^a) 3 4]
    rcases ih with ⟨l,h⟩|⟨l,h⟩ <;> rw [l,h] <;> decide

/-- Every same-tower comparison has the paid first premise and
a second premise equivalent to the proposed purchase. -/
theorem circular (i : Inv P) (x : X=2^a*t) (c : X%3=1) (d : (3^a*t)%4=3)
    (s : 3*r+1=2^b*t) (o : r%2=1) : (P r ↔ P X) ∧ (P (3*r) ↔ P (6*r+1)) := by
  have g : (2^b*t)%3=1 := by omega
  rw [x,Nat.mul_mod] at c
  rw [Nat.mul_mod] at d g
  have h : Exit (3*r+1) := by
    refine ⟨b,t,s,?_⟩
    rw [Nat.mul_mod]
    rcases signs a with ⟨l,h⟩|⟨l,h⟩ <;> rw [l] at c <;> rw [h] at d <;>
      rcases signs b with ⟨e,f⟩|⟨e,f⟩ <;> rw [e] at g <;> rw [f] <;> omega
  have f:=h.free i
  rw [show 2*(3*r+1)-1=6*r+1 by omega,Nat.add_sub_cancel] at f
  have p:=PowerRayTernary.oddStep i o
  rw [Nat.add_comm, s,zero_line i] at p
  rw [x,zero_line i]
  exact ⟨p,f.symm⟩

theorem paid_half (i : Inv P) (g : X%8=0) (h : 0<X) (p : P (X/2-1)) :
    P (3*(X-1)) := by
  apply (PowerTriplingBand.seven i (by omega)).mpr
  exact (turn i (by omega) (by omega)).mp p

theorem reverse (i : Inv P) (g : X%8=0) (h : 0<X) (p : P (X/2-1))
    (r : Prior P (z,false) A) (l : (9*X-8)/4<A) (s : In z ((9*X-8)/4)) : P (X-1) := by
  have e : PowerAdjacentRules.core ((9*X-8)/4)=X-1 := by
    unfold PowerAdjacentRules.core
    omega
  obtain ⟨u,v⟩:=PowerAdjacentRules.adjacent i (PowerAdjacentRules.nine s)
  rw [e] at u v
  exact u.mp (r _ l s (v.mpr (paid_half i g h p)))

theorem middle (i : Inv P) (g : X%8=0) (h : X%9=4 ∨ X%9=7) (p : P (X/2-1))
    (r : Prior P (.middle,false) A) (l : (9*X-8)/4<A) : P (X-1) :=
  reverse i g (by omega) p r l (by simp only [In,ok,modulus];omega)

theorem jump (i : Inv P) (e : Early P w) (c : X%3=1) (o : X%2=0)
    (p : P X) (q : P (X-1)) (l : X<3*w+1) : P (2*X-1) := by
  let r:=(X-1)/3
  have h : 3*r+1=X := by unfold r;omega
  have s:=PowerRayTernary.oddStep i (x:=r) (by omega)
  rw [Nat.add_comm,h] at s
  have b:=e r (by omega) (by omega) (s.mpr p) (by rwa [show 3*r=X-1 by omega])
  rwa [show 6*r+1=2*X-1 by omega] at b

/-- For shallow columns the first inner purchase can be made by a unit. -/
def Base (m D : ℕ) :=
  4 ∣ D ∨ 2*D ≤ m ∨ (D%2=1 ∧ 3*D≤4*m+2) ∨ (D%4=2 ∧ 9*D≤8*m+5)

theorem bottom (i : Inv P) (f : First P m) (e : Early P w)
    (g : D%9=8) (l : D≤edge m w) (s : 8*D<3*w+1) (h : Base m D)
    (r : Prior P (.middle,false) A) (price : (18*D-8)/4<A) : P (2*D-1) := by
  rcases h with d|d|⟨d,p⟩|⟨d,p⟩
  · apply middle i (by omega) (by omega) _ r (by omega)
    rw [show 2*D/2=D by omega]
    exact one_mod i f e (by omega) (by omega)
  · exact f.earlier _ (by omega) (by omega)
  · apply (turn i (x:=2*D-1) (y:=2*((3*D-1)/2)) (by omega) (by omega)).mpr
    apply (halves i _).mpr
    exact one_mod i f e (by omega) (by unfold edge;omega)
  apply (turn i (x:=2*D-1) (y:=3*D-1) (by omega) (by omega)).mpr
  apply (turn i (x:=3*D-1) (y:=2*((9*D-2)/4)) (by omega) (by omega)).mpr
  apply (halves i _).mpr
  exact one_mod i f e (by omega) (by unfold edge;omega)

#print axioms signs
#print axioms circular
#print axioms paid_half
#print axioms reverse
#print axioms middle
#print axioms jump
#print axioms bottom
end CollatzConjecture.PowerPairedBackstep
