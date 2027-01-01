import Collatz.Ledger.PowerPairedReturn
import Collatz.Ledger.PowerPairedCompanions
import Collatz.Ledger.CatalanMiddle

/-!
# Earlier paired calls on a column of even neighbours

The comparison at D is free when the odd run from D-1 exits
at Z-1 with Z = 3 mod 4. The next comparison can then be bought
at (2D-1)/3. Moving from D to 4D preserves both congruences.
-/
namespace CollatzConjecture.PowerPairedColumn
open PowerPairTransfer (Inv)
open PowerPairedHeight (Early)
open PowerPairedClock (fork)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerLeftRay (iterate)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line)
set_option maxHeartbeats 4400000
set_option maxRecDepth 64000

variable {P : ℕ → Prop} {w m v j n k u r D X : ℕ}

def Exit (D : ℕ) := ∃ k u : ℕ, D=2^k*u ∧ (3^k*u)%4=3

theorem Exit.four (h : Exit D) : Exit (4*D) := by
  obtain ⟨a,t,rfl,g⟩:=h
  refine ⟨a+2,t,by ring,?_⟩
  rw [show 3^(a+2)*t=9*(3^a*t) by ring]
  omega

theorem Exit.free (h : Exit D) (i : Inv P) : P (2*D-1) ↔ P (D-1) := by
  obtain ⟨a,t,rfl,g⟩:=h
  have q : 0<t := by
    by_contra! z
    rw [show t=0 by omega,mul_zero] at g
    omega
  have z:=fork (x:=3*(3^a*t)-1) (y:=3^a*t-1) (by omega) (by omega) g
  rw [← mul_assoc,← pow_succ', minus_line i (a+1) t q, minus_line i a t q,
    pow_succ',mul_assoc]
  rw [iterate i 2 (3*(3^a*t)-1),iterate i 2 (3^a*t-1),z.1]

structure Column (P : ℕ → Prop) (D : ℕ) : Prop where
  exit : Exit D
  unit : D%3=2
  paid : P D

theorem Column.four (h : Column P D) (i : Inv P) : Column P (4*D) := by
  have a:=h.unit
  refine ⟨h.exit.four,by omega,?_⟩
  rw [show 4*D=2*(2*D) by omega,halves i,halves i]
  exact h.paid

theorem Column.raise (h : Column P D) (i : Inv P) (e : Early P w)
    (lt : 2*D < 3*w+1) (p : P (D-1)) : P (4*D-1) := by
  have o:=h.unit
  let r:=(2*D-1)/3
  have a : 3*r+1=2*D := by unfold r; omega
  have t:=e r (by omega) (by omega)
    ((turn i (by omega) a).mpr h.paid)
    (by rw [show 3*r=2*D-1 by omega]; exact (h.exit.free i).mpr p)
  rwa [show 6*r+1=4*D-1 by omega] at t

/-- No bound on the number of joins or on the initial odd run. -/
theorem column (i : Inv P) (e : Early P w) (h : Column P D)
    (k : ℕ) (s : X=2*4^k*D) (lt : X < 12*w+4) (p : P (D-1)) : P (X-1) := by
  induction k generalizing D with
  | zero =>
    rw [show X=2*D by simpa using s]
    exact (h.exit.free i).mpr p
  | succ k ih =>
    have z : X=2*4^k*(4*D) := s.trans (by ring)
    have a:=Nat.le_mul_of_pos_left (4*D) (show 0<(4:ℕ)^k by positivity)
    rw [mul_assoc] at z
    have r:=h.raise i e (by omega) p
    exact ih (h.four i) (by rw [mul_assoc];exact z) r

/-- A paid endpoint on the affine line X=54n+40 buys its predecessor.
The price edge is measured at D, not at X. -/
theorem buy (i : Inv P) (f : First P m) (e : Early P w)
    (h : Exit D) (s : X=2*4^k*D) (x : X%3=1) (pay : P X)
    (lt : X < 12*w+4) (fee : D ≤ PowerPairedUnit.edge m w) : P (X-1) := by
  have q : (4:ℕ)^k%3=1 := by
    clear s
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ,Nat.mul_mod,ih]
  have a : D%3=2 := by
    rw [s,Nat.mul_mod,Nat.mul_mod 2 (4^k),q] at x
    change (2*(D%3))%3=1 at x
    omega
  have b : P D := by
    rw [s,show 2*4^k=(2:ℕ)^(2*k+1) by rw [pow_succ',pow_mul];norm_num] at pay
    exact (Row314TowerZero.zero_line i _ _).mp pay
  exact column i e ⟨h,a,b⟩ k s lt
    (PowerPairedUnit.one_mod i f e (by omega) (by omega))

def Deep (j : ℕ) := ∃ a t : ℕ, 54*j+40=2^(a+5)*t ∧ (3^(a+5)*t)%4=1

theorem close (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (b : 2*(32*j+23)<3*w) (d : Deep j) : ¬Missing P (32*j+23) := by
  intro l
  obtain ⟨p,q⟩:=(CatalanMiddle.gap_iff i j).mpr l
  obtain ⟨a,t,r,s⟩:=d
  have y : 54*j+40=32*(2^a*t) := r.trans (by ring)
  have o : Exit (2^a*t) := by
    refine ⟨a,t,rfl,?_⟩
    rw [show 3^(a+5)*t=243*(3^a*t) by ring] at s
    omega
  have h:=PowerPairedThird.bound i f e g
  unfold PowerPairedClearance.Bound at h
  apply q
  rw [show 54*j+39=54*j+40-1 by omega]
  exact buy i f e o (k:=2) y (by omega) p (by omega) (by unfold PowerPairedUnit.edge;omega)

#print axioms Exit.four
#print axioms Exit.free
#print axioms Column.four
#print axioms Column.raise
#print axioms column
#print axioms buy
#print axioms close
end CollatzConjecture.PowerPairedColumn
