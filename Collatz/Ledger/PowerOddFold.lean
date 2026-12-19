import Collatz.Ledger.PowerOddRoute

/-!
# Where the odd index can change

Outside 5 modulo 12 a shortcut step preserves the odd index itself.
Consequently the only links needed between normalized indices come
from 8n+3 and 9n+4. A consecutive inverse tower with even cofactor
does not consume any additional ancestor clock.
-/
namespace CollatzConjecture.PowerOddFold
open PowerOddNormal (normal)
open PowerOddExit (Same)
open PowerPairTransfer (Inv)
open PowerSixRedirect (Route)
set_option maxRecDepth 96000
set_option maxHeartbeats 140000000

variable {x y n z m : ℕ} {P : ℕ → Prop}

theorem half (p : 0<x) : normal (2*x)=normal x := by
  rw [normal,ite_eq_right (by omega),ite_eq_left (by omega),show 2*x/2=x by omega]

theorem reverse (r : x%6=5) : normal x=normal ((2*x-1)/3) := by
  rw [normal,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem turn (p : 0<x) (h : x%12≠5) : normal x=normal (shortcutStep x) := by
  by_cases a : x=1
  · subst x; exact (half (x:=1) (by decide)).symm
  simp only [shortcutStep,Nat.even_iff]
  split
  · have e:=half (x:=x/2) (by omega)
    rwa [show 2*(x/2)=x by omega] at e
  by_cases b : x%4=3
  · have e:=reverse (x:=(3*x+1)/2) (by omega)
    rw [show (2*((3*x+1)/2)-1)/3=x by omega] at e
    exact e.symm
  have e:=half (x:=(3*x+1)/4) (by omega)
  rw [show 2*((3*x+1)/4)=(3*x+1)/2 by omega] at e
  conv_lhs =>
    rw [normal,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
  exact e.symm

theorem link (n : ℕ) : normal (12*n+5)=normal (8*n+3) ∧
    normal (shortcutStep (12*n+5))=normal (9*n+4) := by
  have e:=reverse (x:=12*n+5) (by omega)
  rw [show (2*(12*n+5)-1)/3=8*n+3 by omega] at e
  refine ⟨e,?_⟩
  have q : shortcutStep (12*n+5)=2*(9*n+4) := by
    simp only [shortcutStep,Nat.even_iff]
    split <;> omega
  rw [q,half (by omega)]

theorem through (p : 0 < m) (e : m%2=0) (k : ℕ) :
    normal (3^k*m-1)=normal (2^k*m-1) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have l : 0<3^k*m := by positivity
    have a : 3^k*m%2=0 := by rw [Nat.mul_mod,e];simp
    have h:=reverse (x:=3*(3^k*m)-1) (by omega)
    rw [show (2*(3*(3^k*m)-1)-1)/3=3^k*(2*m)-1 by
          rw [show 3^k*(2*m)=2*(3^k*m) by ring];omega] at h
    rw [show 3^(k+1)*m=3*(3^k*m) by ring,show 2^(k+1)*m=2^k*(2*m) by ring,h]
    exact ih (by omega) (by omega)

def Links (P : ℕ → Prop) :=
  ∀ n, P (normal (8*n+3)) ↔ P (normal (9*n+4))

theorem exact_iff : Links P ↔ Inv (fun x => P (normal x)) := by
  constructor
  · intro h x
    change P (normal x) ↔ P (normal (shortcutStep x))
    by_cases a : x=0
    · subst x; simp [shortcutStep]
    by_cases e : x%12=5
    · obtain ⟨k,rfl⟩ : ∃ k, x=12*k+5 := ⟨x/12,by omega⟩
      rw [(link k).1,(link k).2]
      exact h k
    rw [turn (by omega) e]
  intro h n
  have a:=h (12*n+5)
  dsimp only at a
  rwa [(link n).1,(link n).2] at a

theorem same (n : ℕ) : Same (normal (8*n+3)) (normal (9*n+4)) := by
  intro Q inv
  have h : Inv (fun x => Q (6*normal x+1)) := by
    intro x
    by_cases a : x=0
    · subst x; simp [shortcutStep]
    have o : 0<shortcutStep x := by
      simp only [shortcutStep,Nat.even_iff]
      split <;> omega
    exact (PowerOddNormal.same inv (by omega)).symm.trans
      ((inv x).trans (PowerOddNormal.same inv o))
  exact (exact_iff (P:=fun y => Q (6*y+1))).mpr h n

open PowerFirstCover (one at_one)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem one_stop (R : Route) : R.dest 1=1 := by
  have h:=R.down (x:=1) rfl
  have k:=R.odd (x:=1) rfl
  omega

def Constant (R : Route) :=
  ∀ A : ℕ → Prop, Links (fun y => A (R.dest y)) →
    ∀ x, R.Fixed x → (A x ↔ A 1)

theorem labels (R : Route) (inv : Inv P) : Links (fun y => P (6*R.dest y+1)) := by
  intro n
  exact (R.same inv (PowerOddNormal.odd (by omega))).trans
    ((same n _ inv).trans (R.same inv (PowerOddNormal.odd (by omega))).symm)

theorem open_steps_iff (R : Route) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Constant R := by
  constructor
  · intro h A q x f
    have l:=exact_iff.mp q
    have a:=at_one l (collatz_of_open_steps h.1 h.2 (6*x+1) (by omega))
    have e : normal 1=1 := by rw [normal,ite_eq_left le_rfl]
    rwa [PowerOddNormal.fixed f.1,f.2,e,one_stop] at a
  intro h
  apply open_steps_of_collatz
  intro x p
  have o:=PowerOddNormal.odd p
  have a:=h (fun y => ReachesOne (6*y+1)) (labels R invariant) _ (R.fixed o)
  exact (PowerOddNormal.same invariant p).mpr ((R.same invariant o).mp
    (a.mpr PowerOddNormal.seven))

#print axioms half
#print axioms reverse
#print axioms turn
#print axioms link
#print axioms through
#print axioms exact_iff
#print axioms same
#print axioms one_stop
#print axioms labels
#print axioms open_steps_iff
end CollatzConjecture.PowerOddFold
