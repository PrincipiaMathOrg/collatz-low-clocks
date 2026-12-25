import Collatz.Ledger.PowerOddFold

/-!
# Delete one third of the normalized link parameters

Parameter 6k is a loop. Parameter 6k+4 is identical at both ends
to the earlier parameter 2k+1. The second equality uses descent
through an input-dependent string of odd inverse steps.
-/
namespace CollatzConjecture.PowerOddPrune
open PowerOddNormal (normal)
open PowerSixOrbit (head middle)
open PowerOddFold (turn half reverse Links)
set_option maxRecDepth 95000
set_option maxHeartbeats 130000000

variable {x y : ℕ} {P : ℕ → Prop}

theorem triple (x : ℕ) : head (3*x)=3*head x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : 0<x ∧ x%2=0
    · rw [head,dite_eq_left (by omega),show 3*x/2=3*(x/2) by omega,
        ih (x/2) (by omega)]
      conv_rhs => rw [head,dite_eq_left h]
    rw [head,dite_eq_right (by omega),head,dite_eq_right h]

theorem multiple (a : x%4=3) (e : x%3=0) :
    normal x=(if head ((x+1)/2)%4=1 then x/3 else normal (x/2)) := by
  rw [normal,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show middle (x/3)=(x+1)/2 by unfold middle;omega]

theorem fork (q : x%4=3) (h : head (x+1)%4=3) : normal (2*x+1)=normal x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases c : x%3=0
    · have k : head ((x+1)/2)%4=1 := by
        rw [head,dite_eq_left (by omega)] at h
        omega
      rw [multiple q c,ite_eq_left k]
      have a : 2*x+1=6*(x/3)+1 := by omega
      rw [a,PowerOddNormal.fixed (by omega)]
    by_cases u : x%3=1
    · rw [multiple (x:=2*x+1) (by omega) (by omega),show (2*x+1+1)/2=x+1 by omega,
        ite_eq_right (by omega),show (2*x+1)/2=x by omega]
    let y:=(2*x-1)/3
    have d : head (y+1)=head (x+1) := by
      have a : y+1=2*((x+1)/3) := by unfold y;omega
      rw [a,head,dite_eq_left (by omega),show 2*((x+1)/3)/2=(x+1)/3 by omega,
        ←triple,show 3*((x+1)/3)=x+1 by omega]
    have a:=ih y (by unfold y;omega) (by unfold y;omega) (by rwa [d])
    have b:=reverse (x:=2*x+1) (by omega)
    rw [show (2*(2*x+1)-1)/3=2*y+1 by unfold y;omega] at b
    exact b.trans (a.trans (reverse (x:=x) (by omega)).symm)

def left (n : ℕ) := normal (8*n+3)
def right (n : ℕ) := normal (9*n+4)

theorem left_odd (n : ℕ) : left n%2=1 := PowerOddNormal.odd (by omega)
theorem right_odd (n : ℕ) : right n%2=1 := PowerOddNormal.odd (by omega)

theorem loop (k : ℕ) : left (6*k)=right (6*k) := by
  unfold left right
  have a : head ((8*(6*k)+3+1)/2)%4≠1 := by
    rw [head,dite_eq_left (by omega),head,dite_eq_right (by omega)]
    omega
  have b:=turn (x:=24*k+1) (by omega) (by omega)
  have c:=turn (x:=18*k+1) (by omega) (by omega)
  have y : shortcutStep (24*k+1)=2*(18*k+1) := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  have z : shortcutStep (18*k+1)=27*k+2 := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  rw [multiple (by omega) (by omega),ite_eq_right a,show (8*(6*k)+3)/2=24*k+1 by omega,
    b,y,half (by omega),c,z,show 9*(6*k)+4=2*(27*k+2) by omega,half (by omega)]

theorem repeat_left (k : ℕ) : left (6*k+4)=left (2*k+1) := by
  unfold left
  have a : head (8*(2*k+1)+3+1)%4=3 := by
    rw [head,dite_eq_left (by omega),head,dite_eq_left (by omega),
      head,dite_eq_right (by omega)]
    omega
  rw [reverse (by omega),show (2*(8*(6*k+4)+3)-1)/3=2*(8*(2*k+1)+3)+1 by omega]
  exact fork (by omega) a

theorem repeat_right (k : ℕ) : right (6*k+4)=right (2*k+1) := by
  unfold right
  have a:=turn (x:=9*(2*k+1)+4) (by omega) (by omega)
  have h : 9*(6*k+4)+4=2*shortcutStep (9*(2*k+1)+4) := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  rw [h,half (by omega)]
  exact a.symm

def Live (n : ℕ) := n%6≠0 ∧ n%6≠4
instance (n : ℕ) : Decidable (Live n) := by unfold Live;infer_instance

theorem prune : Links P ↔ ∀ n, Live n → (P (left n) ↔ P (right n)) := by
  refine ⟨fun a n _ => a n,?_⟩
  intro a n
  change P (left n) ↔ P (right n)
  by_cases h : n%6=0
  · rw [show n=6*(n/6) by omega,loop]
  by_cases w : n%6=4
  · rw [show n=6*(n/6)+4 by omega,repeat_left,repeat_right]
    exact a _ (by unfold Live;omega)
  exact a n ⟨h,w⟩

#print axioms triple
#print axioms multiple
#print axioms fork
#print axioms left_odd
#print axioms right_odd
#print axioms loop
#print axioms repeat_left
#print axioms repeat_right
#print axioms prune
end CollatzConjecture.PowerOddPrune
