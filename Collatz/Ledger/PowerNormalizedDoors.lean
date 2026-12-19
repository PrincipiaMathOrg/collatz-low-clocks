import Collatz.Ledger.PowerPositiveClasses

/-!
# Integral arms before varying a ternary centre

All three comparison requests are written as labels at n−p and
m n−q for n=3^e u. An integer centre in n need not be an
integer centre in u.
-/
namespace CollatzConjecture.PowerNormalizedDoors
open PowerCofactorJoins (A B C left turn right first_iff second_iff third_iff)
open PowerLeftRay (iterate first_clock second_clock)
open PowerSignedEntry (lift atTime odds)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4500000
set_option maxRecDepth 45000

inductive Kind
  | L | T | R

namespace Kind
def buyer : Kind → ℕ → ℕ
  | L => left
  | T => turn
  | R => right

def depth : Kind → ℕ
  | L | T => 40
  | R => 42

def m : Kind → ℕ
  | L => 9
  | T => 18
  | R => 3

def p : Kind → ℕ
  | L | T => 1
  | R => 5

def q : Kind → ℕ
  | L | T => 5
  | R => 25

def x (D : Kind) (n : ℕ) := n-D.p
def y (D : Kind) (n : ℕ) := D.m*n-D.q

theorem door (D : Kind) (u : ℕ) :
    D.buyer u=left u ∨ D.buyer u=turn u ∨ D.buyer u=right u := by
  cases D <;> simp [buyer]

theorem range (D : Kind) : D.depth ≤ 42 ∧ 0<D.m ∧ D.m≤18 := by
  cases D <;> decide

end Kind

variable {P : ℕ → Prop} {u : ℕ}

theorem third_clock (p : 0<u) : shortcutStep^[67] (C u)+25=3^43*u := by
  have h:=lift (m:=17) (a:=67) (w:=u) (n:=C u) (by unfold C;omega)
  rw [show atTime 67 17=25 by decide +kernel,show odds 67 17=43 by decide +kernel] at h
  exact h

theorem alpha (i : Inv P) (p : 0<u) : P (A u) ↔ P (3^40*u-1) := by
  have e:=first_clock p
  rw [iterate i 40 (A u),←e,Nat.add_sub_cancel]

theorem beta (i : Inv P) (p : 0<u) : P (B u) ↔ P (3^42*u-5) := by
  have e:=second_clock p
  rw [iterate i 63 (B u),←e,Nat.add_sub_cancel]

theorem gamma (i : Inv P) (p : 0<u) : P (C u) ↔ P (3^43*u-25) := by
  have e:=third_clock p
  rw [iterate i 67 (C u),←e,Nat.add_sub_cancel]

theorem pair (D : Kind) (i : Inv P) (p : 0<u) :
    Q P (D.buyer u) ↔ (P (D.x (3^D.depth*u)) ↔ P (D.y (3^D.depth*u))) := by
  cases D
  · rw [Kind.buyer,first_iff i p,alpha i p,beta i p,
      show 3^42*u=9*(3^40*u) by ring]
    exact iff_comm
  · rw [Kind.buyer,third_iff i p,alpha i p,beta i (by omega : 0<2*u),
      show 3^42*(2*u)=18*(3^40*u) by ring]
    exact iff_comm
  rw [Kind.buyer,second_iff i p,beta i p,gamma i p,
    show 3^43*u=3*(3^42*u) by ring]
  exact iff_comm

#print axioms third_clock
#print axioms pair
end CollatzConjecture.PowerNormalizedDoors
