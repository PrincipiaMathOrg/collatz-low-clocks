import Collatz.Ledger.PowerLeftAdjacent
import Collatz.Ledger.PowerNormalizedDoors

/-!
# Arbitrary positive contacts at a strict left prefix

Adapt the earlier PowerNearWindow comparison to the grant actually
available here. A contact on either side may have its own ordinary
clock and its own number of powers of two and three.
-/
namespace CollatzConjecture.PowerPositiveContact
open PowerLeftAdjacent (ask grant at_door)
open PowerNormalizedDoors (Kind pair)
open PowerLeftFocus (Prior)
open PowerLeftRay (iterate)
open PowerCycleBudget (toOdd toEven)
open PowerCofactorJoins (left right turn)
open PowerDoorFocus (rank)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 5500000
set_option maxRecDepth 50000
set_option exponentiation.threshold 8192

def one (P : ℕ → Prop) (u : ℕ) := P (1+3^170*u)

variable {P : ℕ → Prop} {N u d v w x y z i j a b : ℕ}

theorem mono (h : u ≤ v) (g : ask v<N) : ask u<N := by unfold ask at *;omega

theorem twice (i : Inv P) (l : Prior P 0 N) (e : ask (2*u)<N) :
    one P (2*u) ↔ one P u := by
  have a:=grant i l e
  have q:=toOdd i (3^170*u)
  rw [Nat.mul_left_comm 2] at q
  exact a.trans q

theorem triple (i : Inv P) (l : Prior P 0 N) (e : ask (3*u)<N) :
    one P (3*u) ↔ one P u := by
  have a:=grant i l e
  have q:=toEven i (3^170*u)
  rw [Nat.mul_left_comm 2,Nat.mul_left_comm 3] at q
  exact a.trans (q.symm.trans (twice i l (mono (by omega) e)))

theorem scale (i : Inv P) (l : Prior P 0 N) (e : ask (2^a*(3^b*w))<N) :
    one P (2^a*(3^b*w)) ↔ one P w := by
  induction a with
  | succ a ih =>
    rw [pow_succ',mul_assoc] at e ⊢
    exact (twice i l e).trans (ih (mono (by omega) e))
  | zero =>
    rw [pow_zero,one_mul] at e ⊢
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ',mul_assoc] at e ⊢
      exact (triple i l e).trans (ih (mono (by omega) e))

def Hit (N w x : ℕ) :=
  ∃ j a b z, (z=1 ∨ z=2) ∧ shortcutStep^[j] x=z+3^170*(2^a*(3^b*w)) ∧
    ask (2^a*(3^b*w))<N

def Join (N x y : ℕ) := ∃ w, 0<w ∧ Hit N w x ∧ Hit N w y

theorem contact (i : Inv P) (l : Prior P 0 N) (g : Hit N w x) : P x ↔ one P w := by
  obtain ⟨j,a,b,z,r,e,m⟩:=g
  have p:=iterate i j x
  rw [e] at p
  have h:=scale i l m
  rcases r with rfl|rfl
  · exact p.trans h
  exact p.trans ((grant i l m).symm.trans h)

theorem agree (i : Inv P) (l : Prior P 0 N) (g : Join N x y) : P x ↔ P y := by
  obtain ⟨w,_,a,b⟩:=g
  exact (contact i l a).trans (contact i l b).symm

def Test (d : ℕ) := ∃ D : Kind, ∃ u, d=D.buyer u ∧ 0<u ∧
  Join u (D.x (3^D.depth*u)) (D.y (3^D.depth*u))

theorem covered (g : Test d) (i : Inv P) (l : Below rank P d) : Q P d := by
  obtain ⟨D,u,rfl,p,h⟩:=g
  exact (pair D i p).mpr (agree i (at_door (D.door u) p l) h)

theorem unused (h : Active rank d) : ¬Test d := by
  obtain ⟨_,P,i,l,bad⟩:=h
  exact fun g => bad (covered g i l)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, PowerDoorFocus.Demand d → PowerDoorDrop.Unpaid d → ¬Test d →
      Below rank ReachesOne d → Q ReachesOne d := by
  rw [PowerDoorDrop.open_steps_iff]
  exact ⟨fun g d h b _ => g d h b,fun g d h b =>
    g d h b (unused (PowerDoorFocus.exact_demand.mpr h))⟩

#print axioms scale
#print axioms agree
#print axioms covered
#print axioms open_steps_iff
end CollatzConjecture.PowerPositiveContact
