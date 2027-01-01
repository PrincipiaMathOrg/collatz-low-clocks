import Collatz.Ledger.PowerLeftDifference

/-!
# Removing the B arm at T(v) or L(9v)

The same cancellation is available at every shifted L ray. Unlike
a formal substitution of a larger level it uses an earlier input.
-/

namespace CollatzConjecture.PowerTurnDifference
open PowerCofactorJoins (A B left turn first_iff third_iff a_cycle)
open PowerNormalizedDoors (alpha)
open PowerLeftDifference (n Gap)
open PowerLeftFocus (Prior cost toll)
open PowerLeftWalk (edge)
open PowerTradedRank (rank left_rank turn_rank grants)
open PowerDoorTree (gradeL gradeT duplicate)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000

def Jump (P : ℕ → Prop) (z : ℕ) := P (z-1) ↔ P (3*z-1)

variable {P : ℕ → Prop} {k v w : ℕ}

theorem raw (i : Inv P) (p : 0<v) :
    Jump P (3^40*v) ↔ (P (A v) ↔ P (A (2*v))) := by
  have f:=alpha i (by omega : 0<3*v)
  rw [mul_left_comm (3^40) 3 v] at f
  exact iff_congr (alpha i p).symm (f.symm.trans (a_cycle i p))

theorem same (i : Inv P) (p : 0<v) : Jump P (3*v) ↔ Jump P (2*v) := by
  have h (x : ℕ) (q : 0<x) : P (3*x-1) ↔ P (2*x-1) := by
    have e : shortcutStep (2*x-1)=3*x-1 := by
      simp only [shortcutStep,Nat.even_iff]
      split_ifs <;> omega
    exact (i _ |>.trans (by rw [e]) : P (2*x-1) ↔ P (3*x-1)).symm
  have g:=h (3*v) (by omega)
  rw [show 2*(3*v)=3*(2*v) by omega] at g
  exact iff_congr (h v p) g

private theorem swap (X Y Z : Prop) : ((Z ↔ X) ↔ (Z ↔ Y)) ↔ (X ↔ Y) := by
  tauto

theorem cancel (i : Inv P) (p : 0<v) :
    (Q P (turn v) ↔ Q P (left (2*v))) ↔ Jump P (3^40*v) :=
  (iff_congr (third_iff i p) (first_iff i (by omega : 0<2*v))).trans
    ((swap _ _ _).trans (raw i p).symm)

theorem left_before (p : 0<v) (l : Below rank P (turn v)) : Q P (left (2*v)) := by
  have a : 0<2*v := by omega
  have b : PowerDoorTree.grade (left (2*v)) < rank (turn v) := by
    rw [turn_rank p,gradeL a,gradeT p]
    unfold left turn
    omega
  simpa only [edge,pow_zero,one_mul] using
    grants l (2*v) a (by simp only [edge,pow_zero,one_mul];omega)

theorem at_turn (i : Inv P) (p : 0<v) (l : Below rank P (turn v)) :
    Q P (turn v) ↔ Jump P (3^40*v) := by
  have h:=left_before p l
  rw [← cancel i p,iff_true_intro h,iff_true]

theorem nine (i : Inv P) (p : 0<v) :
    (Q P (left (9*v)) ↔ Q P (left (8*v))) ↔ Jump P (3^42*v) := by
  have a:=cancel i (by omega : 0<4*v)
  rw [← duplicate,show 2*(4*v)=8*v by omega] at a
  have b:=same i (by positivity : 0<3^40*(3*v))
  have c:=same i (by positivity : 0<3^40*(2*v))
  rw [show 3*(3^40*(3*v))=3^42*v by ring,
    show 2*(3^40*(3*v))=3*(3^40*(2*v)) by ring] at b
  rw [show 2*(3^40*(2*v))=3^40*(4*v) by ring] at c
  exact a.trans (b.trans c).symm

theorem at_nine (i : Inv P) (p : 0<v) (l : Prior P k (9*v)) :
    Q P (edge k (9*v)) ↔ Jump P (3^42*(3^k*v)) := by
  have f:=l (8*v) (by omega) (by omega)
  unfold edge at f ⊢
  rw [mul_left_comm (3^k) 8 v] at f
  rw [mul_left_comm (3^k) 9 v,← nine i (by positivity : 0<3^k*v),iff_true_intro f,iff_true]

theorem strict (k : ℕ) (p : 0<v) :
    cost k (9*v)<toll k (9*v) ↔
    ∀ P : ℕ → Prop, Inv P → Prior P k (9*v) → Jump P (3^42*(3^k*v)) := by
  rw [PowerLeftFocus.strict_iff k (by omega : 0<9*v)]
  exact ⟨fun f P i l => (at_nine i p l).mp (f P i l),
         fun f P i l => (at_nine i p l).mpr (f P i l)⟩

theorem earlier (i : Inv P) (l : Prior P k (9*v)) (p : 0<w) (b : w<v) :
    Jump P (3^42*(3^k*w)) := by
  have a : Prior P k (9*w) := fun j q f => l j q (by omega)
  exact (at_nine i p a).mp (l _ (by omega) (by omega))

theorem diamond (i : Inv P) (p : 0<v) (l : Prior P k (9*v)) :
    Q P (edge k (9*v)) ↔ (P (n k (3*v)-7) ↔ P (3*(3^42*(3^k*v))-1)) := by
  have h:=l (6*v) (by omega) (by omega)
  unfold edge at h
  rw [mul_left_comm (3^k) 6 v] at h
  have a:=a_cycle i (by positivity : 0<3*(3^k*v))
  rw [show 3*(3*(3^k*v))=9*(3^k*v) by ring,show 2*(3*(3^k*v))=6*(3^k*v) by ring] at a
  have b:=alpha i (by positivity : 0<9*(3^k*v))
  rw [← mul_assoc (3^40) 9] at b
  have z:=PowerLeftDifference.two i (by positivity : 0<3*(3^k*v))
  rw [show 2*(3*(3^k*v))=6*(3^k*v) by ring,mul_left_comm 3 (3^k) v] at z
  have r:=z.symm.trans ((PowerCofactorJoins.first i (by positivity) h).trans (a.symm.trans b))
  exact (at_nine i p l).trans (iff_congr r.symm Iff.rfl)

#print axioms diamond
#print axioms same
#print axioms cancel
#print axioms at_turn
#print axioms nine
#print axioms strict
#print axioms earlier
end CollatzConjecture.PowerTurnDifference
