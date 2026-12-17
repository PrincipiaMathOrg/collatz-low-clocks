import Collatz.Ledger.PowerTradedBoundary

/-!
# Cancelling two left comparisons at different indices

At indices 2v and 3v one arm already agrees. The other two reduce
to a difference of two. The shifted statement works with L grants alone.
-/

namespace CollatzConjecture.PowerLeftDifference
open PowerCofactorJoins (A B left first_iff a_cycle b_cycle)
open PowerNormalizedDoors (beta)
open PowerLeftFocus (Prior cost toll strict_iff)
open PowerLeftWalk (edge)
open PowerTradedRank (rank left_rank)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4200000
set_option maxRecDepth 55000

def n (k v : ℕ) := 3^43*(3^k*v)
def Gap (P : ℕ → Prop) (k v : ℕ) := P (n k v-5) ↔ P (n k v-7)
def Earlier (P : ℕ → Prop) (k v : ℕ) := ∀ w, 0<w → w<v → Gap P k w

variable {P : ℕ → Prop} {k v w : ℕ}

theorem two (i : Inv P) (p : 0<w) : P (B (2*w)) ↔ P (3^43*w-7) := by
  have a : (3^42*(2*w)-5)%2≠0 := by omega
  have b : shortcutStep (3^42*(2*w)-5)=3^43*w-7 := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_right a]
    omega
  exact (beta i (by omega : 0<2*w)).trans ((i _).trans (by rw [b]))

theorem raw (i : Inv P) (p : 0<v) :
    Gap P k v ↔ (P (B (3*(3^k*v))) ↔ P (B (2*(3^k*v)))) := by
  have a : 0<3^k*v := by positivity
  have z:=beta i (by omega : 0<3*(3^k*v))
  rw [← mul_assoc (3^42) 3] at z
  exact iff_congr z.symm (two i a).symm

private theorem swap (X Y Z : Prop) : ((X ↔ Z) ↔ (Y ↔ Z)) ↔ (X ↔ Y) := by
  tauto

theorem cancel (i : Inv P) (p : 0<v) :
    (Q P (edge k (3*v)) ↔ Q P (edge k (2*v))) ↔ Gap P k v := by
  have a : 0<3^k*v := by positivity
  have f:=first_iff i (by omega : 0<3*(3^k*v))
  have g:=first_iff i (by omega : 0<2*(3^k*v))
  have r:=(iff_congr (f.trans (iff_congr Iff.rfl (a_cycle i a))) g).trans
    ((swap _ _ _).trans (raw i p).symm)
  unfold edge
  rw [mul_left_comm (3^k) 3 v,mul_left_comm (3^k) 2 v]
  exact r

theorem adjacent (i : Inv P) (o : v%2=1) :
    Gap P k v ↔ (P ((n k v-7)/2+1) ↔ P ((n k v-7)/2)) := by
  have a : n k v%2=1 := PowerRayUnit.odd _ _ (PowerRayUnit.odd _ _ o)
  have q : 0<v := by omega
  have p : 0<3^k*v := by positivity
  have l : 7≤n k v := by unfold n;omega
  have f (x : ℕ) (h : x%2=0) : P x ↔ P (x/2) := by
    exact (i x).trans (by simp only [shortcutStep,Nat.even_iff,h,ite_true])
  rw [Gap,f (n k v-5) (by omega),f (n k v-7) (by omega),
    show (n k v-5)/2=(n k v-7)/2+1 by omega]

theorem duplicate (i : Inv P) (p : 0<v) : Gap P k (9*v) ↔ Gap P k (8*v) := by
  have a : 0<3^k*v := by positivity
  have h (c : ℕ) (q : 0<c) : P (B (c*(3^k*(9*v)))) ↔ P (B (c*(3^k*(8*v)))) := by
    rw [show c*(3^k*(9*v))=9*(c*(3^k*v)) by ring,
        show c*(3^k*(8*v))=8*(c*(3^k*v)) by ring]
    exact b_cycle i (by positivity)
  exact (raw i (by omega : 0<9*v)).trans ((iff_congr (h 3 (by decide)) (h 2 (by decide))).trans
    (raw i (by omega : 0<8*v)).symm)

theorem at_three (i : Inv P) (p : 0<v) (l : Prior P k (3*v)) :
    Q P (edge k (3*v)) ↔ Gap P k v := by
  have a:=l (2*v) (by omega) (by omega)
  rw [← cancel i p,iff_true_intro a,iff_true]

theorem earlier (i : Inv P) (l : Prior P k (3*v)) : Earlier P k v := by
  intro w a b
  exact (cancel i a).mp (iff_of_true (l _ (by omega) (by omega)) (l _ (by omega) (by omega)))

theorem strict (k : ℕ) (p : 0<v) :
    cost k (3*v)<toll k (3*v) ↔ ∀ P : ℕ → Prop, Inv P → Prior P k (3*v) → Gap P k v := by
  rw [strict_iff k (by omega : 0<3*v)]
  exact ⟨fun f P i l => (at_three i p l).mp (f P i l),
         fun f P i l => (at_three i p l).mpr (f P i l)⟩

theorem left_prior (p : 0<v) (l : Below rank P (left v)) : Prior P 0 v := by
  intro u a b
  apply PowerTradedRank.grants l u a
  rw [left_rank p]
  have h:=(PowerLeftFocus.index 0 a p).mpr b
  simp only [toll,edge,pow_zero,one_mul] at h ⊢
  omega

theorem at_rank (i : Inv P) (p : 0<v) (l : Below rank P (left (3*v))) :
    Q P (left (3*v)) ↔ Gap P 0 v := by
  simpa only [edge,pow_zero,one_mul] using at_three i p (left_prior (by omega : 0<3*v) l)

theorem obstruction (p : 0<v) (h : Active rank (left (3*v))) :
    ∃ P : ℕ → Prop, Inv P ∧ Below rank P (left (3*v)) ∧ Earlier P 0 v ∧ ¬Gap P 0 v := by
  obtain ⟨_,P,i,l,b⟩:=h
  exact ⟨P,i,l,earlier i (left_prior (by omega : 0<3*v) l),fun f => b ((at_rank i p l).mpr f)⟩

#print axioms cancel
#print axioms adjacent
#print axioms duplicate
#print axioms strict
#print axioms at_rank
#print axioms obstruction
end CollatzConjecture.PowerLeftDifference
