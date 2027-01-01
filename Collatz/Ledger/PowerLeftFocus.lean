import Collatz.Ledger.PowerWalkMatch

/-!
# Strict savings for a single family

For any fixed k the minimum price at the endpoints of L(3^k u)
is at most the grade of that edge. Equality holds exactly when the
edge is active. A three-call recursion proves strict saving whenever
27 divides u, using only the same ray at smaller positive indices.
-/
namespace CollatzConjecture.PowerLeftFocus
open PowerWalkRank (Plan)
open PowerLeftWalk (edge price Walk)
open PowerCofactorJoins (left turn)
open PowerDoorTree (grade gradeL duplicate turnCall)
open Row314CriticalTransfer (Active Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 58000

def plan (k : ℕ) : Plan where
  family d := ∃ u, 0 < u ∧ d=edge k u
  k := k
  includes := fun u p => ⟨u,p,rfl⟩
  inside := by
    rintro d ⟨u,p,rfl⟩
    exact ⟨3^k*u,by positivity,.inl rfl⟩

abbrev rank (k : ℕ) := (plan k).rank
def cost (k u : ℕ) := price k (edge k u) (9*edge k u-1)
def toll (k u : ℕ) := grade (edge k u)
def Prior (P : ℕ → Prop) (k u : ℕ) :=
  ∀ v, 0 < v → v < u → Q P (edge k v)

variable {P : ℕ → Prop} {k u v d : ℕ}

theorem index (k : ℕ) (a : 0 < u) (b : 0 < v) : toll k u < toll k v ↔ u < v := by
  unfold toll edge
  rw [gradeL (by positivity),gradeL (by positivity)]
  have cmp : 3^k*u < 3^k*v ↔ u < v := Nat.mul_lt_mul_left (by positivity)
  unfold left
  omega

theorem positive (k : ℕ) (p : 0 < u) : 0 < toll k u := by
  rw [toll,edge,gradeL (by positivity)]
  unfold left
  omega

theorem prior_iff (i : Inv P) (p : 0 < u) :
    Below (rank k) P (edge k u) ↔ Prior P k u := by
  have h:=(plan k).includes u p
  constructor
  · intro l v a b
    exact (plan k).lower h l _ ((plan k).includes v a) ((index k a p).mpr b)
  intro l
  apply (plan k).complete h i
  rintro _ ⟨v,a,rfl⟩ t
  exact l v a ((index k a p).mp t)

theorem direct (k : ℕ) (p : 0 < u) : cost k u ≤ toll k u :=
  PowerLeftWalk.cheapest (.pay u p le_rfl)

theorem active_iff (k : ℕ) (p : 0 < u) :
    Active (rank k) (edge k u) ↔ cost k u=toll k u := by
  have h:=(plan k).includes u p
  refine ⟨fun a => le_antisymm (direct k p) ((plan k).reserve a),?_⟩
  intro e
  have l : toll k u-1 < cost k u := by rw [e];have:=positive k p;omega
  obtain ⟨P,i,g,x,y⟩:=PowerLeftWalk.obstruction l
  refine ⟨(plan k).good h,P,i,(prior_iff i p).mpr ?_,fun a => y (a.mp x)⟩
  intro v a b
  have t:=(index k a p).mpr b
  exact g v a (Nat.le_sub_one_of_lt t)

theorem strict_iff (k : ℕ) (p : 0 < u) :
    cost k u < toll k u ↔ ∀ P : ℕ → Prop, Inv P → Prior P k u → Q P (edge k u) := by
  constructor
  · intro l P i b
    by_contra no
    exact l.ne ((active_iff k p).mp
      ⟨(plan k).good ((plan k).includes u p),P,i,(prior_iff i p).mpr b,no⟩)
  intro a
  refine lt_of_le_of_ne (direct k p) ?_
  intro e
  obtain ⟨_,P,i,l,n⟩:=(active_iff k p).mpr e
  exact n (a P i ((prior_iff i p).mp l))

theorem three (i : Inv P) (a : 0 < v)
    (f : Q P (left (24*v))) (g : Q P (left (18*v))) (h : Q P (left (16*v))) :
    Q P (left (27*v)) := by
  rw [show 27*v=9*(3*v) by omega,duplicate,show 4*(3*v)=3*(4*v) by omega]
  rw [show 18*v=9*(2*v) by omega,duplicate,show 4*(2*v)=2*(4*v) by omega] at g
  exact turnCall i (by omega : 0<4*v) (by simpa only [show 6*(4*v)=24*v by omega] using f)
    g (by simpa only [show 4*(4*v)=16*v by omega] using h)

theorem reduce (k : ℕ) (p : 0 < u) (h : 27 ∣ u) : cost k u < toll k u := by
  apply (strict_iff k p).mpr
  intro P i l
  obtain ⟨v,rfl⟩:=h
  have f:=l (24*v) (by omega) (by omega)
  have g:=l (18*v) (by omega) (by omega)
  have b:=l (16*v) (by omega) (by omega)
  unfold edge at f g b ⊢
  rw [mul_left_comm] at f g b ⊢
  have : 0 < v := by omega
  exact three i (by positivity) f g b

theorem criterion (k : ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ u, 0 < u → ¬27 ∣ u → cost k u < toll k u := by
  constructor
  · intro ok u p _
    apply (strict_iff k p).mpr
    intro P i _
    have h : 0 < edge k u :=((plan k).good ((plan k).includes u p)).1
    exact Plan.full ok i h (by omega)
  intro solve
  apply (plan k).open_steps_iff.mpr
  intro d a _
  obtain ⟨u,p,rfl⟩:=a.1
  have e:=(active_iff k p).mp ((plan k).exact_demand.mpr a)
  have lt : cost k u < toll k u := by
    by_cases h : 27 ∣ u
    · exact reduce k p h
    exact solve u p h
  exact (lt.ne e).elim

#print axioms prior_iff
#print axioms active_iff
#print axioms strict_iff
#print axioms three
#print axioms reduce
#print axioms criterion
end
end CollatzConjecture.PowerLeftFocus
