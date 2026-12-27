import Collatz.Ledger.PowerHeadJoint

/-!
# Two minima at every rank in the same chain

One minimum ranges over all invariant predicates. The other uses
ReachesOne. If they differ, neither arm of the first reaches 1.
When they coincide, even the next ReachesOne buyer has to be an
actual helper of this very caller, or the unchanged address.
-/
namespace CollatzConjecture.PowerFirstTrack
open PowerFirstRay (First Split Moved)
open PowerFirstCover (physical one)
open PowerRayPrice (Plan M key weight)
open Row314CriticalTransfer (Active Valid Distinct)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 80000
set_option maxHeartbeats 122000000

variable {U : ℕ → ℕ} {R : Plan} {a b c d x : ℕ}

structure Site (U : ℕ → ℕ) (a b : ℕ) : Prop where
  first : First U a
  valid : Valid b
  low : Below U ReachesOne b
  split : Split b
  order : a=b ∨ (U a < U b ∧ ¬ReachesOne a ∧ ¬ReachesOne (9*a-1))

theorem site (sep : Distinct U) (f : First U a) (v : Valid b)
    (l : Below U ReachesOne b) (z : ¬Q ReachesOne b) : Site U a b := by
  have w : Active U b := ⟨v,ReachesOne,invariant,l,z⟩
  refine ⟨f,v,l,⟨ReachesOne,invariant,z⟩,?_⟩
  rcases (f.le w).eq_or_lt with e|e
  · exact .inl (sep f.active w e)
  have q:=l _ f.valid.1 f.valid.2 e
  have y:=physical f.split
  exact .inr ⟨e,fun h => y ⟨h,q.mp h⟩,fun h => y ⟨q.mpr h,h⟩⟩

theorem next_site (R : Plan) (v : Valid x) (z : ¬Q ReachesOne x) :
    ∃ a b, Site (weight R) a b ∧ ¬Q ReachesOne b := by
  obtain ⟨a,f⟩:=PowerFirstRay.first (weight R) v ⟨_,invariant,z⟩
  obtain ⟨b,h,l,g⟩:=PowerSixCallers.select (weight R) v z
  exact ⟨a,b,site (PowerRayPrice.distinct R) f h l g,g⟩

def Step (R : Plan) (a c d : ℕ) :=
  (c=a ∧ d=a) ∨ (Moved R a c ∧ R.sheet.Call a d ∧
    PowerRayTable.Allowed R.sheet.spec a d ∧ c≤d ∧
    ∀ x, R.sheet.Call a x → x<d → Q ReachesOne x)

theorem real_move (f : First R.previous.cost a) (s : Site (weight R) c d)
    (miss : ¬Q ReachesOne a) (fail : ¬Q ReachesOne d)
    (row : a%R.sheet.spec.modulus=R.sheet.initial) :
    R.sheet.Call a d ∧ key R d=M*R.previous.cost a-1 := by
  have p : Active (weight R) d := ⟨s.valid,ReachesOne,invariant,s.low,fail⟩
  have t : weight R d < weight R a := by
    have w:=PowerSixCallers.stop s.low f.valid miss
    apply lt_of_le_of_ne w
    intro eq
    have g : Active (weight R) a := by
      refine ⟨f.valid,ReachesOne,invariant,?_,miss⟩
      intro x u r e
      exact s.low _ u r (e.trans_eq eq.symm)
    exact PowerRayPrice.eliminate row g
  have q:=(PowerRayPrice.to_key t.le).trans (PowerRayPrice.ceiling R a)
  rcases PowerRayPrice.chosen R d with e|⟨v,o,e⟩
  · have w:=(PowerRayPrice.stay p e).flip.active
    have y : R.previous.cost d ≤ R.previous.cost a :=
      Nat.le_of_mul_le_mul_left (e.ge.trans q) (by decide : 0<M)
    have z:=R.previous.sep w f.active (le_antisymm y (f.le w))
    exact (t.ne (congrArg (weight R) z)).elim
  have h:=f.le o.1
  have r : v=a := R.previous.sep o.1 f.active (le_antisymm (by unfold M at e q;omega) h)
  subst v
  exact ⟨o.2.1,e⟩

theorem advance (f : First R.previous.cost a) (s : Site (weight R) c d)
    (miss : ¬Q ReachesOne a) (fail : ¬Q ReachesOne d) : Step R a c d := by
  rcases PowerFirstRay.successor (R:=R) f s.first with e|m
  · left
    have h:=s.order
    rcases h with r|r
    · exact ⟨e,r.symm.trans e⟩
    have w:=PowerSixCallers.stop s.low f.valid miss
    rw [e] at r
    exact (r.1.not_ge w).elim
  have p : Active (weight R) d := ⟨s.valid,ReachesOne,invariant,s.low,fail⟩
  obtain ⟨w,y⟩:=real_move f s miss fail m.call.1
  refine .inr ⟨m,w,R.sheet.at_call w,?_,?_⟩
  · have h:=s.first.le p
    unfold weight at h
    rw [min_eq_left (PowerRayPrice.address s.first.active).2,
      min_eq_left (PowerRayPrice.address p).2,m.receipt.2.1,y] at h
    exact Nat.le_of_add_le_add_left h
  intro x o lt
  have g:=PowerRayPrice.start (R:=R) f.active o
  have r:=g.2.2.1.1
  apply s.low _ (by omega) (by omega)
  have q : key R x ≤ key R d :=
    (PowerRayPrice.best (R:=R) (d:=x) (.inr ⟨a,g,rfl⟩)).trans_eq y.symm
  rcases q.eq_or_lt with e|e
  · unfold weight
    rw [e,min_eq_left (PowerRayPrice.address p).2]
    exact Nat.add_lt_add_left ((min_le_left x _).trans_lt lt) _
  exact PowerRayPrice.strict e

#print axioms site
#print axioms next_site
#print axioms real_move
#print axioms advance
end CollatzConjecture.PowerFirstTrack
