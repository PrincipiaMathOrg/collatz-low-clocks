import Collatz.Ledger.PowerRayState

/-!
# The very first unpaid comparison across a change of rank

Minimize over separating invariant predicates as well as addresses.
Every earlier comparison now holds for every invariant predicate.
Two such minima have a common normalized separator. When a new
minimum moves, its unique sponsor is precisely the old minimum.
-/
namespace CollatzConjecture.PowerFirstRay
open Row314CommonRank (Below)
open Row314CriticalTransfer (Valid Active Distinct)
open ThreeLowPairRank (Q)
open PowerRayPrice (Offer Plan Sponsor M weight key)
open PowerRayTable (Allowed)
set_option maxRecDepth 69000
set_option maxHeartbeats 98000000

variable {P : ℕ → Prop} {U V : ℕ → ℕ} {a b c d v : ℕ} {R : Plan}

def Split (b : ℕ) := ∃ P, Row314CriticalTransfer.Inv P ∧ ¬Q P b

structure First (U : ℕ → ℕ) (b : ℕ) : Prop where
  valid : Valid b
  split : Split b
  earlier : ∀ ⦃P⦄, Row314CriticalTransfer.Inv P → Below U P b

theorem First.active (g : First U b) : Active U b := by
  obtain ⟨P,i,h⟩:=g.split
  exact ⟨g.valid,P,i,g.earlier i,h⟩

theorem First.before (g : First U b) (w : Valid c) (r : Split c) : U b ≤ U c := by
  obtain ⟨P,i,h⟩:=r
  exact le_of_not_gt (fun t => h (g.earlier i c w.1 w.2 t))

theorem First.le (g : First U b) (r : Active U c) : U b ≤ U c := by
  obtain ⟨v,P,i,_,h⟩:=r
  exact g.before v ⟨P,i,h⟩

theorem First.unique (g : First U b) (h : First U c) (sep : Distinct U) : b=c :=
  sep g.active h.active (le_antisymm (g.le h.active) (h.le g.active))

theorem first (U : ℕ → ℕ) (w : Valid c) (r : Split c) : ∃ b, First U b := by
  classical
  have e : ∃ k, ∃ b, Valid b ∧ U b=k ∧ Split b := ⟨_,c,w,rfl,r⟩
  obtain ⟨b,p,t,q⟩:=Nat.find_spec e
  refine ⟨b,p,q,?_⟩
  intro P inv v s j h
  by_contra z
  exact Nat.find_min e (h.trans_eq t) ⟨v,⟨s,j⟩,rfl,P,inv,z⟩

theorem normalized (r : Split b) : ∃ P, Row314CriticalTransfer.Inv P ∧ P 1 ∧ ¬Q P b := by
  obtain ⟨A,i,h⟩:=r
  refine ⟨fun x => (A x ↔ A 1),fun j => iff_congr (i j) Iff.rfl,Iff.rfl,?_⟩
  change ¬((A b ↔ A 1) ↔ (A (9*b-1) ↔ A 1))
  unfold Q at h
  tauto

theorem common (g : Split b) (h : Split d) : ∃ P, Row314CriticalTransfer.Inv P ∧ P 1 ∧ ¬Q P b ∧ ¬Q P d := by
  obtain ⟨A,i,p,s⟩:=normalized g
  obtain ⟨B,j,q,t⟩:=normalized h
  by_cases y : Q A d
  · by_cases z : Q B b
    · refine ⟨fun x => (A x ↔ B x),fun x => iff_congr (i x) (j x),
        iff_of_true p q,?_,?_⟩
      · change ¬((A b ↔ B b) ↔ (A (9*b-1) ↔ B (9*b-1)))
        unfold Q at s z
        tauto
      change ¬((A d ↔ B d) ↔ (A (9*d-1) ↔ B (9*d-1)))
      unfold Q at y t
      tauto
    exact ⟨B,j,q,z,t⟩
  exact ⟨A,i,p,s,y⟩

theorem dual (g : First U b) (h : First V d) :
    ∃ P, Row314CriticalTransfer.Inv P ∧ P 1 ∧ Below U P b ∧ Below V P d ∧ ¬Q P b ∧ ¬Q P d := by
  obtain ⟨P,i,p,r⟩:=common g.split h.split
  exact ⟨P,i,p,g.earlier i,h.earlier i,r⟩

def Cheapest (R : Plan) (b d : ℕ) :=
  ∀ c, R.sheet.Call b c → c < d → ∀ P, Row314CriticalTransfer.Inv P → Q P c

structure Moved (R : Plan) (b d : ℕ) : Prop where
  change : d≠b
  rise : R.previous.cost b < R.previous.cost d
  fall : weight R d < weight R b
  receipt : Sponsor R d b
  call : R.sheet.Call b d
  check : Allowed R.sheet.spec b d
  minimal : Cheapest R b d

theorem actual (g : First R.previous.cost b) (h : First (weight R) d)
    (ne : d≠b) : Sponsor R d b := by
  have old:=g.before h.valid h.split
  have bound:=(PowerRayPrice.to_key (h.before g.valid g.split)).trans
    (PowerRayPrice.ceiling R b)
  rcases PowerRayPrice.chosen R d with q|⟨v,a,e⟩
  · have w:=(PowerRayPrice.stay h.active q).flip.active
    have y : R.previous.cost d≤R.previous.cost b :=
      Nat.le_of_mul_le_mul_left (q.ge.trans bound) (by decide : 0 < M)
    exact (ne (R.previous.sep w g.active (le_antisymm y old))).elim
  have y:=g.le a.1
  have eq : v=b := R.previous.sep a.1 g.active
    (le_antisymm (by unfold M at e bound;omega) y)
  subst v
  exact PowerRayPrice.sponsor a e

theorem cheapest (h : First (weight R) d) (s : Sponsor R d b) : Cheapest R b d := by
  intro c p lt P inv
  have o:=PowerRayPrice.start (R:=R) s.1.1 p
  have r:=o.2.2.1.1
  apply h.earlier inv _ (by omega) (by omega)
  have q : key R c ≤ key R d :=
    (PowerRayPrice.best (R:=R) (d:=c) (.inr ⟨b,o,rfl⟩)).trans_eq s.2.1.symm
  rcases q.eq_or_lt with e|e
  · unfold weight
    rw [e,min_eq_left (PowerRayPrice.address h.active).2]
    exact Nat.add_lt_add_left ((min_le_left c _).trans_lt lt) _
  exact PowerRayPrice.strict e

theorem successor (g : First R.previous.cost b) (h : First (weight R) d) :
    d=b ∨ Moved R b d := by
  by_cases e : d=b
  · exact .inl e
  have s:=actual g h e
  have i:=s.1.2.1
  have old:=g.before h.valid h.split
  have t : weight R d < weight R b :=
    PowerRayPrice.cheaper (fun x a => R.apart
      (i.1.symm.trans (R.sheet.at_call a.2.1).1)) s.1
  refine .inr ⟨e,?_,t,s,i,R.sheet.at_call i,cheapest h s⟩
  apply lt_of_le_of_ne old
  intro a
  have u : Active R.previous.cost d := by
    obtain ⟨P,j,n⟩:=h.split
    refine ⟨h.valid,P,j,?_,n⟩
    intro c p o l
    exact g.earlier j c p o (l.trans_eq a.symm)
  exact e (R.previous.sep u g.active a.symm)

theorem retained (g : First R.previous.cost b) (h : First (weight R) d) :
    d=b ↔ b%R.sheet.spec.modulus≠R.sheet.initial := by
  refine ⟨fun e y => PowerRayPrice.eliminate (R:=R) y (e ▸ h.active),?_⟩
  intro y
  exact (successor g h).resolve_right (fun a => y a.call.1)

theorem displaced (g : First R.previous.cost b) (h : First (weight R) d)
    (r : b%R.sheet.spec.modulus=R.sheet.initial) : Moved R b d :=
  (successor g h).resolve_left (fun e => (retained g h).mp e r)

#print axioms First.active
#print axioms First.before
#print axioms First.le
#print axioms First.unique
#print axioms first
#print axioms normalized
#print axioms common
#print axioms dual
#print axioms actual
#print axioms cheapest
#print axioms successor
#print axioms retained
#print axioms displaced
end CollatzConjecture.PowerFirstRay
