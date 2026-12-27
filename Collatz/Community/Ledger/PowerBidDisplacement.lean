import Collatz.Community.Ledger.Row314CriticalTransfer

/-!
# Pair the actual changes of support

The comparison at an old address can be linked to an address which
was active already. Follow its old comparison too. Along these links
the new price decreases strictly, so the chain reaches an address that
really is new. Applying the reverse argument gives a bijection between
the two set differences. The construction needs no finiteness premise.
-/
namespace CollatzConjecture.PowerBidDisplacement
open Row314CriticalTransfer (Active Distinct Link exists_link)
open Row314CommonRank (Below)
set_option maxRecDepth 50000
set_option maxHeartbeats 36000000

variable {A B : ℕ → ℕ} {x y z u v : ℕ}

def Edge (A B : ℕ → ℕ) (x y : ℕ) := Link A x B y ∧ x≠y

theorem Edge.flip (e : Edge A B x y) : Edge B A y x := ⟨e.1.flip,Ne.symm e.2⟩

theorem Edge.rise (e : Edge A B x y) (a : Distinct A) : A x < A y := by
  apply lt_of_le_of_ne e.1.first_cost
  intro eq
  apply e.2
  apply a e.1.active _ eq
  obtain ⟨P,inv,l,r,bad⟩:=e.1.separated
  have low : Below A P y := fun c p q lt => l c p q (lt.trans_eq eq.symm)
  exact ⟨e.1.second,P,inv,low,fun ok => bad ((e.1.agreement inv l r).mpr ok)⟩

theorem Edge.fall (e : Edge A B x y) (b : Distinct B) : B y < B x := e.flip.rise b

inductive Path (A B : ℕ → ℕ) : ℕ → ℕ → Prop
  | last {x y : ℕ} : Edge A B x y → Path A B x y
  | cons {x y z : ℕ} : Edge A B x y → Path A B y z → Path A B x z

theorem Path.endpoints (p : Path A B x y) : Active A x ∧ Active B y := by
  induction p with
  | last e => exact ⟨e.1.active,e.1.flip.active⟩
  | cons e _ ih => exact ⟨e.1.active,ih.2⟩

theorem Path.snoc (p : Path A B x y) (e : Edge A B y z) : Path A B x z := by
  induction p with
  | last f => exact .cons f (.last e)
  | cons f _ ih => exact .cons f (ih e)

theorem Path.flip (p : Path A B x y) : Path B A y x := by
  induction p with
  | last e => exact .last e.flip
  | cons e _ ih => exact ih.snoc e.flip

theorem Path.rise (p : Path A B x y) (a : Distinct A) : A x < A y := by
  induction p with
  | last e => exact e.rise a
  | cons e _ ih => exact (e.rise a).trans ih

theorem Path.fall (p : Path A B x y) (b : Distinct B) : B y < B x := p.flip.rise b

theorem Path.final_edge (p : Path A B x y) : ∃ u, Edge A B u y ∧ (u=x ∨ Path A B x u) := by
  induction p with
  | last e => exact ⟨_,e,.inl rfl⟩
  | cons e _ ih =>
    obtain ⟨u,step,rfl|rest⟩:=ih
    · exact ⟨_,step,.inr (.last e)⟩
    exact ⟨_,step,.inr (.cons e rest)⟩

theorem Edge.finish (a : Distinct A) (b : Distinct B) (e : Edge A B x y) :
    ∃ d, Path A B x d ∧ ¬Active A d := by
  suffices solve : ∀ k x y, B x=k → Edge A B x y → ∃ d, Path A B x d ∧ ¬Active A d from
    solve _ x y rfl e
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c d eq step
    by_cases again : Active A d
    · obtain ⟨f,l,_⟩:=exists_link again b
      have move : d≠f := by
        intro same
        subst f
        exact step.2 (step.1.flip.unique l.flip a)
      obtain ⟨t,path,stop⟩:=ih _ ((step.fall b).trans_eq eq) d f rfl ⟨l,move⟩
      exact ⟨t,.cons step path,stop⟩
    exact ⟨d,.last step,again⟩

theorem Path.unique (a : Distinct B) (p : Path A B x y) (stop : ¬Active A y)
    (q : Path A B x z) (off : ¬Active A z) : y=z := by
  induction p generalizing z with
  | last e =>
    cases q with
    | last f => exact e.1.unique f.1 a
    | cons f r =>
      have eq:=e.1.unique f.1 a
      exact (stop (eq.symm ▸ r.endpoints.1)).elim
  | cons e r ih =>
    cases q with
    | last f =>
      have eq:=e.1.unique f.1 a
      exact (off (eq ▸ r.endpoints.1)).elim
    | cons f t =>
      have eq:=e.1.unique f.1 a
      exact ih stop (eq.symm ▸ t) off

def Only (A B : ℕ → ℕ) (x : ℕ) := Active A x ∧ ¬Active B x
def Exchange (A B : ℕ → ℕ) (x y : ℕ) := Only A B x ∧ Only B A y ∧ Path A B x y

theorem Exchange.flip (r : Exchange A B x y) : Exchange B A y x := ⟨r.2.1,r.1,r.2.2.flip⟩

theorem forward (a : Distinct A) (b : Distinct B) :
    Only A B x ↔ ∃! y, Exchange A B x y := by
  constructor
  · rintro ⟨act,off⟩
    obtain ⟨y,l,_⟩:=exists_link act b
    have step : Edge A B x y := ⟨l,by rintro rfl; exact off l.flip.active⟩
    obtain ⟨d,p,out⟩:=step.finish a b
    exact ⟨d,⟨⟨act,off⟩,⟨p.endpoints.2,out⟩,p⟩,
      fun z r => Path.unique b r.2.2 r.2.1.2 p out⟩
  rintro ⟨_,r,_⟩
  exact r.1

theorem backward (a : Distinct A) (b : Distinct B) :
    Only B A y ↔ ∃! x, Exchange A B x y := by
  rw [forward b a]
  constructor <;> rintro ⟨c,r,u⟩ <;> exact ⟨c,r.flip,fun d e => u d e.flip⟩

#print axioms Edge.rise
#print axioms Edge.fall
#print axioms Path.endpoints
#print axioms Path.snoc
#print axioms Path.flip
#print axioms Path.rise
#print axioms Path.fall
#print axioms Path.final_edge
#print axioms Edge.finish
#print axioms Path.unique
#print axioms forward
#print axioms backward
end CollatzConjecture.PowerBidDisplacement
