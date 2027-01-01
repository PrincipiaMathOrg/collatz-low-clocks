import Collatz.Ledger.PowerRayState

/-!
# Pay a terminating construction at its boundary

The old price need not decrease during the construction. It is used at
the caller and at the final leaves only. Each leaf may be as large as the
square of twice the caller. Track both the original critical comparison
and the cheapest caller offering to pay for a displaced comparison.
-/
namespace CollatzConjecture.PowerBoundaryRank
open PowerRayState (Stage)
open Row314CriticalTransfer (Active Valid Inv Link Distinct)
open Row314CommonRank (Below Guard parent)
open Row314OwnTwoLift (OwnOne)
open PowerBidDisplacement (Only Path Exchange)
open ThreeLowPairRank (Q)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

structure Plan where
  prior : Stage
  cut : ℕ → Prop
  leaf : ℕ → ℕ → Prop
  terminal : ∀ ⦃v d⦄, leaf v d → ¬cut d ∧ OwnOne d ∧
    d % prior.period = prior.residue ∧ d ≤ (2*v)^2
  solve : ∀ ⦃v⦄, cut v → prior.demand v → ∀ P, Row314CriticalTransfer.Inv P → Below prior.level.cost P v →
    (∀ d, leaf v d → Q P d) → Q P v

namespace Plan
variable (S : Plan)
abbrev old := S.prior.level.cost

def Offer (v d : ℕ) := Active S.old v ∧ S.cut v ∧ S.leaf v d

def Bid (d k : ℕ) := k=2*S.old d+1 ∨ ∃ v, S.Offer v d ∧ k=2*S.old v

private theorem exists_bid (d : ℕ) : ∃ k, S.Bid d k := ⟨_,.inl rfl⟩

noncomputable def key (d : ℕ) : ℕ := by
  classical
  exact Nat.find (S.exists_bid d)

noncomputable def rank (d : ℕ) := S.key d ^ 3 + min d (S.key d ^ 2)

variable {S} {v d b c u k : ℕ} {P : ℕ → Prop}

theorem chosen (S : Plan) (d : ℕ) : S.Bid d (S.key d) := by
  classical
  exact Nat.find_spec (S.exists_bid d)

theorem best (h : S.Bid d k) : S.key d ≤ k := by
  classical
  exact Nat.find_min' (S.exists_bid d) h

theorem ceiling (S : Plan) (d : ℕ) : S.key d ≤ 2*S.old d+1 := best (.inl rfl)

theorem strict (p : S.key b < S.key d) : S.rank b < S.rank d := by
  have lo := Nat.pow_le_pow_left (show S.key b+1 ≤ S.key d from p) 3
  rw [show (S.key b+1)^3=(S.key b)^3+3*(S.key b)^2+3*S.key b+1 by ring] at lo
  have up := min_le_right b ((S.key b)^2)
  unfold rank
  omega

theorem to_key (h : S.rank b ≤ S.rank d) : S.key b ≤ S.key d :=
  le_of_not_gt (fun l => (strict l).not_ge h)

theorem original (h : S.cut v) : S.key v = 2*S.old v+1 := by
  rcases S.chosen v with eq|⟨_,o,_⟩
  · exact eq
  exact ((S.terminal o.2.2).1 h).elim

/-- This recovers *every* old strict comparison below the sponsoring caller. -/
theorem previous (p : 2*S.old v ≤ S.key d) (low : Below S.rank P d) :
    Below S.old P v := by
  intro c pos one lt
  apply low c pos one
  apply strict
  have := S.ceiling c
  omega

theorem stay (a : Active S.rank d) (eq : S.key d=2*S.old d+1) :
    Active S.old d := by
  obtain ⟨ok,P,i,l,bad⟩:=a
  exact ⟨ok,P,i,previous (v:=d) (by omega) l,bad⟩

theorem cheaper (o : S.Offer v d) : S.rank d < S.rank v := by
  apply strict
  rw [original o.2.1]
  exact Nat.lt_succ_of_le (best (.inr ⟨v,o,rfl⟩))

theorem pay (h : S.cut v) (p : Valid v) (i : Inv P) (low : Below S.rank P v) :
    Q P v := by
  by_contra bad
  have orig := original h
  have pre : Below S.old P v := previous (by omega) low
  have a : Active S.old v := ⟨p,P,i,pre,bad⟩
  apply bad (S.solve h (S.prior.exact_demand.mp a) P i pre ?_)
  intro d t
  have one := (S.terminal t).2.1.1
  exact low d (by omega) (by omega) (cheaper ⟨a,h,t⟩)

theorem outside (a : Active S.rank d) : ¬S.cut d := by
  obtain ⟨ok,_,i,l,bad⟩:=a
  exact fun h => bad (pay h ok i l)

def Sponsor (S : Plan) (d v : ℕ) := S.Offer v d ∧ S.key d=2*S.old v

theorem Sponsor.minimal (s : S.Sponsor d v) (o : S.Offer u d) : S.old v ≤ S.old u := by
  have l : S.key d ≤ 2*S.old u := best (.inr ⟨u,o,rfl⟩)
  have := s.2
  omega

theorem Sponsor.unique (s : S.Sponsor d v) (t : S.Sponsor d u) : v=u :=
  S.prior.level.sep s.1.1 t.1.1 (le_antisymm (s.minimal t.1) (t.minimal s.1))

theorem Sponsor.below (s : S.Sponsor d v) (l : Below S.rank P d) : Below S.old P v :=
  previous s.2.ge l

theorem source (a : Active S.rank d) : Active S.old d ∨ ∃! v, S.Sponsor d v := by
  rcases S.chosen d with eq|⟨v,o,e⟩
  · exact .inl (stay a eq)
  exact .inr ⟨v,⟨o,e⟩,fun _ s => s.unique ⟨o,e⟩⟩

theorem address (a : Active S.rank d) :
    OwnOne d ∧ d % S.prior.period = S.prior.residue ∧ d ≤ (S.key d)^2 := by
  rcases S.chosen d with eq|⟨v,o,e⟩
  · have act := stay a eq
    obtain ⟨one,size⟩:=S.prior.level.shape act
    refine ⟨one,S.prior.at_residue act,?_⟩
    have up : d ≤ S.old d := size
    have t : S.key d ≤ (S.key d)^2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨_,one,row,size⟩:=S.terminal o.2.2
  refine ⟨one,row,size.trans ?_⟩
  rw [e]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (S.prior.level.shape o.1).2) _

theorem distinct (S : Plan) : Distinct S.rank := by
  intro b d a p e
  have k := le_antisymm (to_key e.le) (to_key e.ge)
  unfold rank at e
  rw [min_eq_left (address a).2.2,min_eq_left (address p).2.2,k] at e
  exact Nat.add_left_cancel e

theorem shape (a : Active S.rank d) : OwnOne d ∧ d ≤ S.rank d := by
  obtain ⟨one,_,le⟩:=address a
  unfold rank
  rw [min_eq_left le]
  exact ⟨one,Nat.le_add_left _ _⟩

/-- If the critical comparison changes, an actual bidder came from a cut at
or below the old critical price. The bidder need not be the linked vertex. -/
def Receipt (S : Plan) (b d : ℕ) :=
  S.old b < S.old d ∧ S.rank d < S.rank b ∧
  ∃! v, S.Sponsor d v ∧ S.prior.demand v ∧ (v=b ∨ S.old v < S.old b)

theorem receipt (p : Path S.old S.rank b d) : S.Receipt b d := by
  have high : S.old b < S.old d := p.rise S.prior.level.sep
  have low := p.fall S.distinct
  have lim := (to_key low.le).trans (S.ceiling b)
  refine ⟨high,low,?_⟩
  rcases S.chosen d with eq|⟨v,o,eq⟩
  · omega
  have s : S.Sponsor d v := ⟨o,eq⟩
  refine ⟨v,⟨s,S.prior.exact_demand.mp o.1,?_⟩,fun _ t => t.1.unique s⟩
  have small : S.old v ≤ S.old b := by omega
  exact small.eq_or_lt.imp_left (S.prior.level.sep o.1 p.endpoints.1)

def Arrival (S : Plan) (b d : ℕ) := Exchange S.old S.rank b d ∧ S.Receipt b d

theorem removed : Only S.old S.rank b ↔ ∃! d, S.Arrival b d := by
  rw [PowerBidDisplacement.forward S.prior.level.sep S.distinct]
  constructor
  · rintro ⟨d,p,q⟩
    exact ⟨d,⟨p,receipt p.2.2⟩,fun z h => q z h.1⟩
  rintro ⟨d,p,q⟩
  exact ⟨d,p.1,fun z h => q z ⟨h,receipt h.2.2⟩⟩

theorem gained : Only S.rank S.old d ↔ ∃! b, S.Arrival b d := by
  rw [PowerBidDisplacement.backward S.prior.level.sep S.distinct]
  constructor
  · rintro ⟨b,p,q⟩
    exact ⟨b,⟨p,receipt p.2.2⟩,fun z h => q z h.1⟩
  rintro ⟨b,p,q⟩
  exact ⟨b,p.1,fun z h => q z ⟨h,receipt h.2.2⟩⟩

def Match (S : Plan) (b d : ℕ) := Link S.rank d S.old b ∧ S.prior.demand b ∧
  (d=b ∨ S.Receipt b d)

theorem matched (a : Active S.rank d) : ∃! b, S.Match b d := by
  obtain ⟨b,l,u⟩:=Row314CriticalTransfer.exists_link a S.prior.level.sep
  refine ⟨b,⟨l,S.prior.exact_demand.mp l.flip.active,?_⟩,fun _ h => u _ h.1⟩
  by_cases eq : d=b
  · exact .inl eq
  exact .inr (receipt (.last ⟨l.flip,Ne.symm eq⟩))

def Demand (S : Plan) (d : ℕ) := ¬S.cut d ∧
  (∃ h, d=parent h ∧ Guard h ∧ ¬Row314PaidCrossed.PaidCrossed S.rank h) ∧
  (∃! b, S.Match b d) ∧ (S.prior.demand d ∨ ∃! b, S.Arrival b d)

theorem exact_demand : Active S.rank d ↔ S.Demand d := by
  constructor
  · intro a
    refine ⟨outside a,?_,matched a,?_⟩
    · obtain ⟨h,rfl,g⟩:=ownOne_admissible d (shape a).1
      obtain ⟨_,P,inv,l,bad⟩:=a
      exact ⟨h,rfl,g,fun q => bad (Row314PaidCrossed.pay inv q l)⟩
    by_cases old : Active S.old d
    · exact .inl (S.prior.exact_demand.mp old)
    exact .inr (gained.mp ⟨a,old⟩)
  rintro ⟨_,_,⟨_,h,_⟩,_⟩
  exact h.1.active

noncomputable def stage (S : Plan) : Stage where
  level := ⟨S.rank,S.distinct,fun _ a => shape a⟩
  period := S.prior.period
  residue := S.prior.residue
  demand := S.Demand
  at_residue := fun _ a => (address a).2.1
  exact_demand := fun _ => exact_demand

theorem open_steps_iff (S : Plan) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, S.Demand d → Below S.rank ReachesOne d → Q ReachesOne d := S.stage.open_steps_iff

#print axioms pay
#print axioms Sponsor.below
#print axioms distinct
#print axioms removed
#print axioms gained
#print axioms exact_demand
#print axioms open_steps_iff
end Plan
end CollatzConjecture.PowerBoundaryRank
