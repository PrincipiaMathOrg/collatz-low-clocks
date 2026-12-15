import Collatz.Ledger.PowerRayPrice
import Collatz.Ledger.PowerHalfLine

/-!
# Iterate checked progression transfers with the full prior requirements

Each state records the exact active set, a necessary physical congruence,
and a rank. At the next state a moved address has a true old start and
its own cheapest active buyer. The two can differ. Each carries all of
its previous requirements at its own address.
-/
namespace CollatzConjecture.PowerRayState
open PowerRayTable (Allowed Sheet)
open PowerRayPrice (Level Plan M Offer weight nextLevel Sponsor Move Receipt)
open PowerBidDisplacement (Only)
open Row314CommonRank (Below Guard parent)
open Row314OwnTwoLift (OwnOne)
open Row314CriticalTransfer (Active Valid Inv Link)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxHeartbeats 56000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

structure Stage where
  level : Level
  period : ℕ
  residue : ℕ
  demand : ℕ → Prop
  at_residue : ∀ ⦃d⦄, Active level.cost d → d%period=residue
  exact_demand : ∀ ⦃d⦄, Active level.cost d ↔ demand d

variable {P : ℕ → Prop} {d b h v : ℕ}

namespace Stage
variable (S : Stage)

def Remaining (P : ℕ → Prop) :=
  ∀ d, S.demand d → Below S.level.cost P d → Q P d

theorem at_demand (a : S.demand d) :
    d%S.period=S.residue ∧ OwnOne d ∧ d≤S.level.cost d := by
  have live:=S.exact_demand.mpr a
  exact ⟨S.at_residue live,S.level.shape live⟩

theorem all (inv : Inv P) (solve : S.Remaining P) : ∀ b, Valid b → Q P b := by
  have pay (k : ℕ) : ∀ d, Valid d → S.level.cost d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d ok e
      have low : Below S.level.cost P d := fun c p q lt => ih _ (lt.trans_eq e) c ⟨p,q⟩ rfl
      by_contra miss
      have act : Active S.level.cost d := ⟨ok,P,inv,low,miss⟩
      exact miss (solve d (S.exact_demand.mp act) low)
  exact fun d ok => pay _ d ok rfl

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ S.Remaining ReachesOne := by
  constructor
  · intro ok d need _
    have pos:=(S.exact_demand.mpr need).1.1
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ pos) (c _ (by omega))
  intro solve
  have gates:=S.all invariant solve
  apply PowerHalfLine.open_steps_iff.mpr
  intro n
  exact (PowerHalfLine.normalize invariant n).mp (gates _ ⟨by omega,by omega⟩)

def Line (P : ℕ → Prop) := ∀ n, Q P (S.residue+S.period*n)

theorem on_line (line : S.Line P) : S.Remaining P := by
  intro x need _
  have row:=(S.at_demand need).1
  have eq : S.residue+S.period*(x/S.period)=x := by
    rw [←row]
    exact Nat.mod_add_div _ _
  exact eq ▸ line (x/S.period)

theorem line_iff (pos : 0<S.residue) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ S.Line ReachesOne := by
  constructor
  · intro ok n
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  exact fun line => S.open_steps_iff.mpr (S.on_line line)

end Stage

structure Step where
  prior : Stage
  sheet : Sheet
  apart : sheet.initial ≠ sheet.spec.target
  size : sheet.spec.factor ≤ M
  flat : 1152 ∣ sheet.spec.modulus
  address : sheet.spec.target%1152=658
  split : ∀ d, d%prior.period=prior.residue →
    d % sheet.spec.modulus= sheet.initial ∨ d % sheet.spec.modulus= sheet.spec.target

namespace Step
variable (T : Step)

def plan : Plan := ⟨T.prior.level,T.sheet,T.apart,T.size,T.flat,T.address⟩
noncomputable abbrev rank := weight T.plan

theorem settle (row : v%T.sheet.spec.modulus=T.sheet.initial) :
    ¬Active T.rank v := PowerRayPrice.eliminate (R:=T.plan) row

theorem restrict (a : Active T.rank d) : d%T.sheet.spec.modulus=T.sheet.spec.target :=
  PowerRayPrice.restrict T.plan (fun x z => T.split x (T.prior.at_residue z)) a

theorem inherit_or_used (a : Active T.rank d) :
    T.prior.demand d ∨ ∃ v, T.prior.demand v ∧ T.sheet.Call v d ∧ Allowed T.sheet.spec v d := by
  rcases PowerRayPrice.inherit_or_called a with old|⟨v,o,p⟩
  · exact .inl (T.prior.exact_demand.mp old)
  exact .inr ⟨v,T.prior.exact_demand.mp o.1,o.2.1,p⟩

def Bill (b d : ℕ) :=
  Receipt T.plan b d ∧ T.prior.demand b ∧
  ∃! v, Sponsor T.plan d v ∧ T.prior.demand v ∧ ¬Active T.rank v ∧
    T.sheet.Call v d ∧ Allowed T.sheet.spec v d ∧
    (v=b ∨ T.prior.level.cost v<T.prior.level.cost b)

theorem bill (a : Active T.prior.level.cost b) (r : Receipt T.plan b d) : T.Bill b d := by
  obtain ⟨v,⟨s,lt⟩,_⟩:=r.2.2
  have p:=s.1.2.1
  exact ⟨r,T.prior.exact_demand.mp a,v,
    ⟨s,T.prior.exact_demand.mp s.1.1,T.settle p.1,p,T.sheet.at_call p,lt⟩,
    fun _ u => PowerRayPrice.unique u.1 s⟩

def Match (b d : ℕ) :=
  Link T.rank d T.prior.level.cost b ∧ T.prior.demand b ∧ (d=b ∨ T.Bill b d)

theorem matched : Active T.rank d ↔ ∃! b, T.Match b d := by
  constructor
  · intro a
    obtain ⟨b,l,u⟩:=Row314CriticalTransfer.exists_link a T.prior.level.sep
    exact ⟨b,⟨l,T.prior.exact_demand.mp l.flip.active,
      (PowerRayPrice.link (R:=T.plan) l).imp_right (T.bill l.flip.active)⟩,
      fun _ t => u _ t.1⟩
  rintro ⟨_,m,_⟩
  exact m.1.active

def Arrival (b d : ℕ) := Move T.plan b d ∧ T.Bill b d

theorem arrival (p : Move T.plan b d) : T.Arrival b d := ⟨p,T.bill p.1.1.1 p.2⟩

theorem removed : Only T.prior.level.cost T.rank b ↔ ∃! d, T.Arrival b d := by
  change Only T.plan.previous.cost (weight T.plan) b ↔ _
  rw [PowerRayPrice.removed (R:=T.plan)]
  constructor
  · rintro ⟨d,p,u⟩
    exact ⟨d,T.arrival p,fun z h => u z h.1⟩
  rintro ⟨d,p,u⟩
  exact ⟨d,p.1,fun z h => u z (T.arrival h)⟩

theorem gained : Only T.rank T.prior.level.cost d ↔ ∃! b, T.Arrival b d := by
  change Only (weight T.plan) T.plan.previous.cost d ↔ _
  rw [PowerRayPrice.gained (R:=T.plan)]
  constructor
  · rintro ⟨b,p,u⟩
    exact ⟨b,T.arrival p,fun z h => u z h.1⟩
  rintro ⟨b,p,u⟩
  exact ⟨b,p.1,fun z h => u z (T.arrival h)⟩

def Demand (d : ℕ) :=
  d%T.sheet.spec.modulus=T.sheet.spec.target ∧ OwnOne d ∧
    (∃ h, d=parent h ∧ Guard h ∧ ¬Row314PaidCrossed.PaidCrossed T.rank h) ∧
    (∃! b, T.Match b d) ∧ (T.prior.demand d ∨ ∃! b, T.Arrival b d)

theorem exact_demand : Active T.rank d ↔ T.Demand d := by
  constructor
  · intro a
    have own:=(PowerRayPrice.address a).1
    refine ⟨T.restrict a,own,?_,T.matched.mp a,?_⟩
    · obtain ⟨h,rfl,g⟩:=ownOne_admissible d own
      obtain ⟨_,P,inv,l,no⟩:=a
      exact ⟨h,rfl,g,fun p => no (Row314PaidCrossed.pay inv p l)⟩
    by_cases old : Active T.prior.level.cost d
    · exact .inl (T.prior.exact_demand.mp old)
    exact .inr (T.gained.mp ⟨a,old⟩)
  exact fun p => T.matched.mpr p.2.2.2.1

noncomputable def advance : Stage :=
  ⟨nextLevel T.plan,T.sheet.spec.modulus,T.sheet.spec.target,T.Demand,
    fun _ a => T.restrict a,fun _ => T.exact_demand⟩

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ T.advance.Remaining ReachesOne :=
  T.advance.open_steps_iff
end Step

#print axioms Stage.at_demand
#print axioms Stage.all
#print axioms Stage.open_steps_iff
#print axioms Stage.on_line
#print axioms Stage.line_iff
#print axioms Step.settle
#print axioms Step.restrict
#print axioms Step.inherit_or_used
#print axioms Step.bill
#print axioms Step.matched
#print axioms Step.arrival
#print axioms Step.removed
#print axioms Step.gained
#print axioms Step.exact_demand
#print axioms Step.open_steps_iff
end CollatzConjecture.PowerRayState
