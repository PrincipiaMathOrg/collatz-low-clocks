import Collatz.Ledger.PowerDoorTree
import Collatz.Ledger.PowerSignedLifts

/-!
# Pay two infinite families of cofactor comparisons on a single price

Only the primitive endpoints of the terminating recursion may acquire
a lower price. In particular, all older cofactor cuts (including all
the signed entry cylinders) remain paid at their actual callers.
-/
namespace CollatzConjecture.PowerDoorRank
open PowerDoorTree (Cut Ends Primitive door primitive)
open PowerCofactorPaths (Door Paired)
open PowerCofactorRank (Eligible Poles line)
open PowerBoundaryRank (Plan)
open PowerHeightFloor (Back)
open Row314CriticalTransfer (Active Inv Valid)
open Row314CommonRank (Below)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 600000
set_option maxRecDepth 54000
set_option exponentiation.threshold 8192

variable {v d t x y : ℕ} {P : ℕ → Prop}
noncomputable abbrev old := PowerCofactorRank.rank

noncomputable def plan : Plan where
  prior := PowerCofactorRank.stage
  cut := Cut
  leaf := Ends
  terminal := by
    intro v d h
    have a:=(PowerCofactorRank.target h.spec.1).1
    refine ⟨h.spec.2.1,by unfold OwnOne; omega,?_,?_⟩
    · change d%294912=7570
      omega
    have b:=h.bound
    have f : d≤2*v := by omega
    exact f.trans (Nat.le_self_pow (by decide : 2≠0) _)
  solve := fun _ c _ _ i _ a => PowerDoorTree.solve i (door c) a

noncomputable abbrev rank := plan.rank

theorem pay (c : Cut v) (valid : Valid v) (i : Inv P) (l : Below rank P v) :
    Q P v := Plan.pay (S:=plan) c valid i l

theorem back : Back rank old 1 := by
  intro d a P low
  rcases plan.chosen d with e|⟨v,o,e⟩
  · exact ⟨d,Plan.stay (S:=plan) a e,
      Plan.previous (S:=plan) (v:=d) (by omega) low,by omega⟩
  have b:=PowerDoorTree.Ends.bound o.2.2
  exact ⟨v,o.1,Plan.previous (S:=plan) (v:=v) e.ge low,by omega⟩

theorem top : Back rank PowerOwnerRelease.price 784 :=
  PowerHeightFloor.join back PowerCofactorRank.top

theorem physical {N : ℕ} (inv : Inv P) (a : Active rank d) (low : Below rank P d)
    (room : 2^4898*N ≤ d) (xp : 0<x) (xb : x≤N) (yp : 0<y) (yb : y≤N) : P x ↔ P y := by
  obtain ⟨v,act,p,h⟩:=top a low
  have enough : 2^4096*(196609*N) ≤ PowerOwnerRelease.price v := by
    apply le_trans _ (PowerDirectBid.band act).1
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^784 by decide)
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right N (show 2^784*2^4096*196609 ≤ (2:ℕ)^4898 by decide +kernel)).trans
      (room.trans h)
  exact Row314GlobalLinearPrice.compare inv (fun _ => PowerHeightFloor.bound _) (by decide) enough p xp xb yp yb

def Moved (d v : ℕ) := plan.Sponsor d v ∧ PowerCofactorRank.Demand v ∧
  Cut v ∧ Ends v d ∧ Primitive d ∧ 8*d≤9*v

theorem origin (a : Active rank d) : PowerCofactorRank.Demand d ∨ ∃! v, Moved d v := by
  rcases Plan.source (S:=plan) a with act|⟨v,s,r⟩
  · exact .inl (PowerCofactorRank.exact_demand.mp act)
  have e : Ends v d := s.1.2.2
  exact .inr ⟨v,⟨s,PowerCofactorRank.exact_demand.mp s.1.1,s.1.2.1,e,
    primitive e.spec.1 e.spec.2.1,e.bound⟩,fun _ h => r _ h.1⟩

theorem original (a : Active rank d) (o : ¬Door d) (low : Below rank P d) :
    PowerCofactorRank.Demand d ∧ Below old P d := by
  rcases plan.chosen d with e|⟨_,s,_⟩
  · exact ⟨PowerCofactorRank.exact_demand.mp (Plan.stay (S:=plan) a e),
      Plan.previous (S:=plan) (v:=d) (by omega) low⟩
  exact (o (PowerDoorTree.Ends.spec s.2.2).1).elim

theorem retain (c : PowerCofactorRank.Cut d) (ok : Valid d) (i : Inv P)
    (l : Below rank P d) : Q P d := by
  by_contra bad
  have prior:=(original ⟨ok,P,i,l,bad⟩ c.1.2 l).2
  exact bad (PowerCofactorRank.pay c ok i prior)

theorem remaining (a : Active rank d) : PowerHubRank.Remaining d := by
  rcases origin a with h|⟨v,s,_⟩
  · exact h.1
  obtain ⟨w,t⟩:=PowerHubRank.target (PowerCofactorRank.target s.2.2.2.1.spec.1)
  exact ⟨0,1,w,t,by decide⟩

theorem retained (a : Active rank d) : ¬PowerCofactorRank.Cut d := by
  obtain ⟨ok,_,i,l,bad⟩:=a
  exact fun c => bad (retain c ok i l)

def Demand (d : ℕ) :=
  PowerHubRank.Remaining d ∧ PowerOrbitTail.Keep d ∧ d%(9*2^87)≠7570 ∧
  (∀ t, d=line t → ¬Poles t) ∧ (Eligible d → ¬Paired d) ∧
  ¬PowerCofactorRank.Cut d ∧ (Door d → Primitive d) ∧
  (PowerCofactorRank.Demand d ∨ ∃! v, Moved d v) ∧ plan.Demand d

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    obtain ⟨_,_,_,c,_⟩:=remaining a
    have b:=PowerSignedBoundary.keep c
    refine ⟨remaining a,b.1,b.2,?_,fun e x => retained a (PowerCofactorRank.paired e x),
      retained a,fun h => primitive h (Plan.outside (S:=plan) a),origin a,Plan.exact_demand.mp a⟩
    intro t e p
    exact retained (e ▸ a : Active rank (line t)) (PowerCofactorRank.poles p)
  exact fun h => Plan.exact_demand.mpr h.2.2.2.2.2.2.2.2

noncomputable def stage : PowerRayState.Stage where
  level := plan.stage.level
  period := 294912
  residue := 7570
  demand := Demand
  at_residue := fun _ a => (exact_demand.mp a).2.1.1
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

#print axioms pay
#print axioms back
#print axioms top
#print axioms physical
#print axioms origin
#print axioms original
#print axioms retain
#print axioms remaining
#print axioms exact_demand
#print axioms open_steps_iff
end CollatzConjecture.PowerDoorRank
