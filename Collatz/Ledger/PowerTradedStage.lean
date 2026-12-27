import Collatz.Ledger.PowerTradedDrops

/-!
# The joint reduction with the tapered price

A change of representative requires an earlier right edge.
In particular every surviving right buyer in the fully funded
tier has exactly the same representative at the previous price.
-/
namespace CollatzConjecture.PowerTradedStage
open PowerTradedPrice (cap capR Wide ceiling)
open PowerTradedRank (old rank same charged reserve distinct member left_rank turn_rank)
open PowerRightReserve (quote)
open PowerDoorFocus (plan)
open PowerCofactorJoins (left right turn)
open PowerCofactorPaths (Door)
open PowerCofactorRank (line Poles)
open PowerDoorOrder (Isolated)
open PowerClockBudget (Join)
open PowerDoorTree (grade gradeR Primitive Cut primitive)
open PowerDoorDrop (Unpaid doorL doorR doorT)
open PowerPositiveContact (Test)
open Row314CriticalTransfer (Active Link Inv exists_link)
open Row314CommonRank (Guard parent Below)
open ThreeLowPairRank (Q)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {d b x y N : ℕ} {P : ℕ → Prop}

def Moved (d b : ℕ) :=
  (∃ u, 0<u ∧ b=right u) ∧ (∀ v, 0<v → d=right v → ¬Wide v) ∧
    old b<old d ∧ rank d≤rank b ∧ rank d<cap b

theorem change (m : Link rank d old b) : d=b ∨ Moved d b := by
  by_cases eq : d=b
  · exact .inl eq
  right
  have f:=member m.active
  have g:=PowerRightReserve.member m.flip.active
  have r:=m.first_cost
  have s:=m.flip.first_cost
  have i : old d=PowerRightReserve.cap d := same f m.active
  have j : old b=PowerRightReserve.cap b := PowerRightReserve.charged m.flip.active
  have l : old b<old d := lt_of_le_of_ne s (by
    intro e
    exact eq (PowerRightStage.cap_equal f g (i.symm.trans (e.symm.trans j))))
  have t:=(PowerTradedRank.range d).1
  have a:=(PowerTradedRank.range b).2
  have c : rank d<cap b := by
    have b1 : rank b≤cap b := by rw [PowerTradedRank.at_door g];omega
    exact lt_of_le_of_ne (r.trans b1) (fun e =>
      eq (PowerTradedPrice.unique f g ((charged m.active).symm.trans e)))
  refine ⟨?_,?_,l,r,c⟩
  · obtain ⟨u,p,k|k|k⟩:=g
    · have e : rank b=old b := by rw [k,left_rank p];exact (PowerRightReserve.left_rank p).symm
      omega
    · exact ⟨u,p,k⟩
    have e : rank b=old b := by rw [k,turn_rank p];exact (PowerRightReserve.turn_rank p).symm
    omega
  intro v p e w
  have b1 : rank d=65537*old d := by
    rw [charged m.active,i,e,ceiling p w]
  omega

def Match (d b : ℕ) := Link rank d old b ∧ PowerBridgeChain.Demand b ∧ (d=b ∨ Moved d b)

theorem match_old (a : Active rank d) : ∃! b, Match d b := by
  obtain ⟨b,e,u⟩:=exists_link a PowerRightReserve.distinct
  exact ⟨b,⟨e,PowerBridgeChain.exact_demand.mp e.flip.active,change e⟩,fun c f => u c f.1⟩

theorem stays {u : ℕ} (p : 0<u) (w : Wide u) (m : Match (right u) b) : right u=b :=
  m.2.2.resolve_right fun z => z.2.1 u p rfl w

def Source (d b : ℕ) := Link rank d PowerDoorOrder.rank b ∧ PowerDoorOrder.Demand b

theorem source (a : Active rank d) : ∃! b, Source d b := by
  obtain ⟨b,e,u⟩:=exists_link a PowerDoorOrder.stage.level.sep
  exact ⟨b,⟨e,PowerDoorOrder.exact_demand.mp e.flip.active⟩,fun c f => u c f.1⟩

theorem interval (m : Source d b) (i : Inv P) (l : Below PowerDoorOrder.rank P b)
    (room : 2^4899*N≤b) (p : 0<x) (h : x≤N) (q : 0<y) (g : y≤N) : P x ↔ P y :=
  PowerDoorOrder.physical i m.1.flip.active l room p h q g

def Guarded (d : ℕ) := ∃ h, d=parent h ∧ Guard h ∧ ¬Row314PaidCrossed.PaidCrossed rank h

theorem guarded (a : Active rank d) : Guarded d := by
  obtain ⟨h,rfl,g⟩:=ownOne_admissible d (plan.address (member a)).1
  obtain ⟨_,P,i,l,bad⟩:=a
  exact ⟨h,rfl,g,fun q => bad (Row314PaidCrossed.pay i q l)⟩

structure Demand (d : ℕ) : Prop where
  door : Door d
  simple : Primitive d
  tree : ¬Cut d
  cofactor : ¬PowerCofactorRank.Cut d
  hub : PowerHubRank.Remaining d
  prior : PowerOrbitTail.Keep d
  residue : d%(9*2^87)≠7570
  clocks : ∀ t, d=line t → ¬Poles t ∧ Isolated t ∧ ¬Join t ∧ ¬PowerTernaryBudget.Hit 3592 t
  drops : Unpaid d
  positive : ¬Test d
  chain : ¬PowerBridgeChain.Test d
  guard : Guarded d
  expensive : cap d≤quote d
  matched : ∃! b, Match d b
  origin : ∃! b, Source d b

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    have h:=member a
    have k:=PowerTradedReplay.tree a
    obtain ⟨w,t⟩:=PowerHubRank.target (PowerCofactorRank.target h)
    have b:=PowerSignedBoundary.keep t
    exact ⟨h,primitive h k,k,fun c => c.1.2 h,⟨0,1,w,t,by decide⟩,b.1,b.2,
      fun _ e => PowerTradedReplay.residual (e ▸ a),PowerTradedDrops.unpaid a,
      PowerTradedReplay.unused a,PowerTradedReplay.excluded a,guarded a,(charged a).symm.le.trans (reserve a),match_old a,source a⟩
  intro h
  obtain ⟨_,m,_⟩:=h.matched
  exact m.1.active

def stage : PowerRayState.Stage where
  level := ⟨rank,distinct,fun d a => ⟨(plan.address (member a)).1,PowerTradedRank.size d⟩⟩
  period := 1179648
  residue := 302482
  demand := Demand
  at_residue := fun _ a => (PowerCofactorRank.target (member a)).1
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b, Demand d → Match d b → ∀ P : ℕ → Prop, Inv P → Below rank P d → Below old P b → Q P d := by
  constructor
  · intro ok d b h _ P i _ _
    have p:=(PowerDoorOrder.valid h.door).1
    exact PowerWalkRank.Plan.full ok i p (by omega)
  intro close
  apply open_steps_iff.mpr
  intro d a _
  obtain ⟨b,m,_⟩:=a.matched
  obtain ⟨P,i,l,r,no⟩:=m.1.separated
  exact (no (close d b a m P i l r)).elim

#print axioms change
#print axioms match_old
#print axioms stays
#print axioms interval
#print axioms guarded
#print axioms exact_demand
#print axioms open_steps_iff
#print axioms joint_iff
end
end CollatzConjecture.PowerTradedStage
