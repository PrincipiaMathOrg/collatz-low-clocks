import Collatz.Ledger.PowerRightStage
import Collatz.Ledger.PowerOppositePhase

/-!
# Independent clocks at positive, negative and zero centres

The two arms can use different centres and different ordinary
relatives. A positive centre is connected to A(w), as is a
negative one. A zero centre can be used at a ternary unit w.
-/
namespace CollatzConjecture.PowerBridgePorts
open PowerRightReserve (rank Tab capL capT table discharge)
open PowerRightReplay (ready left_prior)
open PowerRightSupply (binary beta)
open PowerCofactorJoins (A B left turn right)
open PowerDoorDrop (doorL doorT doorR Ladder)
open PowerNormalizedDoors (Kind pair)
open PowerPositiveContact (Hit contact)
open PowerOppositePhase (via_A via_unit)
open Row314SmallerTransfers (Meets)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 4800000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {N w x y u d k m : ℕ} {D : Kind}

/-- The full pair of ladders, restricted at the actual caller. -/
def budget : Kind → ℕ → ℕ
  | .L,u => u/2
  | .T,u => u
  | .R,u => 2048*u

theorem available (p : 0<u) (s : Tab P (D.buyer u)) : Ladder P (budget D u) := by
  cases D with
  | R => exact ready p s
  | T => exact (PowerRightDrops.before_turn p s).1
  | L =>
    change Tab P (left u) at s
    change Ladder P (u/2)
    constructor
    · intro v l b
      apply s _ (doorL l)
      rw [capL l,capL p];unfold left;omega
    intro v l b
    apply s _ (doorT l)
    rw [capT l,capL p];unfold turn left;omega

inductive Port (N w x : ℕ) : Prop
  | minus {k m : ℕ} : Meets x (A (2^k*(3^m*w))) → 2^(k+m)*w≤N → Port N w x
  | five {k m : ℕ} : Meets x (B (2^k*(3^m*w))) → 2^k*(3^m*w)≤N → Port N w x
  | plus : Hit N w x → 2^300*w<N → Port N w x
  | zero : Meets x w → w%3≠0 → 2^300*w<N → PowerUnitFee.fee 40*w<N → Port N w x

theorem connect (i : Inv P) (l : Ladder P N) (p : 0<w) (a : Port N w x) : P x ↔ P (A w) := by
  cases a with
  | minus e g => exact (meet_labels i e).trans (binary i l p g)
  | five e g => exact (meet_labels i e).trans (beta i l p g)
  | plus e g => exact (contact i (left_prior l) e).trans (via_A i l p g).symm
  | zero e z g f =>
    exact (meet_labels i e).trans ((via_unit i (left_prior l) z g f).trans (via_A i l p g).symm)

def Join (N x y : ℕ) := ∃ w, 0<w ∧ Port N w x ∧ Port N w y

def Test (d : ℕ) := ∃ D : Kind, ∃ u, d=D.buyer u ∧ 0<u ∧
  Join (budget D u) (D.x (3^D.depth*u)) (D.y (3^D.depth*u))

theorem covered (h : Test d) (i : Inv P) (l : Below rank P d) : Q P d := by
  obtain ⟨D,u,rfl,p,w,q,a,b⟩:=h
  have m : PowerCofactorPaths.Door (D.buyer u) := by
    cases D
    · exact doorL p
    · exact doorT p
    exact doorR p
  refine discharge m (fun _ inv s => ?_) i l
  have v:=available (D:=D) p s
  exact (pair D inv p).mpr ((connect inv v q a).trans (connect inv v q b).symm)

theorem unused (a : Active rank d) : ¬Test d := by
  obtain ⟨_,P,i,l,n⟩:=a
  exact fun h => n (covered h i l)

def Demand (d : ℕ) := PowerRightStage.Demand d ∧ ¬Test d

theorem exact_demand : Active rank d ↔ Demand d :=
  ⟨fun a => ⟨PowerRightStage.exact_demand.mp a,unused a⟩,
    fun h => PowerRightStage.exact_demand.mpr h.1⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := by
  rw [PowerRightStage.open_steps_iff]
  exact ⟨fun f d h => f d h.1,fun f d h => f d (exact_demand.mp (PowerRightStage.exact_demand.mpr h))⟩

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b, Demand d → PowerRightStage.Match d b → ∀ P : ℕ → Prop,
      Inv P → Below rank P d → Below PowerDoorFocus.rank P b → Q P d := by
  rw [PowerRightStage.joint_iff]
  exact ⟨fun f d b h => f d b h.1,fun f d b h =>
    f d b (exact_demand.mp (PowerRightStage.exact_demand.mpr h))⟩

theorem with_groups : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → ∃ M,
      PowerFreeBatch.Frequent (fun k => PowerFreeBatch.Borrow ReachesOne M k → Q ReachesOne d) := by
  rw [open_steps_iff]
  constructor
  · intro f d a l
    exact ⟨1,0,0,fun _ _ => ⟨0,le_rfl,fun _ => f d a l⟩⟩
  intro f d a l
  obtain ⟨M,g⟩:=f d a l
  exact PowerFreeBatch.discharge invariant g

#print axioms available
#print axioms connect
#print axioms covered
#print axioms exact_demand
#print axioms open_steps_iff
#print axioms joint_iff
#print axioms with_groups
end CollatzConjecture.PowerBridgePorts
