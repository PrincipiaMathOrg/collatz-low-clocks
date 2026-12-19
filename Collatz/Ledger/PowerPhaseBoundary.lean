import Collatz.Ledger.PowerPhaseRay

/-!
# Replaying the phase paths and both cancellations under the physical order

This retains every earlier demand at the same rank. A surviving physical
left caller also has to be tight at the pure k=0 left rank.
-/

namespace CollatzConjecture.PowerPhaseBoundary
open PowerTradedRank (rank old)
open PowerTradedStage (Match)
open PowerCofactorJoins (left)
open PowerLeftWalk (edge)
open PowerLeftFocus (cost toll strict_iff direct)
open PowerLeftDifference (n left_prior)
open PowerLeftAdjacent (ask)
open PowerPositiveContact (Join)
open PowerLeftDiamond (Cross)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

variable {v d : ℕ}

theorem tight (p : 0<v) (a : Active rank (left v)) : cost 0 v=toll 0 v := by
  apply le_antisymm (direct 0 p)
  by_contra! h
  obtain ⟨_,P,i,l,z⟩:=a
  have f:=(strict_iff 0 p).mp h P i (left_prior p l)
  exact z (by simpa only [edge,pow_zero,one_mul] using f)

def First (v : ℕ) := ∃ w H, 0<w ∧ 381≤H ∧ 3^40*(3*v)=1+2^H*w
def Last (v : ℕ) := ∃ w H, 0<w ∧ 384≤H ∧ 3^42*(9*v)=5+2^H*w

theorem three (p : 0<v) (a : Active rank (left (3*v))) :
    ¬First v ∧ ¬Join (3*v) (n 0 v-5) (n 0 v-7) := by
  have h:=(tight (by omega : 0<3*v) a).not_lt
  refine ⟨?_,fun g => h (PowerLeftZeroSwap.contacts p g)⟩
  rintro ⟨_,_,q,b,e⟩
  exact h (PowerLeftZeroSwap.zero p q b e)

theorem nine (p : 0<v) (a : Active rank (left (9*v))) :
    ¬Last v ∧ ¬Cross (9*v) := by
  have h:=(tight (by omega : 0<9*v) a).not_lt
  refine ⟨?_,fun g => h (PowerLeftDiamond.strict p (by simpa using g))⟩
  rintro ⟨_,_,q,b,e⟩
  exact h (PowerTurnZeroSwap.zero p q b e)

theorem excluded (p : 0<v) : ¬Active rank (left (ask v)) := by
  intro h
  exact (tight (by unfold ask;positivity : 0<ask v) h).not_lt (PowerPhaseRay.strict p)

structure Demand (d : ℕ) : Prop where
  earlier : PowerTradedBoundary.Demand d
  left_tight : ∀ v, 0<v → d=left v → cost 0 v=toll 0 v
  phases : ∀ v, 0<v → d≠left (ask v)
  third : ∀ v, 0<v → d=left (3*v) → ¬First v ∧ ¬Join (3*v) (n 0 v-5) (n 0 v-7)
  ninth : ∀ v, 0<v → d=left (9*v) → ¬Last v ∧ ¬Cross (9*v)

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    exact ⟨PowerTradedBoundary.exact_demand.mp a,fun _ p e => tight p (e ▸ a),
      fun _ p e => excluded p (e ▸ a),fun _ p e => three p (e ▸ a),fun _ p e => nine p (e ▸ a)⟩
  exact fun h => PowerTradedBoundary.exact_demand.mpr h.earlier

noncomputable def stage : PowerRayState.Stage where
  level := PowerTradedBoundary.stage.level
  period := 1179648
  residue := 302482
  demand := Demand
  at_residue := PowerTradedBoundary.stage.at_residue
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b, Demand d → Match d b → ∀ P : ℕ → Prop, Inv P → Below rank P d → Below old P b → Q P d := by
  rw [PowerTradedBoundary.joint_iff]
  exact ⟨fun f d b h => f d b h.earlier,fun f d b h =>
    f d b (exact_demand.mp (PowerTradedBoundary.exact_demand.mpr h))⟩

/-- Use the shared earlier grants while the temporary group is available. -/
theorem with_groups : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b, Demand d → Match d b → ∀ P : ℕ → Prop, Inv P → Below rank P d → Below old P b →
      ∃ M, PowerFreeBatch.Frequent (fun k => PowerFreeBatch.Borrow P M k → Q P d) := by
  rw [joint_iff]
  constructor
  · intro f d b h m P i l r
    exact ⟨1,0,0,fun _ _ => ⟨0,le_rfl,fun _ => f d b h m P i l r⟩⟩
  intro f d b h m P i l r
  obtain ⟨M,g⟩:=f d b h m P i l r
  exact PowerFreeBatch.discharge i g

#print axioms tight
#print axioms three
#print axioms nine
#print axioms excluded
#print axioms exact_demand
#print axioms open_steps_iff
#print axioms joint_iff
#print axioms with_groups
end CollatzConjecture.PowerPhaseBoundary
