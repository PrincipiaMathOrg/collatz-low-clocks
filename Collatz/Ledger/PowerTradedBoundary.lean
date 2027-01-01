import Collatz.Ledger.PowerTradedStage
import Collatz.Ledger.PowerTradedRows

/-!
# What a right buyer must still avoid

Near every nonzero integer centre the relative sign is decided by
the centre itself. The interval from 1 to 8 is unconditional. The
two unbounded parts use actual entries to signed or positive cycles.
No global assertion about these orbits is used.
-/
namespace CollatzConjecture.PowerTradedBoundary
open PowerTradedRank (rank old)
open PowerTradedPrice (Wide)
open PowerTradedStage (Match)
open PowerTradedJoin (Test)
open PowerCofactorJoins (right)
open PowerRationalCentre (Center)
open PowerSignedLifts (Entry)
open Row314CriticalTransfer (Active Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 5200000
set_option maxRecDepth 60000

variable {u d m w H : ℕ}

def Negative (u : ℕ) := ∃ m w H, 0<w ∧ Entry m 0 H ∧ Entry (3*m+10) 1 H ∧
  3^42*u-5+m=2^H*w

def Middle (u : ℕ) := ∃ b w H, 1≤b ∧ b≤8 ∧ 0<w ∧ 420≤H ∧ 3^42*u=b+2^H*w

def Positive (u : ℕ) := ∃ b k, Center .R b k ∧ b<3^42*u ∧
  3^42*u ≡ b [MOD PowerRationalRows.span k]

theorem forbidden (p : 0<u) (h : Wide u) (a : Active rank (right u)) :
    ¬Negative u ∧ ¬Middle u ∧ ¬Positive u := by
  have z:=PowerTradedReplay.unused a
  obtain ⟨_,P,i,l,n⟩:=a
  refine ⟨?_,?_,?_⟩
  · rintro ⟨m,w,H,q,f,g,e⟩
    exact n (PowerTradedJoin.paid p h q f g e i l)
  · rintro ⟨b,w,H,k,j,q,t,e⟩
    exact n (PowerTradedRows.row p h q k j t e i l)
  rintro ⟨b,k,c,a,e⟩
  exact z (PowerRationalRows.multiple (u:=u) c a e)

structure Demand (d : ℕ) : Prop where
  earlier : PowerTradedStage.Demand d
  contacts : ¬Test d
  right_boundaries : ∀ u, 0<u → d=right u → Wide u → ¬Negative u ∧ ¬Middle u ∧ ¬Positive u

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    refine ⟨PowerTradedStage.exact_demand.mp a,?_,fun _ p e h => forbidden p h (e ▸ a)⟩
    obtain ⟨_,P,i,l,n⟩:=a
    exact fun f => n (PowerTradedJoin.covered f i l)
  exact fun h => PowerTradedStage.exact_demand.mpr h.earlier

noncomputable def stage : PowerRayState.Stage where
  level := PowerTradedStage.stage.level
  period := 1179648
  residue := 302482
  demand := Demand
  at_residue := PowerTradedStage.stage.at_residue
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b, Demand d → Match d b → ∀ P : ℕ → Prop, Inv P → Below rank P d → Below old P b → Q P d := by
  rw [PowerTradedStage.joint_iff]
  exact ⟨fun f d b h => f d b h.earlier,fun f d b h =>
    f d b (exact_demand.mp (PowerTradedStage.exact_demand.mpr h))⟩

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

#print axioms forbidden
#print axioms exact_demand
#print axioms open_steps_iff
#print axioms joint_iff
#print axioms with_groups
end CollatzConjecture.PowerTradedBoundary
