import Collatz.Ledger.PowerHalfRank
import Collatz.Ledger.PowerQuarterTable
import Collatz.Ledger.PowerRayState

/-!
# The single comparison at h = 2 modulo 8

At the previous level only h = 2 modulo 4 survived. The new table
settles the 6 branch and all offers land on the 2 branch. Each
physical call preserves the previous direct exclusions.
-/
namespace CollatzConjecture.PowerQuarterRank
open Row314CommonRank (Below parent Guard)
open Row314CriticalTransfer (Active Valid Inv)
open PowerRayPrice (Level)
open PowerRayState (Stage Step)
open PowerDirectForest (Outside)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form endpoint upper)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 65000
set_option maxHeartbeats 56000000
set_option exponentiation.threshold 8192

/-- The previous predicate is retained at the previous physical address. -/
noncomputable def start : Level where
  cost := PowerHalfRank.rank
  sep := PowerHalfRank.distinct
  shape := by
    intro b a
    refine ⟨(PowerHalfRank.position a).2.1,?_⟩
    have l:=(PowerDirectBid.address a).2
    change b≤PowerDirectBid.key PowerHalfRank.rule b ^ 2 +
      min b (PowerDirectBid.key PowerHalfRank.rule b)
    rw [min_eq_left l]
    exact Nat.le_add_left _ _

def priorDemand (b : ℕ) := ∃ h, b=parent h ∧ PowerHalfRank.Demand h

noncomputable def initial : Stage where
  level := start
  period := 1152
  residue := 658
  demand := priorDemand
  at_residue := fun _ a => (PowerHalfRank.position a).1
  exact_demand := by
    intro b
    change Active PowerHalfRank.rank b ↔ priorDemand b
    constructor
    · intro a
      obtain ⟨h,rfl,_⟩:=PowerDirectBid.guarded a
      exact ⟨h,rfl,PowerHalfRank.exact_demand.mp a⟩
    rintro ⟨h,rfl,d⟩
    exact PowerHalfRank.exact_demand.mpr d

theorem clear {s : PowerRayTable.Spec} {v d : ℕ} (p : PowerRayTable.Allowed s v d)
    (r : d%1152=658) : Outside d := by
  obtain ⟨_,_,_,a,b,c,e⟩:=p
  constructor
  · unfold PowerGate504Demand.InChart
    omega
  rintro (⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩)
  · exact a (Nat.add_mul_mod_self_left _ _ _)
  · exact b (Nat.add_mul_mod_self_left _ _ _)
  · exact c (Nat.add_mul_mod_self_left _ _ _)
  exact e (Nat.add_mul_mod_self_left _ _ _)

noncomputable def push : Step where
  prior := initial
  sheet := PowerQuarterTable.sheet
  apart := by decide +kernel
  size := by decide +kernel
  flat := by decide +kernel
  address := by decide +kernel
  split := by
    intro d r
    change d%1152=658 at r
    change d%2304=1810 ∨ d%2304=658
    omega

noncomputable def stage : Stage := push.advance
noncomputable abbrev rank := push.rank
abbrev Demand := push.Demand

variable {h d : ℕ} {P : ℕ → Prop}

theorem exact_demand : Active rank d ↔ Demand d := push.exact_demand

theorem residue (a : Active rank d) : d%2304=658 := push.restrict a

theorem only (a : Active rank (parent h)) : h%8=2 := by
  have r:=residue a
  unfold parent at r
  omega

theorem outside (a : Active rank d) : Outside d := by
  rcases push.inherit_or_used a with prior|⟨v,_,_,p⟩
  · have before:=push.prior.exact_demand.mpr prior
    exact (PowerHalfRank.position before).2.2
  have e:=residue a
  exact PowerQuarterRank.clear p (by omega)

theorem pay (row : h%8=6) (inv : Inv P) (l : Below rank P (parent h)) :
    Q P (parent h) := by
  by_contra bad
  have off : parent h%2304=1810 := by unfold parent;omega
  exact push.settle off ⟨⟨by unfold parent;omega,by unfold parent;omega⟩,P,inv,l,bad⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ stage.Remaining ReachesOne :=
  push.open_steps_iff

theorem line_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Q ReachesOne (658+2304*n) :=
  stage.line_iff (show 0<(658:ℕ) by decide)

def Test (P : ℕ → Prop) (n : ℕ) := P (209+729*n) ↔ P (1874+6561*n)

theorem normalize (inv : Inv P) (n : ℕ) : Q P (658+2304*n) ↔ Test P n := by
  have ep:=endpoints_labels inv (f:=⟨658,2304⟩) (j:=8) (k:=n) (by decide) (by decide)
  rw [show endpoint ⟨658,2304⟩ 8=⟨209,729⟩ by decide +kernel,
    show endpoint (upper ⟨658,2304⟩) 8=⟨1874,6561⟩ by decide +kernel] at ep
  exact iff_congr ep.1 ep.2

theorem normalized_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Test ReachesOne n := line_iff.trans (forall_congr' (normalize invariant))

#print axioms clear
#print axioms exact_demand
#print axioms residue
#print axioms only
#print axioms outside
#print axioms pay
#print axioms open_steps_iff
#print axioms line_iff
#print axioms normalize
#print axioms normalized_iff
end CollatzConjecture.PowerQuarterRank
