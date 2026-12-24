import Collatz.Ledger.PowerSixtyFourthRank
import Collatz.Ledger.PowerOneTwentyEighthTable

/-!
# The single comparison at h = 26 modulo 256

At the previous level only h = 26 modulo 128 survived. The new table
settles the 154 branch and all offers land on the 26 branch. Each
physical call preserves the previous direct exclusions.
-/
namespace CollatzConjecture.PowerOneTwentyEighthRank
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

noncomputable def push : Step where
  prior := PowerSixtyFourthRank.stage
  sheet := PowerOneTwentyEighthTable.sheet
  apart := by decide +kernel
  size := by decide +kernel
  flat := by decide +kernel
  address := by decide +kernel
  split := by
    intro d r
    change d%36864=7570 at r
    change d%73728=44434 ∨ d%73728=7570
    omega

noncomputable def stage : Stage := push.advance
noncomputable abbrev rank := push.rank
abbrev Demand := push.Demand

variable {h d : ℕ} {P : ℕ → Prop}

theorem exact_demand : Active rank d ↔ Demand d := push.exact_demand

theorem residue (a : Active rank d) : d%73728=7570 := push.restrict a

theorem only (a : Active rank (parent h)) : h%256=26 := by
  have r:=residue a
  unfold parent at r
  omega

theorem outside (a : Active rank d) : Outside d := by
  rcases push.inherit_or_used a with prior|⟨v,_,_,p⟩
  · have before:=push.prior.exact_demand.mpr prior
    exact PowerSixtyFourthRank.outside before
  have e:=residue a
  exact PowerQuarterRank.clear p (by omega)

theorem pay (row : h%256=154) (inv : Inv P) (l : Below rank P (parent h)) :
    Q P (parent h) := by
  by_contra bad
  have off : parent h%73728=44434 := by unfold parent;omega
  exact push.settle off ⟨⟨by unfold parent;omega,by unfold parent;omega⟩,P,inv,l,bad⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ stage.Remaining ReachesOne :=
  push.open_steps_iff

theorem line_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Q ReachesOne (7570+73728*n) :=
  stage.line_iff (show 0<(7570:ℕ) by decide)

def Test (P : ℕ → Prop) (n : ℕ) := P (2024+19683*n) ↔ P (2021+19683*n)

theorem normalize (inv : Inv P) (n : ℕ) : Q P (7570+73728*n) ↔ Test P n := by
  have ep:=endpoints_labels inv (f:=⟨7570,73728⟩) (j:=13) (k:=n) (by decide) (by decide)
  rw [show endpoint ⟨7570,73728⟩ 13=⟨2024,19683⟩ by decide +kernel,
    show endpoint (upper ⟨7570,73728⟩) 13=⟨2021,19683⟩ by decide +kernel] at ep
  exact iff_congr ep.1 ep.2

theorem normalized_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Test ReachesOne n := line_iff.trans (forall_congr' (normalize invariant))

#print axioms exact_demand
#print axioms residue
#print axioms only
#print axioms outside
#print axioms pay
#print axioms open_steps_iff
#print axioms line_iff
#print axioms normalize
#print axioms normalized_iff
end CollatzConjecture.PowerOneTwentyEighthRank
