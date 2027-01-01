import Collatz.Ledger.PowerFortyProof
import Collatz.Ledger.Row314ExternalPartners
import Collatz.Ledger.Ray40WholeRayConsequence
import Collatz.Ledger.PowerGate504AAll

/-!
# All physical inputs of ray 40

A strict path under the old price pays for the actual agreement. The
external-partner theorem turns this into exclusion from Source, including
inputs where the three fixed gates have no funding. The second statement
uses the protected buyer in CommonSparse.
-/
namespace CollatzConjecture.PowerDirectForty
open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314ResidualBuyerRank (rank Source)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314CommonSparse (cost Needed)
open Row314CriticalTransfer (Valid)
open PowerGate504Price (Inv)
open PowerGate504Demand (InChart)
open ThreeLowPairRank (Q)
open PowerThreadTernary (Covered use_covered)
open PowerThreadLine (Joined Separated)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 8000000
variable {P : ℕ → Prop} {h b : ℕ}

theorem purchase (t : ℕ) : Covered (value caller t) := by
  have p := PowerFortyProof.line40 t
  rw [zero_add, one_mul] at p
  exact p

theorem at_rank (inv : Inv P) (t : ℕ) :
    Below rank P (value caller t) → Q P (value caller t) :=
  use_covered (purchase t) inv

theorem paid (inv : Inv P) (t : ℕ) :
    Below old P (value caller t) → Q P (value caller t) :=
  (Row314CriticalHead.step inv _).mpr (at_rank inv t)

theorem certificate : Ray40WholeRayConsequence.Cert :=
  fun t _ inv => paid inv t

theorem off_ray : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Ray40WholeRayConsequence.Remaining ReachesOne :=
  Ray40WholeRayConsequence.open_steps_iff certificate

theorem sparse (inv : Inv P) (t : ℕ) :
    Below cost P (value caller t) → Q P (value caller t) :=
  Row314CommonSparse.replay (by have f := (purchase t).1; omega) inv (at_rank inv t)

theorem joined (t : ℕ) : Joined (value caller t) :=
  PowerThreadLine.by_rank.mpr (fun _ inv => at_rank inv t)

theorem separated_iff : Separated h ↔ Source h := by
  refine ⟨And.left,fun src => ⟨src,fun p => ?_⟩⟩
  apply Row314ExternalPartners.original_wall src
  rw [Row314FundedBasin.supports_iff_path]
  exact PowerThreadLine.by_old.mp p

theorem no_source (src : Source h) (t : ℕ) : parent h ≠ value caller t := by
  intro eq
  exact (separated_iff.mpr src).2 (eq.symm ▸ joined t)

theorem no_chart (src : Source h) : ¬InChart (parent h) :=
  PowerGate504AAll.outside (separated_iff.mpr src)

def AtOld (P : ℕ → Prop) :=
  ∀ h, Source h → ¬InChart (parent h) → (∀ t, parent h ≠ value caller t) →
    Below rank P (parent h) → Q P (parent h)

def Remaining (P : ℕ → Prop) :=
  ∀ b, Valid b → Needed b → ¬InChart b → (∀ t, b ≠ value caller t) →
    Below cost P b → Q P b

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AtOld ReachesOne := by
  refine PowerGate504AAll.original_iff.trans ?_
  exact ⟨fun f h src outside _ => f h (separated_iff.mpr src) outside,
    fun f h s outside => f h s.1 outside (no_source s.1)⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine PowerGate504AAll.open_steps_iff.trans ?_
  refine ⟨fun f b v n outside _ => f b v n outside,?_⟩
  intro f b v n outside
  by_cases e : ∃ t, b = value caller t
  · obtain ⟨t,rfl⟩ := e
    exact sparse invariant t
  exact f b v n outside (fun t eq => e ⟨t,eq⟩)

#print axioms purchase
#print axioms at_rank
#print axioms paid
#print axioms certificate
#print axioms off_ray
#print axioms sparse
#print axioms joined
#print axioms separated_iff
#print axioms no_source
#print axioms no_chart
#print axioms original_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerDirectForty
