import Collatz.Ledger.PowerDirectProof
import Collatz.Ledger.PowerDirectForty

/-!
# Four direct rays and the complete 504 chart

All prices are evaluated with respect to the physical buyer. Only the
protected-buyer transfer is used on CommonSparse. At the residual rank
no actual Source can occur on any of these congruence classes.
-/
namespace CollatzConjecture.PowerDirectForest
open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Source rank)
open Row314CriticalTransfer (Valid)
open Row314CommonSparse (cost Needed)
open PowerGate504Price (Inv)
open PowerGate504Demand (InChart)
open ThreeLowPairRank (Q)
open PowerThreadTernary (Covered use_covered)
open PowerThreadLine (Joined)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 8000000
variable {P : ℕ → Prop} {h b : ℕ}

def Large (b : ℕ) :=
    (∃ n, b = 27023769890578 + 21134460321792*n) ∨
    (∃ n, b = 189640977565330 + 95105071448064*n) ∨
    (∃ n, b = 853384399043986 + 427972821516288*n) ∨
    (∃ n, b = 1517127820522642 + 760840571584512*n)

theorem purchase (p : Large b) : Covered b := by
  rcases p with ⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩
  · exact PowerDirectForty.purchase n
  · have cert := PowerDirectProof.line41 n
    rw [zero_add,one_mul] at cert
    exact cert
  · have cert := PowerDirectProof.line42 n
    rw [zero_add,one_mul] at cert
    exact cert
  · have cert := PowerDirectProof.line43 n
    rw [zero_add,one_mul] at cert
    exact cert

theorem at_rank (inv : Inv P) (p : Large b) : Below rank P b → Q P b :=
  use_covered (purchase p) inv

theorem paid (inv : Inv P) (p : Large b) : Below old P b → Q P b :=
  (Row314CriticalHead.step inv _).mpr (at_rank inv p)

theorem joined (p : Large b) : Joined b :=
  PowerThreadLine.by_rank.mpr (fun _ inv => at_rank inv p)

theorem sparse (inv : Inv P) (p : Large b) : Below cost P b → Q P b :=
  Row314CommonSparse.replay (by have k := (purchase p).1; omega) inv (at_rank inv p)

theorem no_source (src : Source h) : ¬Large (parent h) :=
  fun p => (PowerDirectForty.separated_iff.mpr src).2 (joined p)

def Outside (b : ℕ) := ¬InChart b ∧ ¬Large b

theorem outside (src : Source h) : Outside (parent h) :=
  ⟨PowerDirectForty.no_chart src,no_source src⟩

def AtOld (P : ℕ → Prop) :=
  ∀ h, Source h → Outside (parent h) → Below rank P (parent h) → Q P (parent h)

def Remaining (P : ℕ → Prop) :=
  ∀ b, Valid b → Needed b → Outside b → Below cost P b → Q P b

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AtOld ReachesOne := by
  refine PowerDirectForty.original_iff.trans ?_
  exact ⟨fun f h src o => f h src o.1 (PowerDirectForty.no_source src),
    fun f h src _ _ => f h src (outside src)⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine PowerDirectForty.open_steps_iff.trans ?_
  refine ⟨fun f b v n o => f b v n o.1 (fun t eq => o.2 (.inl ⟨t,eq⟩)),?_⟩
  intro f b v n off _
  by_cases p : Large b
  · exact sparse invariant p
  exact f b v n ⟨off,p⟩

#print axioms purchase
#print axioms at_rank
#print axioms paid
#print axioms joined
#print axioms sparse
#print axioms no_source
#print axioms outside
#print axioms original_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerDirectForest
