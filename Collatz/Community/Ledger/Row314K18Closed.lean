import Collatz.Community.Ledger.Row314K18Cover
import Collatz.Community.Ledger.Row314NeighbourGraph
import Collatz.Community.Ledger.Row314Ray29Pivots

/- The special k=18 line has its actual price. It is paid outright.
   At the retained rank every other source in this phase is marked. -/
namespace CollatzConjecture.Row314K18Closed
open Row314TernaryCallers (Special Admitted)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below parent)
open Row314CertifiedBudgetRank (Supports)
open Row314CriticalTransfer (Inv)
open Row314ResidualBuyerRank (Source rank)
open Row314Ray29Transfer (B)
open ThreeLowPairRank (Q)
open RayFortyClass1841 (Mark)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096

theorem supports (n : ℕ) :
    Supports old (12795861003431698+23110532361879552*n)
      (old (12795861003431698+23110532361879552*n)) :=
  Row314K18Cover.supports_of_price Row314NeighbourGraph.actual18 n

theorem special {b : ℕ} (hit : Special b) : Supports old b (old b) := by
  obtain ⟨t,rfl⟩ := hit
  exact supports t

theorem shield18 {b : ℕ} (phase : b%150994944=129265426) (sh : Shield b) :
    Supports old b (old b) :=
  special ((Row314TernaryCallers.special18 phase).mp sh)

theorem pay18 {b : ℕ} (phase : b%150994944=129265426) (sh : Shield b)
    {P : ℕ → Prop} (inv : Inv P) : Below rank P b → Q P b :=
  (Row314CriticalHead.step inv _).mp (shield18 phase sh P inv)

def After (b : ℕ) : Prop :=
  ¬ Special b ∧ (b%18874368=16019218 → Shield b → Admitted b) ∧
    (b%150994944=129265426 → ¬ Shield b ∧ Mark Extra b ∧ old b=b)

theorem retained {h : ℕ} (src : Source h) (off : ¬ Special (parent h)) : After (parent h) := by
  classical
  refine ⟨off,fun phase sh => ((Row314TernaryCallers.classify phase).mp sh).resolve_right off,?_⟩
  intro phase
  have notSh : ¬ Shield (parent h) := fun sh => off ((Row314TernaryCallers.special18 phase).mp sh)
  rcases src.stalled with ⟨_,sh⟩|⟨m,_⟩
  · exact (notSh sh).elim
  exact ⟨notSh,m,Row314CostlyTerminalLift.at_discount m⟩

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t, parent h=B t → ¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t) →
    After (parent h) → Below rank P (parent h) → Q P (parent h)

theorem reduction {P : ℕ → Prop} (inv : Inv P) :
    Row314Ray29Pivots.Remaining P ↔ Remaining P := by
  refine ⟨fun prev h g no _ => prev h g no,?_⟩
  rintro rest h ⟨j,c,m,f⟩ no
  by_cases hit : Special (parent h)
  · exact (Row314CriticalHead.step inv _).mp (special hit P inv)
  exact rest h ⟨j,c,m,f⟩ no (retained f.kept.1.original.1.1 hit)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray29Pivots.open_steps_iff.trans (reduction reachesOne_shortcut_invariant)

#print axioms supports
#print axioms special
#print axioms shield18
#print axioms pay18
#print axioms retained
#print axioms reduction
#print axioms open_steps_iff
end CollatzConjecture.Row314K18Closed
