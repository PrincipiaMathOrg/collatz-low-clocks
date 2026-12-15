import Collatz.Ledger.PowerGate504AProof
import Collatz.Ledger.PowerGate504DAll

/-!
# Excluding the whole 504 chart at both caller prices

The 183 tiles are a kernel-checked ternary partition of A, with
948,201 leaves through depth 30. D and the third line have their own
certificates. The only transfer to the sparse rank uses protection
of the actual buyer. The two reductions have separate Below hypotheses.
-/
namespace CollatzConjecture.PowerGate504AAll
open PowerGate504AProof (entire)
open PowerGate504Demand (A G InChart)
open PowerGate504Price (Inv)
open PowerGate504Binary (line addr)
open PowerThreadLine (Separated Joined)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Valid)
open Row314ResidualBuyerRank (rank)
open Row314PrepaidFrontier (old)
open Row314CommonSparse (cost Needed)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 8000000
variable {P : ℕ → Prop} {h b : ℕ}

theorem covered (n : ℕ) : PowerThreadTernary.Covered (A n) := by
  simpa only [zero_add, one_mul, addr] using entire n

theorem at_rank (inv : Inv P) (n : ℕ) : Below rank P (A n) → Q P (A n) :=
  PowerThreadTernary.use_covered (covered n) inv

theorem paid (inv : Inv P) (n : ℕ) : Below old P (A n) → Q P (A n) :=
  (Row314CriticalHead.step inv _).mpr (at_rank inv n)

theorem sparse (inv : Inv P) (n : ℕ) (lo : Below cost P (A n)) : Q P (A n) :=
  paid inv n (Row314CommonSparse.earlier
    (Row314CommonSparse.protected_at (by unfold A G; omega)) lo)

theorem joined (n : ℕ) : Joined (A n) :=
  PowerThreadLine.by_rank.mpr (fun _ inv => at_rank inv n)

theorem chart : ∀ b, InChart b → Joined b :=
  PowerGate504DAll.chart_iff.mpr joined

theorem chart_rank (inv : Inv P) (c : InChart b) : Below rank P b → Q P b :=
  PowerThreadLine.by_rank.mp (chart _ c) P inv

theorem chart_old (inv : Inv P) (c : InChart b) : Below old P b → Q P b :=
  (Row314CriticalHead.step inv _).mpr (chart_rank inv c)

theorem chart_sparse (inv : Inv P) (c : InChart b) (lo : Below cost P b) : Q P b := by
  have u := (PowerGate504Demand.base c).1
  exact chart_old inv c (Row314CommonSparse.earlier
    (Row314CommonSparse.protected_at (by omega)) lo)

theorem outside (s : Separated h) : ¬InChart (parent h) :=
  fun c => s.2 (chart _ c)

def AtOld (P : ℕ → Prop) :=
  ∀ h, Separated h → ¬InChart (parent h) → Below rank P (parent h) → Q P (parent h)

def Remaining (P : ℕ → Prop) :=
  ∀ b, Valid b → Needed b → ¬InChart b → Below cost P b → Q P b

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AtOld ReachesOne := by
  refine PowerGate504DAll.original_iff.trans ?_
  exact ⟨And.left,fun e => ⟨e,(PowerGate504Binary.old_iff invariant).mp (at_rank invariant)⟩⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine PowerGate504DAll.open_steps_iff.trans ?_
  exact ⟨And.left,fun e => ⟨e,(PowerGate504Binary.sparse_iff invariant).mp (sparse invariant)⟩⟩

#print axioms covered
#print axioms at_rank
#print axioms paid
#print axioms sparse
#print axioms joined
#print axioms chart
#print axioms chart_rank
#print axioms chart_old
#print axioms chart_sparse
#print axioms outside
#print axioms original_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerGate504AAll
