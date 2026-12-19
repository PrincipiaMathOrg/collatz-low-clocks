import Collatz.Ledger.PowerGate504Binary
import Collatz.Ledger.PowerGate504D0
import Collatz.Ledger.PowerGate504D1
import Collatz.Ledger.PowerGate504D2
import Collatz.Ledger.PowerGate504D3
import Collatz.Ledger.PowerGate504D4
import Collatz.Ledger.PowerGate504D5
import Collatz.Ledger.PowerGate504D6
import Collatz.Ledger.PowerGate504D7
import Collatz.Ledger.PowerGate504D8

/-!
# A full payment for the second physical line of the 504 chart

The nine checked trees tile the ternary parameter space, starting at the
literal D caller. They cover 11,075 leaves with 38,769 physical comparisons.
The pointwise original-rank theorem and the sparse replay have distinct
Below hypotheses. Only A remains inside this chart.
-/

namespace CollatzConjecture.PowerGate504DAll
open PowerGate504DBase (line line_eq)
open PowerGate504Demand (InChart A D)
open PowerGate504Price (Inv X Y)
open PowerGate504Binary (Solves OldTest SparseTest)
open PowerThreadNeighbours (Holds split)
open PowerThreadLine (Separated Joined)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Valid)
open Row314ResidualBuyerRank (rank)
open Row314PrepaidFrontier (old)
open Row314CommonSparse (cost Needed)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

variable {P : ℕ → Prop} {h b : ℕ}

theorem entire : Holds line 0 1 :=
  split (r := 0) (m := 1)
    (split (r := 0) (m := 3) PowerGate504D0.all PowerGate504D3.all PowerGate504D6.all)
    (split (r := 1) (m := 3) PowerGate504D1.all PowerGate504D4.all PowerGate504D7.all)
    (split (r := 2) (m := 3) PowerGate504D2.all PowerGate504D5.all PowerGate504D8.all)

theorem covered (n : ℕ) : PowerThreadTernary.Covered (D n) := by
  simpa only [zero_add, one_mul, line_eq] using entire n

theorem at_rank (inv : Inv P) (n : ℕ) : Below rank P (D n) → Q P (D n) :=
  PowerThreadTernary.use_covered (covered n) inv

theorem paid (inv : Inv P) (n : ℕ) : Below old P (D n) → Q P (D n) :=
  (Row314CriticalHead.step inv _).mpr (at_rank inv n)

theorem sparse (inv : Inv P) (n : ℕ) (lo : Below cost P (D n)) : Q P (D n) :=
  paid inv n (Row314CommonSparse.earlier (PowerGate504Sparse.protectedD n) lo)

theorem joined (n : ℕ) : Joined (D n) :=
  PowerThreadLine.by_rank.mpr (fun _ inv => at_rank inv n)

theorem transfers (inv : Inv P) (n : ℕ) (lo : Below old P (D n)) :
    Q P (value X n) ↔ Q P (value Y n) :=
  (PowerGate504Price.parity inv lo).mp (paid inv n lo)

theorem chart (c : InChart b) (other : ∀ n, b≠A n) : Joined b := by
  by_cases hit : PowerGate504Demand.Left b
  · rcases hit with ⟨n,e⟩ | ⟨n,e⟩
    · exact (other n e).elim
    · rw [e]
      exact joined n
  exact PowerGate504Demand.other c hit

theorem residual (bad : Separated h) (c : InChart (parent h)) :
    ∃ n, parent h = A n := by
  by_contra no
  exact bad.2 (chart c (fun n e => no ⟨n,e⟩))

theorem chart_iff :
    (∀ b, InChart b → Joined b) ↔ ∀ n, Joined (A n) :=
  PowerGate504Demand.chart_iff.trans ⟨And.left, fun a => ⟨a, joined⟩⟩

def AtOld (P : ℕ → Prop) :=
  (∀ h, Separated h → ¬InChart (parent h) → Below rank P (parent h) → Q P (parent h)) ∧
  Solves old OldTest P

def Remaining (P : ℕ → Prop) :=
  (∀ b, Valid b → Needed b → ¬InChart b → Below cost P b → Q P b) ∧
  Solves cost SparseTest P

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AtOld ReachesOne := by
  refine PowerGate504Binary.original_iff.trans ?_
  exact ⟨fun e => ⟨e.1, e.2.1⟩, fun e =>
    ⟨e.1, e.2, fun n => (PowerGate504Sparse.original invariant n).mp (paid invariant n)⟩⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine PowerGate504Binary.open_steps_iff.trans ?_
  exact ⟨fun e => ⟨e.1, e.2.1⟩, fun e =>
    ⟨e.1, e.2, fun n => (PowerGate504Sparse.step invariant n).mp (sparse invariant n)⟩⟩

#print axioms entire
#print axioms covered
#print axioms at_rank
#print axioms paid
#print axioms sparse
#print axioms joined
#print axioms transfers
#print axioms chart
#print axioms residual
#print axioms chart_iff
#print axioms original_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerGate504DAll
