import Collatz.Community.Ledger.Row314Depth15CancelledBank
import Collatz.Community.Ledger.Row314Depth15Residual

set_option maxRecDepth 100000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.Row314Depth15CancelledResidual

open ThreeLowPairRank (Q)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314Depth15ExpandingReturns (index)
open Row314Depth15Residual (Uncovered OnUncovered expCuts)
open Row314Depth15CancelledExamples

private def MissDirect (d s : ℕ) (r : ℕ × ℕ) : Prop :=
  2^r.1∣2^d ∧ s%2^r.1≠r.2

private instance (d s : ℕ) (r : ℕ × ℕ) : Decidable (MissDirect d s r) := by
  unfold MissDirect
  infer_instance

private def MissReturn (d s : ℕ) (r : ℕ × ℕ) : Prop :=
  65536∣2^d ∧ 65536∣r.2 ∧ r.1≤r.2 ∧ (s+r.1)%65536≠0

private instance (d s : ℕ) (r : ℕ × ℕ) : Decidable (MissReturn d s r) := by
  unfold MissReturn
  infer_instance

private theorem old_uncovered {d s : ℕ}
    (direct : Row314Depth15DirectCover.rays.all (fun r => decide (MissDirect d s r))=true)
    (reverse : expCuts.all (fun r => decide (MissReturn d s r))=true) (z : ℕ) :
    Uncovered (s+2^d*z) := by
  constructor
  · intro r has
    obtain ⟨dvd,apart⟩ := of_decide_eq_true (List.all_eq_true.mp direct r has)
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd z),
      Nat.add_zero,Nat.mod_mod]
    exact apart
  · intro r has w eq
    obtain ⟨divStep,divRay,large,apart⟩ :=
      of_decide_eq_true (List.all_eq_true.mp reverse r has)
    have noTrunc : r.1≤r.2*(w+1) :=
      large.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    have addEq : s+r.1+2^d*z=r.2*(w+1) := by omega
    have m := congrArg (fun n : ℕ => n%65536) addEq
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left divRay _),Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left divStep _),Nat.add_zero,Nat.mod_mod] at m
    exact apart m

theorem previously_uncovered1 (z : ℕ) : Uncovered (indexParameter1 z) :=
  old_uncovered (by decide +kernel) (by decide +kernel) z

theorem previously_uncovered2 (z : ℕ) : Uncovered (indexParameter2 z) :=
  old_uncovered (by decide +kernel) (by decide +kernel) z

private def MissPrior (x : Row314Depth15CancelledBank.Bridge) : Prop :=
  Row314Depth15DirectCover.rays.all (fun r => decide (MissDirect x.depth x.residue r))=true ∧
  expCuts.all (fun r => decide (MissReturn x.depth x.residue r))=true

private instance (x : Row314Depth15CancelledBank.Bridge) : Decidable (MissPrior x) := by
  unfold MissPrior
  infer_instance

private theorem bank_misses_prior :
    Row314Depth15CancelledBank.bank.all (fun x => decide (MissPrior x))=true := by
  decide +kernel

theorem previously_uncovered_of_bank {x : Row314Depth15CancelledBank.Bridge}
    (mem : x∈Row314Depth15CancelledBank.bank) (z : ℕ) :
    Uncovered (x.residue+2^x.depth*z) := by
  obtain ⟨direct,reverse⟩ : MissPrior x :=
    of_decide_eq_true (List.all_eq_true.mp bank_misses_prior x mem)
  exact old_uncovered direct reverse z

def Survives (v : ℕ) : Prop :=
  Uncovered v ∧ ∀ row∈Row314Depth15CancelledBank.bank, v%2^row.depth≠row.residue

def AfterCancellation (P : ℕ → Prop) : Prop :=
  ∀ v, Survives v → Source (index v) → ¬Purchased (parent (index v)) →
    Below rank P (parent (index v)) → Q P (parent (index v))

theorem uncovered_iff_after_cancellation {P : ℕ → Prop} : OnUncovered P ↔ AfterCancellation P := by
  refine ⟨fun prior v live => prior v live.1, ?_⟩
  intro next v live source
  exact next v ⟨live,fun row mem hit =>
    Row314Depth15CancelledBank.no_source_of_mod mem hit source⟩ source

#print axioms previously_uncovered1
#print axioms previously_uncovered2
#print axioms previously_uncovered_of_bank
#print axioms uncovered_iff_after_cancellation
end CollatzConjecture.Row314Depth15CancelledResidual
