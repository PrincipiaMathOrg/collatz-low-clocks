import Collatz.Community.Ledger.OriginalSignedWallTerminalClass
import Collatz.Community.Ledger.OriginalSignedWallTerminalExitPrice
import Collatz.Community.Ledger.OriginalSignedWallTerminalWindow
import Collatz.Community.Ledger.OriginalSignedWallStationaryDomain

/-! # A paid change of rational center after an exactly exhausted descent

The endpoint Z has no further stationary step. Its ternary residue decides
whether the different thirty-step comparison exists. This residue can be
prescribed at every original binary grade and every stationary run length.
-/
namespace CollatzConjecture.OriginalSignedWallTerminalEscape

open OriginalSignedWallIteration (centered Run ExactChain)
open OriginalSignedWallTerminalExit (Exit Address)
open OriginalSignedWallIterationTariff (tariff)
open OriginalSinglePairReduction (Coupled upper Invariant)
open OriginalReturnClockBarrier (Barrier)
open OriginalSignedWallFixedGradeDelay (Apart)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)

private theorem end_dyadic {C Z k : ℕ} (run : Run k C Z) (start : 2^8∣C+6) : 2^8∣Z+6 := by
  induction run with
  | zero => exact start
  | succ e _ ih => exact ih ((by decide : 2^8∣2^16).trans e.bounds.2.2.2.2.1)

theorem terminal_price {d k w B C Z : ℕ} (chain : ExactChain d k w B C Z) (repeated : 0<k) :
    ¬S Z ∧ V Z=tariff*Z := by
  have outside := OriginalSignedWallStationaryDomain.terminal_of_valuations
    (by rw [OriginalSignedWallTerminalPrecision.terminal chain];omega) chain.lastGrade.ge
  refine ⟨outside,?_⟩
  unfold V TriplingOneFamilySparseRequests.rank
  exact ite_eq_right outside

structure Escape (d k w B C Z Y : ℕ) : Prop where
  chain : ExactChain d k w B C Z
  exit : Exit Z Y

theorem exists_iff {d k w B C Z : ℕ} (chain : ExactChain d k w B C Z) :
    (∃ Y, Escape d k w B C Z Y) ↔ Address Z := by
  refine ⟨fun ⟨_,h⟩=>h.exit.address,fun a=>?_⟩
  obtain ⟨Y,e⟩:=OriginalSignedWallTerminalExit.exists_exit (end_dyadic chain.run chain.dyadic) a
  exact ⟨Y,chain,e⟩

theorem Escape.paths {d k w B C Z Y : ℕ} (p : Escape d k w B C Z Y) :
    Coupled B Y ∧ Coupled C Y := by
  have fromC:=(p.chain.run.coupled p.chain.dyadic).trans p.exit.coupled
  exact ⟨p.chain.first.same_pair.coupled.trans fromC,fromC⟩

theorem Escape.paid {d k w B C Z Y : ℕ} (p : Escape d k w B C Z Y) (repeated : 0<k) :
    V Y<V Z := by
  rw [(OriginalSignedWallTerminalExitPrice.exit_rank p.exit).2,(terminal_price p.chain repeated).2]
  exact Nat.mul_lt_mul_of_pos_left p.exit.smaller (by decide)

/-- The earlier terminal can be strictly too expensive while its new
ordinary child fits the actual original induction bound. -/
theorem Escape.crosses_cutoff {d k w B C Z Y : ℕ} (p : Escape d k w B C Z Y)
    (early : 527≤k) (late : k<530) : V Y<V B ∧ V B<V Z := by
  constructor
  · exact (OriginalSignedWallTerminalExitPrice.original_ranks p.chain p.exit).2.mpr early
  · have rankB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse p.chain.first.parent_sparse
    rw [rankB,(terminal_price p.chain (by omega)).2]
    have eqn:=p.chain.first.same_pair.equation
    have high:=OriginalSignedWallIterationTariff.first_threshold eqn p.chain.run p.chain.first.same_pair.positive
    have unequal : B≠tariff*Z := by
      intro same
      have pr:=TriplingOneFamilySparseRequests.sparse_profile p.chain.first.parent_sparse
      have phase : B%9=1 := by omega
      rw [same] at phase
      change (1769481*Z)%9=1 at phase
      omega
    have ncheap : ¬tariff*Z<B := fun cheap=>by have used:=high.mp cheap;omega
    exact lt_of_le_of_ne (Nat.le_of_not_gt ncheap) unequal

theorem Escape.callback {d k w B C Z Y : ℕ} (p : Escape d k w B C Z Y) (long : 527≤k)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : P B↔P (upper B) :=
  (p.paths.1.agreement inv).mpr (below Y p.exit.positive p.exit.admitted
    ((OriginalSignedWallTerminalExitPrice.original_ranks p.chain p.exit).2.mpr long))

/-- Any finite initial delay and any finite number of stationary edges
are compatible with a further smaller ordinary comparison. -/
theorem cofinal (d k N L : ℕ) (deep : 244≤d) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y, L<B ∧ Escape d k w B C Z Y ∧ Apart B N ∧
      Barrier Z (2+38*k) ∧ (OriginalSignedWallTerminalExit.mass Y).factorization 2=46+38*k := by
  obtain ⟨w,large,odd,B,C,Z,big,chain,addr,apart⟩:=
    OriginalSignedWallTerminalClass.cofinal d k 21 8490970459 N L deep (by decide)
      OriginalSignedWallTerminalClass.exit_value
  obtain ⟨Y,exit⟩:=(exists_iff chain).mpr addr
  refine ⟨w,large,odd,B,C,Z,Y,big,exit,apart,OriginalSignedWallTerminalWindow.terminal chain,?_⟩
  rw [exit.exit.binary,OriginalSignedWallTerminalPrecision.terminal chain];omega

#print axioms cofinal
#print axioms Escape.crosses_cutoff
#print axioms Escape.callback
end CollatzConjecture.OriginalSignedWallTerminalEscape
