import Collatz.Community.Ledger.OriginalDisjointCycleTerminal
import Collatz.Community.Ledger.OriginalDisjointCyclePrice
import Collatz.Community.Ledger.OriginalRowZeroPrimitiveCutoff
import Collatz.Community.Ledger.OriginalRemainingPairAlternative

/-! # Strict original descent and the historical test on the 290-step family

Each nonempty run connects the two outer arms to one strictly cheaper
original pair. Four hundred and seven edges provide a fixed-clock
upper inverse in the original binary horizon. At this depth both
original labels can also be funded directly from the two terminal orbits.
-/
namespace CollatzConjecture.OriginalDisjointCycleInduction

open Function
open OriginalDisjointCycleChart (period odds mass Edge)
open OriginalDisjointCycleTerminal (Run)
open OriginalDisjointCyclePrice (Balance)
open OriginalSinglePairReduction (Coupled upper Invariant Q)
open OriginalParentReturnWords (Meet)
open OriginalFiniteGateReduction (Earlier)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
open private pass from Collatz.Community.Ledger.OriginalRowZeroPrimitiveCutoff
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 12000

theorem balance {H k P Z : ℕ} (way : Run H k P Z) : Balance k P Z := by
  induction way with
  | zero => simp [Balance]
  | @succ k P C Z root edge tail ih =>
    change (3^odds)^(k+1)*mass Z=(2^period)^(k+1)*mass P
    change (3^odds)^k*mass Z=(2^period)^k*mass C at ih
    have one:=OriginalDisjointCycleChart.Edge.centered (show Edge P C from edge)
    calc
      _ = 3^odds*((3^odds)^k*mass Z) := by rw [pow_succ];ring
      _ = (2^period)^k*(3^odds*mass C) := by rw [ih];ring
      _ = _ := by rw [one,pow_succ];ring

/-- Both ordinary components connect to the same cheaper admissible gate.
This conclusion holds independently of the direct-meeting search window. -/
theorem single {H k P Z : ℕ} (way : Run H (k+1) P Z) : Earlier V P Z ∧ Coupled P Z := by
  have large:=way.last.large
  have phase:=way.last.profile
  exact ⟨⟨by omega,by omega,OriginalDisjointCycleTerminal.Run.rank way⟩,
    .inl ⟨⟨2,_,(OriginalDisjointCycleTerminal.Run.lower way).symm⟩,
      ⟨0,_,(OriginalDisjointCycleTerminal.Run.upper way).symm⟩⟩⟩

private theorem split_path {a b H P Z : ℕ} (way : Run H (a+b) P Z) :
    ∃ X, Run H a P X ∧ Run H b X Z := by
  induction a generalizing P with
  | zero => exact ⟨P,.zero way.first,by simpa using way⟩
  | succ a ih =>
    rw [Nat.succ_add] at way
    cases way with
    | succ root edge tail =>
      obtain ⟨X,front,back⟩:=ih tail
      exact ⟨X,.succ root edge front,back⟩

theorem original_step {k H P Z : ℕ} (way : Run H k P Z) (deep : 407 ≤ k)
    {I : ℕ→Prop} (inv : Invariant I) (below : TriplingAgreementBelowWith V I P) :
    (I P ↔ I 1) ∧ (I (upper P) ↔ I 1) ∧ Q I P :=
  OriginalDisjointCyclePrice.step (balance way) (OriginalDisjointCyclePrice.large_terminal
    (balance way) (by omega)) deep (OriginalDisjointCycleTerminal.Run.lower way)
    (OriginalDisjointCycleTerminal.Run.upper way) way.first.sparse inv below

/-- At every depth beyond the cutoff the first 407 edges alone give the
same literal incoming clock, including at the smallest allowable parent. -/
theorem upper_witness {k H P Z : ℕ} (way : Run H k P Z) (deep : 407 ≤ k) :
    ∃ y, 0 < y ∧ 196609*y ≤ P ∧ 118032 ≤ P.log2+1 ∧ T^[118032] y=upper P := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le deep
  obtain ⟨X,front,_⟩:=split_path way
  have mat:=balance front
  have size:=OriginalDisjointCyclePrice.large_terminal mat (by decide)
  have fee:=(OriginalDisjointCyclePrice.thresholds mat size).2.mpr le_rfl
  refine ⟨4*X-1,by omega,fee,OriginalDisjointCyclePrice.first_horizon mat,?_⟩
  change T^[period*407+2] (4*X-1)=upper P
  rw [iterate_add_apply,show T^[2] (4*X-1)=upper X from OriginalRowZeroInheritedCallback.source_upper X]
  exact OriginalDisjointCycleTerminal.Run.upper front

/-- For a deep outer label in the fourth residual both historical lower
tests necessarily fail, despite the affordable lower trajectory contact. -/
theorem residual_lower {k H P Z : ℕ} (way : Run H k P Z) (deep : 407 ≤ k) (res : Residual4 P) :
    ResistantTwoBlockNative.forwardCheck P P=false ∧
    TriplingShortAncestorResidual.search P (P.log2+1) P=false := by
  obtain ⟨y,yp,fee,clock,hit⟩:=upper_witness way deep
  have ruled:=pass way.first.profile ⟨y,yp,fee,118032,clock,hit⟩
  constructor <;> rw [Bool.eq_false_iff] <;> intro yes
  · exact ruled (.inl yes) res
  · exact ruled (.inr yes) res

#print axioms balance
#print axioms single
#print axioms original_step
#print axioms upper_witness
#print axioms residual_lower
end CollatzConjecture.OriginalDisjointCycleInduction
