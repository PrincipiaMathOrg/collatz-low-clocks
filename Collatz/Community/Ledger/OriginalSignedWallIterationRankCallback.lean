import Collatz.Community.Ledger.OriginalSignedWallIterationTariff
import Collatz.Community.Ledger.OriginalSignedWallIterationRealization

/-! # Full original rank at the terminal repeated comparison

The genuine sparse inputs realize every length on every sufficiently deep
binary grade. The two numerical thresholds count the same physical chain
from its first source and from its first stationary source.
-/
namespace CollatzConjecture.OriginalSignedWallIterationTariff

open OriginalSignedWallIteration (ExactChain)
open OriginalSinglePairReduction (Coupled Invariant upper)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)

/-- A directly checkable ternary grade on a binary-admissible source
produces one admitted terminal payment and the ordinary callback. -/
theorem grade_callback {x : ℕ} (binary : 2^8∣x+6) (credit : 12746≤OriginalSignedWallIteration.grade x)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P x) :
    P x ↔ P (upper x) := by
  obtain ⟨y,run,phase⟩:=OriginalSignedWallIteration.admitted_time.mpr
    (show 24*531+2≤OriginalSignedWallIteration.grade x from credit)
  exact callback run le_rfl phase (run.coupled binary) inv below

/-- Sharp full-tariff comparisons on the actual original chain, including
the crossed paths from both starting parents. -/
theorem exact_chain {d k w b c z : ℕ} (p : ExactChain d k w b c z) :
    (tariff*z<c ↔ 531≤k) ∧ (tariff*z<b ↔ 530≤k) ∧ Coupled b z ∧ Coupled c z := by
  have rest:=p.run.coupled p.dyadic
  exact ⟨threshold p.run p.first.same_pair.positive,
    (first_threshold p.first.same_pair.equation p.run p.first.same_pair.positive).trans (by omega),
    p.first.same_pair.coupled.trans rest,rest⟩

/-- Below 530 repetitions, the actual terminal ranking improves the first
source's rank exactly when the terminal parent earns its own sparse tariff. -/
theorem original_rank_iff {d k w b c z : ℕ} (p : ExactChain d k w b c z) :
    V z<V b ↔ S z ∨ 530≤k := by
  have start : V b=b := TriplingOneFamilySparseRequests.rank_at_sparse p.first.parent_sparse
  by_cases terminal : S z
  · have last : V z=z := TriplingOneFamilySparseRequests.rank_at_sparse terminal
    have smaller:=p.run.le.trans_lt p.first.same_pair.smaller
    simp [start,last,terminal,smaller]
  · have last : V z=tariff*z := by
      unfold V TriplingOneFamilySparseRequests.rank
      exact ite_eq_right terminal
    simpa only [start,last,terminal,false_or] using (exact_chain p).2.1

/-- A single terminal admissible pair supplies the original callback from
the first source, for every run with at least 530 stationary repetitions. -/
theorem original_callback {d k w b c z : ℕ} (p : ExactChain d k w b c z) (long : 530≤k)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P b) :
    P b ↔ P (upper b) :=
  first_callback p.first.same_pair.equation p.first.same_pair.positive p.run long p.admitted
    p.first.same_pair.coupled (p.run.coupled p.dyadic) inv below

/-- The corresponding callback from the first stationary source requires
531 stationary repetitions for its unconditional full-tariff guarantee. -/
theorem original_child_callback {d k w b c z : ℕ} (p : ExactChain d k w b c z) (long : 531≤k)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P c) :
    P c ↔ P (upper c) :=
  callback p.run long p.admitted (p.run.coupled p.dyadic) inv below

/-- Every length has cofinal witnesses for the two exact full-tariff
thresholds on genuine sparse initial pairs. -/
theorem cofinal_thresholds (d k N : ℕ) (deep : 244≤d) :
    ∃ w>N, Odd w ∧ ∃ b c z, ExactChain d k w b c z ∧
      (tariff*z<c ↔ 531≤k) ∧ (tariff*z<b ↔ 530≤k) ∧ Coupled b z ∧ Coupled c z := by
  obtain ⟨w,large,odd,b,c,z,path⟩:=OriginalSignedWallIteration.cofinal_exact d k N deep
  exact ⟨w,large,odd,b,c,z,path,exact_chain path⟩

#print axioms cofinal_thresholds
#print axioms grade_callback
#print axioms original_rank_iff
#print axioms original_callback
#print axioms original_child_callback
end CollatzConjecture.OriginalSignedWallIterationTariff
