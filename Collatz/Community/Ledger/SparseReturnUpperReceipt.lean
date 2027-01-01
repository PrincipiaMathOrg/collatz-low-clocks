import Collatz.Community.Ledger.SparseReturnUpperEndpoint
import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.TriplingOriginalSymmetricResidual

/-! # Original sparse rank and historical search at the bought upper arm

The admitted donor on the 62-step path is off the sparse set. Its exact
penalized rank is still below the real parent. The original Below therefore
pays its comparison and supplies its entire earlier induction hypothesis.
The historical bounded predecessor search also accepts the initial upper arm.
-/

namespace CollatzConjecture.SparseReturnUpperReceipt

open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)
open OriginalReturnClockBarrier (Barrier)

/-- The original-rank and bounded-search consequences of the donor. -/
structure Receipt (B C : ℕ) : Prop where
  off : ¬S C
  price : V C=9*196609*C
  earlier : V C<V B
  historical : TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1)=true
  inherited : ∀ P : ℕ→Prop, TriplingAgreementBelowWith V P B →
    Q P C ∧ TriplingAgreementBelowWith V P C
  upper : ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith V P B → (P (9*B-1) ↔ P (9*C-1))

theorem of_path {B C : ℕ} (hit : S B) (cp : 0<C) (phase : C%144=127)
    (fee : 9*196609*C<B) (clock : 62 ≤ B.log2+1) (path : shortcutStep^[62] C=9*B-1) :
    Receipt B C := by
  have off : ¬S C := fun live => by
    have := TriplingOneFamilySparseRequests.sparse_profile live
    omega
  have cost : V C=9*196609*C := by
    unfold V TriplingOneFamilySparseRequests.rank
    exact ite_eq_right off
  have earlier : V C<V B := by
    rw [cost,show V B=B from TriplingOneFamilySparseRequests.rank_at_sparse hit]
    exact fee
  have prior (P : ℕ→Prop) (below : TriplingAgreementBelowWith V P B) :
      Q P C ∧ TriplingAgreementBelowWith V P C :=
    ⟨below C cp (by omega) earlier,fun c p mod fee => below c p mod (fee.trans earlier)⟩
  refine ⟨off,cost,earlier,(TriplingShortAncestorResidual.search_iff ..).mpr
    ⟨C,62,cp,by omega,clock,path⟩,prior,?_⟩
  intro P inv below
  have link := OneFamilyChainEndToEnd.label_iterate inv 62 C
  rw [path] at link
  exact link.symm.trans (prior P below).1

/-- The original rank, ordinary path, and forward endpoint obstruction refer
to the same pair of physical parents B and C. -/
theorem cofinal (N : ℕ) :
    ∃ B C, N<B ∧ 0<C ∧ S B ∧ C%9=1 ∧ 9*196609*C<B ∧
      Barrier B (B.log2+1) ∧ shortcutStep^[62] C=9*B-1 ∧ Receipt B C ∧
      ∀ c, 0<c → c<B → c%9=1 → ∀ j ≤ B.log2+1,
        shortcutStep^[j] (9*B-1)≠c ∧ shortcutStep^[j] (9*B-1)≠9*c-1 := by
  obtain ⟨B,C,large,cp,admit,fee,hit,bar,path,phase,clock,obstruction⟩ :=
    SparseReturnUpperEndpoint.backward_purchase N
  exact ⟨B,C,large,cp,hit,admit,fee,bar,path,of_path hit cp phase fee clock path,obstruction⟩

end CollatzConjecture.SparseReturnUpperReceipt
