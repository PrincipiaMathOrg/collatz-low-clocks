import Collatz.Community.Ledger.OriginalSparsePaidUpper

/-!
At the original sparse rank, the paid initial segment can use the actual live
incidences of the paper source rule. The first source with an unpriced live
request bounds that interval from above as a certificate construction.
-/

namespace CollatzConjecture.OriginalSparseSourceWallet

open Function TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open TriplingMersenneSupport (paperRequests)
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyResidual (StepOn)

/-- A live source incident to a physical parent at or above the current rank. -/
def UnpricedSource (B n : ℕ) : Prop :=
  ∃ r ∈ paperRequests, ∃ t, source r t = n ∧ B ≤ parent r t ∧
    drops n (Nat.size n) n = false

/-- The source rule at every positive start within this bound asks only for
paid live requests, or that start descends through the source's prefix test. -/
def SourceWallet (B x : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ x → ¬ UnpricedSource B n

theorem sourceWallet_of_fee {B x : ℕ} (fee : 196609*x ≤ B) : SourceWallet B x := by
  intro n _ nx unpriced
  obtain ⟨r, mem, t, sourceEq, price, _⟩ := unpriced
  have quote := ((OneFamilyPaperRequestBounds.paper_ray_bounds r mem).2 t).2.2
  rw [sourceEq] at quote
  exact (not_lt_of_ge (((Nat.mul_le_mul_left _ nx).trans fee).trans price)) quote

theorem label_of_sourceWallet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B x : ℕ} (sB : Sparse B) (below : TriplingAgreementBelowWith V P B)
    (px : 0 < x) (wallet : SourceWallet B x) : P x ↔ P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N := x) ?_ x px le_rfl
  intro n hn nx
  cases live : drops n (Nat.size n) n with
  | true => exact drops_sound hp n _ _ live
  | false =>
    apply OneFamilyPaperSourceRule.sourceRule_paperRequests P hp n hn
    intro r mem t sourceEq
    obtain ⟨stride, bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
    obtain ⟨parentPos, profile, _⟩ := bounds t
    have hit : Sparse (parent r t) :=
      sparse_of_request mem stride profile (by simpa only [sourceEq] using live)
    have cheap : parent r t < B := by
      by_contra tooHigh
      exact wallet n (by omega) nx ⟨r, mem, t, sourceEq, Nat.le_of_not_gt tooHigh, live⟩
    have rankB : V B = B := rank_at_sparse sB
    have rankC : V (parent r t) = parent r t := rank_at_sparse hit
    apply below (parent r t) parentPos (by omega)
    rw [rankC, rankB]
    exact cheap

theorem unpricedSource_of_different_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B x : ℕ} (sB : Sparse B)
    (below : TriplingAgreementBelowWith V P B) (px : 0 < x)
    (different : ¬ (P x ↔ P 1)) : ∃ n, 0 < n ∧ n ≤ x ∧ UnpricedSource B n := by
  classical
  by_contra none
  apply different
  apply label_of_sourceWallet hp sB below px
  exact fun n pn le h => none ⟨n, pn, le, h⟩

theorem stepOn_of_sourceWallet_visits {F : ℕ → Prop}
    (paths : ∀ B, 0 < B → Sparse B → F B →
      (∃ j, 0 < shortcutStep^[j] B ∧ SourceWallet B (shortcutStep^[j] B)) ∧
      (∃ k, 0 < shortcutStep^[k] (upper B) ∧ SourceWallet B (shortcutStep^[k] (upper B)))) :
    StepOn F := by
  intro P hp B pB sB mem below
  obtain ⟨⟨j, py, wy⟩, k, pz, wz⟩ := paths B pB sB mem
  have low := (TriplingR3NativeAdapter.labels hp j B).trans (label_of_sourceWallet hp sB below py wy)
  have high := (TriplingR3NativeAdapter.labels hp k (upper B)).trans (label_of_sourceWallet hp sB below pz wz)
  exact low.trans high.symm

#print axioms sourceWallet_of_fee
#print axioms label_of_sourceWallet
#print axioms unpricedSource_of_different_label
#print axioms stepOn_of_sourceWallet_visits

end CollatzConjecture.OriginalSparseSourceWallet
