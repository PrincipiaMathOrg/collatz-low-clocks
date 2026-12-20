import Collatz.Community.Ledger.TriplingRankedPivotCore
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! On an actual sparse family parent, earlier sparse comparisons already
supply the original wallet and every nonsparse original-rank hypothesis. -/
namespace CollatzConjecture.TriplingSparsePivotWallet
open TriplingRankedPivotCore TriplingMersenneSupport TriplingOneFamilySparseRequests

abbrev Cost := rank Nat.size paperRequests 196609
abbrev Raw := SourceRule paperRequests
abbrev Bounds := RayBounds paperRequests 196609

def Prior (P : ℕ→Prop) (k : ℕ) : Prop :=
  ∀ j<k, S (B j) → (P (B j) ↔ P (U j))

theorem family_index {c : ℕ} (mod : c%144=10) : c=B (c/144) := by
  unfold B
  omega

theorem sparse_index {c : ℕ} (h : S c) : c=B (c/144) := by
  obtain ⟨_,_,_,_,_,hm,_⟩ := sparse_iff.mp h
  exact family_index hm

/-- Only true requests strictly below the cut K*n enter the labels up
through n. This is the localized form of constant_of_sparse. -/
theorem local_labels (raw : Raw) (bounds : Bounds) {P : ℕ→Prop}
    (hp : ∀ a,P a↔P (shortcutStep a)) (n : ℕ)
    (gates : ∀ j, B j<196609*n → S (B j) → (P (B j)↔P (U j)))
    {x : ℕ} (xp : 0<x) (xn : x≤n) : P x↔P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=n) ?_ x xp xn
  intro v v2 vn
  cases test : drops v (Nat.size v) v with
  | true => exact drops_sound hp v _ _ test
  | false =>
    apply raw P hp v (by omega)
    intro r mem t src
    obtain ⟨stride,row⟩ := bounds r mem
    obtain ⟨_,hm,lt⟩ := row t
    have hit : S (parent r t) := sparse_of_request mem stride hm (by simpa only [src] using test)
    have eq := family_index hm
    have bound := lt.trans_le (Nat.mul_le_mul_left 196609 (src ▸ vn))
    change P (parent r t) ↔ P (9*(parent r t)-1)
    simpa only [←eq,U] using gates ((parent r t)/144) (eq ▸ bound) (eq ▸ hit)

theorem wallet (raw : Raw) (bounds : Bounds) {P : ℕ→Prop} {k x : ℕ}
    (hp : ∀ a,P a↔P (shortcutStep a)) (prior : Prior P k) (xp : 0<x)
    (cash : 196609*x≤B k) : P x↔P 1 := by
  refine local_labels raw bounds hp x (fun j lj => prior j ?_) xp le_rfl
  unfold B at lj cash
  omega

/-- Exact simplification at sparse B. Cheaper nonsparse helper addresses
are consequences of the original wallet funded by earlier sparse requests. -/
theorem below_iff_prior (raw : Raw) (bounds : Bounds) {P : ℕ→Prop} {k : ℕ}
    (hp : ∀ a,P a↔P (shortcutStep a)) (hit : S (B k)) :
    TriplingAgreementBelowWith Cost P (B k) ↔ Prior P k := by
  have current : Cost (B k)=B k := rank_at_sparse hit
  constructor
  · intro prior j jk sp
    have prev : Cost (B j)=B j := rank_at_sparse sp
    exact prior (B j) (by unfold B;omega) (by unfold B;omega)
      (by rw [prev,current];unfold B;omega)
  · intro prior c pos _ smaller
    rw [current] at smaller
    cases flag : sparse Nat.size paperRequests c with
    | true =>
      have sp : S c := flag
      have cost : Cost c=c := rank_at_sparse flag
      rw [cost] at smaller
      have eq := sparse_index sp
      have jk : c/144<k := by rw [eq] at smaller; unfold B at smaller; omega
      simpa only [U,←eq] using prior (c/144) jk (eq ▸ sp)
    | false =>
      have cost : Cost c=9*196609*c := by simp [Cost,rank,flag]
      rw [cost] at smaller
      have lo := wallet raw bounds hp prior pos (by omega)
      have hi := wallet raw bounds hp prior (by omega : 0<9*c-1)
        (by omega : 196609*(9*c-1)≤B k)
      exact lo.trans hi.symm

#print axioms local_labels
#print axioms wallet
#print axioms below_iff_prior
end CollatzConjecture.TriplingSparsePivotWallet
