import Collatz.Community.Ledger.TriplingResidualFirstPassage
import Collatz.Community.Ledger.TriplingMersenneSupport

namespace CollatzConjecture.TriplingRequestSourceRank
open Function TriplingAffineRoute TriplingOneFamilySparseRequests

theorem interval_of_source_budget {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {V : ℕ → ℕ} {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B N n : ℕ}
    (paid : ∀ r ∈ rays, ∀ t, source r t ≤ N →
      drops (source r t) (fuel (source r t)) (source r t) = false →
      V (parent r t) < V B)
    (below : TriplingAgreementBelowWith V P B)
    (hn : 0 < n) (le : n ≤ N) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N := N) ?_ n hn le
  intro x hx hN
  cases test : drops x (fuel x) x with
  | true => exact drops_sound hp x _ _ test
  | false =>
    apply raw P hp x (by omega)
    intro r mem t src
    have ⟨parentPos, profile, _⟩ := (bounds r mem).2 t
    apply below _ parentPos (by omega)
    exact paid r mem t (by omega) (by simpa only [src] using test)

theorem step_of_source_budget_meeting {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {V : ℕ → ℕ} {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B N y i j : ℕ} (hB : 0 < B) (hBN : B ≤ N) (hy : 0 < y) (hyN : y ≤ N)
    (paid : ∀ r ∈ rays, ∀ t, source r t ≤ N →
      drops (source r t) (fuel (source r t)) (source r t) = false →
      V (parent r t) < V B)
    (below : TriplingAgreementBelowWith V P B)
    (meet : shortcutStep^[i] (9*B-1) = shortcutStep^[j] y) : Q P B := by
  have lo := interval_of_source_budget raw bounds hp paid below hB hBN
  have small := interval_of_source_budget raw bounds hp paid below hy hyN
  have hi := TriplingResidualFirstPassage.label hp i (9*B-1)
  rw [meet] at hi
  exact lo.trans ((hi.trans ((TriplingResidualFirstPassage.label hp j y).symm.trans small)).symm)

/-- At the original sparse rank, all requests through N must be strictly cheaper,
    but a source eliminated by the ordinary descent test makes no requests. -/
theorem step_of_original_budget_meeting {fuel : ℕ → ℕ}
    {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B N y i j : ℕ} (hB : 0 < B) (hBN : B ≤ N) (hy : 0 < y) (hyN : y ≤ N)
    (hit : sparse fuel rays B = true)
    (paid : ∀ r ∈ rays, ∀ t, source r t ≤ N →
      drops (source r t) (fuel (source r t)) (source r t) = false →
      parent r t < B)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B)
    (meet : shortcutStep^[i] (9*B-1) = shortcutStep^[j] y) : Q P B := by
  refine step_of_source_budget_meeting (fuel := fuel) raw bounds hp hB hBN hy hyN ?_ below meet
  intro r mem t hN live
  obtain ⟨stride, ray⟩ := bounds r mem
  rw [rank_at_sparse hit, rank_at_sparse (sparse_of_request mem stride (ray t).2.1 live)]
  exact paid r mem t hN live

/-- No rank can buy a live request for B itself below B. The canonical
    Mersenne source requests B at a physical source strictly below B. -/
theorem mersenne_source_budget_obstruction (j : ℕ) (V : ℕ → ℕ) {N : ℕ}
    (hN : 10 + 144 * TriplingMersenneArithmetic.parentIndex j ≤ N) :
    ¬ (∀ r ∈ TriplingMersenneSupport.paperRequests, ∀ t, source r t ≤ N →
      drops (source r t) (Nat.size (source r t)) (source r t) = false →
      V (parent r t) < V (10 + 144 * TriplingMersenneArithmetic.parentIndex j)) := by
  intro paid
  obtain ⟨t, hk, hn⟩ := TriplingMersenneArithmetic.request_coordinates j
  have src : source TriplingMersenneSupport.mersenneRay t =
      2 ^ TriplingMersenneArithmetic.exponent j - 1 := by
    change 12799 + 6912*t = _
    exact hn.symm
  have pr : parent TriplingMersenneSupport.mersenneRay t =
      10 + 144 * TriplingMersenneArithmetic.parentIndex j := by
    change 136522 + 73728*t = _
    omega
  have le : source TriplingMersenneSupport.mersenneRay t ≤ N := by
    have hl : source TriplingMersenneSupport.mersenneRay t <
        parent TriplingMersenneSupport.mersenneRay t := by
      change 12799 + 6912*t < 136522 + 73728*t
      omega
    omega
  have live : drops (source TriplingMersenneSupport.mersenneRay t)
      (Nat.size (source TriplingMersenneSupport.mersenneRay t))
      (source TriplingMersenneSupport.mersenneRay t) = false := by
    rw [src]
    exact TriplingMersenneSurvival.survives _
  have bad := paid _ (List.mem_of_getElem? TriplingMersenneSupport.request_at_one) t le live
  rw [pr] at bad
  exact (lt_irrefl _) bad

#print axioms mersenne_source_budget_obstruction
#print axioms step_of_original_budget_meeting
#print axioms interval_of_source_budget
#print axioms step_of_source_budget_meeting
end CollatzConjecture.TriplingRequestSourceRank
