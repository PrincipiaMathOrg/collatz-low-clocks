import Collatz.Community.Ledger.OneFamilySparse13518Price
import Collatz.Community.Ledger.OneFamilySparse13518Phase
namespace CollatzConjecture.OneFamilySparse13518Trit
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparse13518Owner OneFamilySparse13518Rails
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem donor_pos (t : ℕ) : 0 < donor t := by dsimp [donor]; omega

private theorem donor_mod (t : ℕ) : donor t % 9 = 1 := by dsimp [donor]; omega

private theorem buyer_pos (t : ℕ) : 0 < buyer t := by dsimp [buyer]; omega

theorem original_bought {P : ℕ → Prop} (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer t)) : Q P (donor t) :=
  below (donor t) (donor_pos t) (donor_mod t) (strict_price t)

theorem reduced {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (u : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (asked u))) :
    Q P (buyer (asked u)) ↔ (P (low u) ↔ P (high u)) :=
  original_reduction inv u (original_bought _ below)

private theorem original_outside {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (pB : 0<B) (off : sparse fuel rays B=false)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B) : Q P B := by
  have rB : rank fuel rays K B=9*K*B := by simp [rank,off]
  have lo := interval raw bounds hp below pB (by rw [rB]; nlinarith)
  have hi := interval raw bounds hp below (show 0<9*B-1 by omega)
    (by
      rw [rB]
      calc K*(9*B-1) ≤ K*(9*B) := Nat.mul_le_mul_left K (Nat.sub_le _ _)
           _ = 9*K*B := by ring)
  exact lo.trans hi.symm

theorem off_paid {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (t : ℕ)
    (no : ¬ S (buyer t)) (below : TriplingAgreementBelowWith V P (buyer t)) : Q P (buyer t) := by
  change ¬ sparse Nat.size paperRequests (buyer t) = true at no
  exact original_outside (fuel := Nat.size) (rays := paperRequests) (K := 196609)
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv (buyer_pos t) (Bool.eq_false_iff.mpr no) below

#print axioms reduced
#print axioms off_paid
end CollatzConjecture.OneFamilySparse13518Trit
