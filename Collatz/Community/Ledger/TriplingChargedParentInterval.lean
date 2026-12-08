import Collatz.Community.Ledger.TriplingInitialInterval38

/-!
# A charged parent closes by the initial interval alone

If the weight of an admitted base B is at least 342·B, both B and 9B − 1 lie in the
initial interval of B, so the comparison at B needs no row argument. In particular
every base in a class charged by `extendedTriplingWeight` closes this way, and so
does every base of dyadic depth at least 40.
-/
namespace CollatzConjecture.TriplingChargedParentInterval

/-- A base whose weight is at least 342 times itself has the comparison. -/
theorem agreement_of_heavy_parent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B : ℕ} (hB : 0<B)
    (heavy : 342*B ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  have small : 38*B<W B := by omega
  have upper : 38*(9*B-1)<W B := by omega
  have pos : 0<9*B-1 := by omega
  exact (TriplingInitialInterval38.initial_interval hp hw below hB small).trans
    (TriplingInitialInterval38.initial_interval hp hw below pos upper).symm

/-- Every base on which the extended weight is the full charge has the comparison. -/
theorem agreement_of_charged_parent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B : ℕ} (hB : 0<B)
    (charged : extendedTriplingWeight B=1048576*B)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  have rank := hw.1 B
  rw [charged] at rank
  exact agreement_of_heavy_parent hp hw hB (by omega) below

/-- Bases of dyadic depth at least 40: the comparison for every cofactor. -/
theorem agreement_of_dyadicDepthForty {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B : ℕ} (hB : 0<B)
    (deep : B%1099511627776=0)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  apply agreement_of_charged_parent hp hw hB _ below
  unfold extendedTriplingWeight
  split_ifs <;> omega

#print axioms agreement_of_heavy_parent
#print axioms agreement_of_dyadicDepthForty
end CollatzConjecture.TriplingChargedParentInterval
