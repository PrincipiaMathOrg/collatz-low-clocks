import Collatz.Community.Ledger.OneFamilySparseForwardWindow

/-! Two original wallet purchases on one pure ternary progression of request q2. -/

namespace CollatzConjecture.OneFamilySparseQ2TwoEnded

open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests (Q)

def buyer (j : ℕ) : ℕ := 13345950615331211748298 + 22132354542354302386176*j
def lowerDonor (j : ℕ) : ℕ := 5431398462652415 + 9007199254740992*j
def upperDonor (j : ℕ) : ℕ := 48882586163871743 + 81064793292668928*j

private theorem parallel_clocks (h k a b p q j : ℕ)
    (initial : shortcutStep^[h] a = shortcutStep^[k] b)
    (coeff : shortcutSlope h a*p = shortcutSlope k b*q) :
    shortcutStep^[h] (a+2^h*(p*j)) = shortcutStep^[k] (b+2^k*(q*j)) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, initial, ← Nat.mul_assoc,
    coeff, Nat.mul_assoc]

set_option maxRecDepth 8192 in
theorem lower_contact (j : ℕ) :
    shortcutStep^[53] (lowerDonor j) = shortcutStep^[14] (buyer j) := by
  have left : lowerDonor j = 5431398462652415 + 2^53*(1*j) := by
    unfold lowerDonor
    omega
  have right : buyer j = 13345950615331211748298 + 2^14*(1350851717672992089*j) := by
    unfold buyer
    omega
  rw [left,right]
  apply parallel_clocks <;> decide +kernel

set_option maxRecDepth 8192 in
theorem upper_contact (j : ℕ) :
    shortcutStep^[53] (upperDonor j) = shortcutStep^[14] (9*buyer j-1) := by
  have right : 9*buyer j-1 = 120113555537980905734681+2^14*(12157665459056928801*j) := by
    unfold buyer
    omega
  have left : upperDonor j = 48882586163871743+2^53*(9*j) := by
    unfold upperDonor
    omega
  rw [right,left]
  apply parallel_clocks <;> decide +kernel

theorem strict_wallet (j : ℕ) :
    0 < lowerDonor j ∧ 196609*lowerDonor j < buyer j ∧
    0 < upperDonor j ∧ 196609*upperDonor j < buyer j := by
  unfold lowerDonor upperDonor buyer
  omega

theorem original_labels (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer j)) :
    (P (buyer j) ↔ P 1) ∧ (P (9*buyer j-1) ↔ P 1) := by
  have floorPrice : buyer j ≤ V (buyer j) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have anchor (z : ℕ) (pos : 0 < z) (cost : 196609*z < buyer j) : P z ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval (fuel := Nat.size)
      OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
      inv below pos (cost.le.trans floorPrice)
  obtain ⟨lp,lc,up,uc⟩ := strict_wallet j
  constructor
  · calc P (buyer j) ↔ P (shortcutStep^[14] (buyer j)) := label_iterate inv ..
         _ ↔ P (shortcutStep^[53] (lowerDonor j)) := by rw [lower_contact]
         _ ↔ P (lowerDonor j) := (label_iterate inv ..).symm
         _ ↔ P 1 := anchor _ lp lc
  · calc P (9*buyer j-1) ↔ P (shortcutStep^[14] (9*buyer j-1)) := label_iterate inv ..
         _ ↔ P (shortcutStep^[53] (upperDonor j)) := by rw [upper_contact]
         _ ↔ P (upperDonor j) := (label_iterate inv ..).symm
         _ ↔ P 1 := anchor _ up uc

theorem original_comparison (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  obtain ⟨lower,upper⟩ := original_labels j inv below
  exact lower.trans upper.symm

end CollatzConjecture.OneFamilySparseQ2TwoEnded
