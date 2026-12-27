import Collatz.Community.Ledger.TriplingThirtyFiveAffineShift

namespace CollatzConjecture.TriplingUniformHeightReturn
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private def receiverPermit (x : Form) : Bool := decide (x=(5176,5184))

private theorem return_checked :
    follow receiverPermit (13801,13824)
      (digits "OHOOOOHODDIIIRHHHIIII") = some (127,128) := by
  decide +kernel

/-- A uniform single-comparison return, valid at any rank that funds its actual
helper. The induction hypothesis remains at the original parent B. -/
theorem return_at_rank_price {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : V (5176+5184*j) < V B) :
    P (54*(255+256*j)+31) ↔ P (127+128*j) := by
  have ret := walk_label hp (afford:=receiverPermit) (k:=j) ?_
    (digits "OHOOOOHODDIIIRHHHIIII") (13801,13824) (127,128) return_checked
  · change P (13801+13824*j) ↔ P (127+128*j) at ret
    rw [show 54*(255+256*j)+31 = 13801+13824*j by omega]
    exact ret
  · intro c positive admitted allowed
    have eq : c=(5176,5184) := by
      simpa only [receiverPermit, decide_eq_true_eq] using allowed
    subst c
    exact below (5176+5184*j) (by omega) (by omega) budget

/-- For every binary height at least eight and every ternary cofactor, the
comparison at c=(81r+49)/4 returns54r+31 to(r-1)/2. This uses the SAME original
Below and actual helper price; no interval or compatible rank is assumed. -/
theorem return_of_height {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B r : ℕ} (below : TriplingAgreementBelowWith V P B)
    (height : 256 ∣ r+1) (budget : V ((81*r+49)/4) < V B) :
    P (54*r+31) ↔ P ((r-1)/2) := by
  obtain ⟨j, rfl⟩ : ∃ j, r=255+256*j := by
    obtain ⟨k, hk⟩ := height
    have kp : 0<k := by omega
    refine ⟨k-1, ?_⟩
    omega
  have fee : V (5176+5184*j) < V B := by
    simpa only [show (81*(255+256*j)+49)/4=5176+5184*j by omega] using budget
  have result := return_at_rank_price hp below j fee
  simpa only [show (255+256*j-1)/2=127+128*j by omega] using result

#print axioms return_at_rank_price
#print axioms return_of_height
end CollatzConjecture.TriplingUniformHeightReturn
