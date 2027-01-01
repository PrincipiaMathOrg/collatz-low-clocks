import Collatz.Community.Ledger.TriplingThirtyFiveAffineShift

namespace CollatzConjecture.TriplingThirtyFiveMixedFourReducer
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingThirtyFiveAffineShift (marks)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

private theorem return_checked :
    follow (pay marks 1769519 18874368) (9566189,102036672)
      (digits "OHHOHDIDDIIDDIDIIIIDIIDDIRHOOOHHHHOHHHOHOHHHOHO") =
      some (5537,59049) := by
  decide +kernel

private def mixedFork : TriplingLowClockTree.NCover :=
  .fork [] [] (digits "ODGOHHOHDIDDIIDDIDIIIIDIIDDIRHOOOHHHHOHHHOHOHHHOHO")

private theorem fork_checked :
    gSafe marks 38 76 mixedFork 177151 1889568 = true := by
  decide +kernel

/-- On `n=-1 mod 32`, `n=4 mod 59049`, the single helper
`c=(65536(n+1)-25874)/6561` transfers `54n+35` to `(n+33)/32`.
Only the helper's intrinsic price is required, under the SAME original Below. -/
theorem return_at_helper_price {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 1769518+18874368*j < V B) :
    P (54*(177151+1889568*j)+35) ↔ P (5537+59049*j) := by
  have room : 1769519+18874368*j ≤ V B := by omega
  have ret := g_label hp prices room below (k:=j) return_checked
  change P (9566189+102036672*j) ↔ P (5537+59049*j) at ret
  rw [show 54*(177151+1889568*j)+35 = 9566189+102036672*j by omega]
  exact ret

/-- Both arms of the original tower fork descend below half of n.
The two comparisons use the literal thirty-five-mark prices and the SAME
original Below and 38n wallet; no global interval theorem is assumed. -/
theorem mixed_four_descent {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 38*(177151+1889568*j) ≤ V B) :
    ∃ y, 0<y ∧ 2*y < 177151+1889568*j ∧
      (P (177151+1889568*j) ↔ P y) := by
  obtain ⟨y, positive, small, same⟩ :=
    gSafe_sound hp prices below mixedFork 177151 1889568 j fork_checked budget
  exact ⟨y, positive, by omega, same⟩

#print axioms return_at_helper_price
#print axioms mixed_four_descent
end CollatzConjecture.TriplingThirtyFiveMixedFourReducer
