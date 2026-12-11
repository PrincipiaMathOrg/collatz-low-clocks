import Collatz.Community.Ledger.TriplingThirtyFiveAffineShift

namespace CollatzConjecture.TriplingThirtyFiveFortyNineReducer
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingThirtyFiveAffineShift (marks)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

private theorem return_checked :
    follow (pay marks 47027 73728) (133901,209952)
      (digits "OHHIDIIDIDIDROOHOHOODDDDIDIDIRHOHOOHHHHHHHH") =
      some (155,243) := by
  decide +kernel

private def mixedFork : TriplingLowClockTree.NCover :=
  .fork [] [] (digits "ODGOHHIDIIDIDIDROOHOHOODDDDIDIDIRHOHOOHHHHHHHH")

private theorem fork_checked :
    gSafe marks 38 76 mixedFork 2479 3888 = true := by
  decide +kernel

/-- On `n=-1 mod 16`, `n=49 mod 243`, the maximal helper
`c=(512n+454)/27` transfers `54n+35` to `(n+1)/16`.
Both reverse comparisons fit that price under the SAME original Below.
The zero is only the binary centre; the physical endpoint is positive. -/
theorem return_at_helper_price {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 47026+73728*j < V B) :
    P (54*(2479+3888*j)+35) ↔ P (155+243*j) := by
  have room : 47027+73728*j ≤ V B := by omega
  have ret := g_label hp prices room below (k:=j) return_checked
  change P (133901+209952*j) ↔ P (155+243*j) at ret
  rw [show 54*(2479+3888*j)+35 = 133901+209952*j by omega]
  exact ret

/-- Both arms of the original tower fork descend below half of n.
The three comparisons use the literal thirty-five-mark prices and the SAME
original Below and 38n wallet; no global interval theorem is assumed. -/
theorem mixed_forty_nine_descent {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 38*(2479+3888*j) ≤ V B) :
    ∃ y, 0<y ∧ 2*y < 2479+3888*j ∧
      (P (2479+3888*j) ↔ P y) := by
  obtain ⟨y, positive, small, same⟩ :=
    gSafe_sound hp prices below mixedFork 2479 3888 j fork_checked budget
  exact ⟨y, positive, by omega, same⟩

#print axioms return_at_helper_price
#print axioms mixed_forty_nine_descent
end CollatzConjecture.TriplingThirtyFiveFortyNineReducer
