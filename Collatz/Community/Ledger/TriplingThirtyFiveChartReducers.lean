import Collatz.Community.Ledger.TriplingThirtyFiveAffineShift

namespace CollatzConjecture.TriplingThirtyFiveChartReducers
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingThirtyFiveAffineShift (marks)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

private theorem eleven_checked :
    follow (pay marks 425 576) (11,16) (digits "OOHODDIDDDGII") = some (1695,2304) := by
  decide +kernel

/-- Every input eleven modulo sixteen has an ordinary merger to the free,
admitted helper `36n+28`. One comparison then gives the same affine target.
Only that helper's strict original-parent price is required. -/
theorem eleven_bridge {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 36*(11+16*j)+28 < V B) :
    P (11+16*j) ↔ P (144*(11+16*j)+111) := by
  have room : 425+576*j ≤ V B := by omega
  have h := g_label hp prices room below (k:=j) eleven_checked
  change P (11+16*j) ↔ P (1695+2304*j) at h
  rw [show 144*(11+16*j)+111 = 1695+2304*j by omega]
  exact h

private theorem tail_checked :
    follow (pay marks (38*134217723) (38*134217728)) (134217723,134217728)
      (digits "OOHODDIDDDGIIOOOOOHOOHOOHOOOHHHHHHHOOHHOHHHH") =
      some (129140159,129140163) := by
  decide +kernel

/-- Every positive input `-5 mod 2^27` descends, using one comparison at
`36n+28` and the original `38n` wallet. The endpoint is `3^17*(j+1)-4`.
No global interval theorem is assumed. -/
theorem minus_five_tail {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 38*(134217723+134217728*j) ≤ V B) :
    0 < 129140159+129140163*j ∧
    129140159+129140163*j < 134217723+134217728*j ∧
    (P (134217723+134217728*j) ↔ P (129140159+129140163*j)) := by
  have room : 38*134217723+(38*134217728)*j ≤ V B := by omega
  have h := g_label hp prices room below (k:=j) tail_checked
  exact ⟨by omega, by omega, h⟩

private def minusOneFork : TriplingLowClockTree.NCover :=
  .fork [] [] (digits
    "ODGOHHIDIIGHOHDIDIDDIDIIIIIIIIIDGOHHOHOOHOOOOOOOOHOOHHOOHHOHHOHHHHHHIIIIIIIIIIII")

private theorem fork_checked :
    gSafe marks 38 76 minusOneFork 9794748415 15479341056 = true := by
  decide +kernel

/-- On `n=-1 mod 2^18`, `n=54589 mod 3^10`, both arms of one tower fork
land below half the original input. The three paid helpers are all below
`38n`. The upper arm lands at `(n+1)/64-1`; the lower arm at `(n-1)/2`. -/
theorem minus_one_fork {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 38*(9794748415+15479341056*j) ≤ V B) :
    ∃ y, 0<y ∧ 2*y < 9794748415+15479341056*j ∧
      (P (9794748415+15479341056*j) ↔ P y) := by
  obtain ⟨y, positive, small, same⟩ :=
    gSafe_sound hp prices below minusOneFork 9794748415 15479341056 j fork_checked budget
  exact ⟨y, positive, by omega, same⟩

#print axioms eleven_bridge
#print axioms minus_five_tail
#print axioms minus_one_fork
end CollatzConjecture.TriplingThirtyFiveChartReducers
