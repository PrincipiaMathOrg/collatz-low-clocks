import Collatz.Community.Ledger.TriplingClockThreeDepthSixTree

/-! # The u side of the clock-two profile (2;5,7) is in the 38-interval at the 29-class rank

Profile (2;5,7): parent `B = 32 u` with `u ≡ 7 mod 8` and `32 u ≡ 1 mod 9`, i.e. `u = 47 + 72 k`.
The one-letter inverse word `I` gives `y = (2u-1)/3 = 31 + 48 k`, odd, with `shortcutStep y = u`,
and `38 y = 1178 + 1824 k < 1504 + 2304 k = 32 u`. So the landed 38-interval
`TriplingClockThreeDepthSixTree.interval` (29 classes) pays `P u ↔ P 1` under the induction
hypothesis below the parent's own rank, for every cofactor `k`, with no gate.
No `Free` hypothesis on the parent is needed: only `32 u ≤ V (32 u)`.
(Claim of n-2ce71adc3a, @desenyon.) -/

namespace CollatzConjecture.TriplingClockTwoFiveSevenUSide

/-- (2;5,7) u side, for every parent, at any rank with the 29-class free prices. -/
theorem uside_257 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {V : ℕ → ℕ}
    (price : TriplingChargedClassRank.Prices TriplingClockThreeDepthSixTree.banned V)
    {u : ℕ} (hu8 : u % 8 = 7) (hu9 : (32 * u) % 9 = 1) (budget : 32 * u ≤ V (32 * u))
    (below : TriplingAgreementBelowWith V P (32 * u)) : P u ↔ P 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 47 + 72 * k := ⟨u / 72, by omega⟩
  have odd : ¬ Even (31 + 48 * k) := by
    rw [Nat.not_even_iff_odd]; exact ⟨15 + 24 * k, by omega⟩
  have step : shortcutStep (31 + 48 * k) = 47 + 72 * k := by
    simp only [shortcutStep, odd, if_false]; omega
  have h1 : P (31 + 48 * k) ↔ P (47 + 72 * k) := by
    rw [← step]; exact hp _
  have fee : 38 * (31 + 48 * k) < V (32 * (47 + 72 * k)) := by omega
  have h2 : P (31 + 48 * k) ↔ P 1 :=
    TriplingClockThreeDepthSixTree.interval hp price below (by omega) fee
  exact h1.symm.trans h2

/-- The same at the 29-class rank itself (`rank` with free prices). -/
theorem uside_257_rank {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (hu8 : u % 8 = 7) (hu9 : (32 * u) % 9 = 1)
    (below : TriplingAgreementBelowWith TriplingClockThreeDepthSixTree.rank P (32 * u)) :
    P u ↔ P 1 := by
  refine uside_257 hp (TriplingChargedClassRank.prices _) hu8 hu9 ?_ below
  simp only [TriplingChargedClassRank.rank]
  split <;> omega

/-- The cover-test form of the same leaf: the word `I` (digit 3) at budget `32 u`, fee 38. -/
theorem uside_257_gSafe :
    TriplingChargedClassRank.gSafe TriplingClockThreeDepthSixTree.banned 32 38
      (.word [3]) 47 72 = true := by decide +kernel

#print axioms uside_257
#print axioms uside_257_rank
#print axioms uside_257_gSafe
end CollatzConjecture.TriplingClockTwoFiveSevenUSide
