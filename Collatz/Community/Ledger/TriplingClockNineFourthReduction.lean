import Collatz.Community.Ledger.TriplingClockSevenFourthTen
import Collatz.Community.Ledger.TriplingClockNineFourthRetained
namespace CollatzConjecture.TriplingClockNineFourthRetained
open TriplingClockSevenFourthPriceBank (rank)
open private reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction
/-- Every upper clock at least nine is covered. Only the displayed original
induction obligations at clocks at most eight remain in the sufficient callback. -/
theorem collatz_of_clocks_to_eight {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤8 →
      (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (rank base) ReachesOne b → (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingClockSevenFourthTen.collatz_of_clocks_to_nine hb _ n pos
  intro b d u g v pb adm off narrow hd pr cap seven below
  by_cases nine : g=9
  · subst g
    have solved := agreement reachesStep hb pr.odd_v (pr.base ▸ adm)
      (phase d u) pr.upper (pr.base ▸ below)
    exact (triplingFiniteUpper_comparison reachesStep pr).mp (by simpa only [pr.base] using solved)
  exact low b d u g v pb adm off narrow hd pr (by omega) seven below

#print axioms collatz_of_clocks_to_eight
end CollatzConjecture.TriplingClockNineFourthRetained
