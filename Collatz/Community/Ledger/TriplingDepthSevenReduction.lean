import Collatz.Community.Ledger.TriplingClockNineSevenReduction
import Collatz.Community.Ledger.TriplingDepthSevenEight
import Collatz.Community.Ledger.TriplingDepthSevenFourthProfile
import Collatz.Community.Ledger.TriplingDepthSevenAgreement
import Collatz.Community.Ledger.TriplingOddZeroFold

/-! A common-rank reduction after the complete depth-two fourth-phase
profile of clock seven and every positive 128-multiple. Other low-clock
comparisons at depths at most six remain hypotheses. -/
namespace CollatzConjecture.TriplingDepthSevenReduction
open TriplingDepthSevenPriceBank (rank)
open private reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

/-- The third-phase profiles of clock seven merge without any induction
or price assumption. This is the zero-parameter odd-clock merger. -/
theorem third_phase {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {d u v : ℕ} (odd : Odd v) (ph : 3=d+2 ∨ 3=d+3)
    (shape : 27*u=1+128*v) : P (2^d*u)↔P (9*(2^d*u)-1) := by
  have pos : 0<u := by omega
  have folded := (labels hp (TriplingOddZeroFold.odd_merger 0 odd
    (by simpa using shape))).trans (hp _).symm
  have lower : P u↔P v := by simpa using folded
  have upper := triplingUpperHalving_upperLabel hp (h:=d) (d:=3) pos
    (by decide : 2≤7) ph (by simpa using shape)
  exact (labels hp (shortcutFork_halvings d u)).trans (lower.trans upper.symm)

/-- All clocks at least eight remain covered at the same rank used by the
new clock-seven profile. -/
theorem collatz_of_clocks_to_seven {base : ℕ→ℕ}
    (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤7 →
      (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (rank base) ReachesOne b → (ReachesOne u↔ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingClockNineSevenRetained.collatz_of_clocks_to_eight hb _ n pos
  intro b d u g v pb adm off narrow hd pr cap seven below
  by_cases eight : g=8
  · subst g
    have solved := TriplingDepthSevenEight.agreement reachesStep hb pr.odd_v
      (pr.base ▸ adm) (phase d u) pr.upper (pr.base ▸ below)
    exact (triplingFiniteUpper_comparison reachesStep pr).mp
      (by simpa only [pr.base] using solved)
  exact low b d u g v pb adm off narrow hd pr (by omega) seven below

/-- The complete (g,d,D)=(7,2,4) profile and the ordinary third-phase
mergers, and every depth at least seven, are absent from the remaining
original-parent callback. -/
theorem collatz_of_remaining_low_profiles {base : ℕ→ℕ}
    (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤6 →
      TriplingFiniteUpperParameters b d u g v → g≤7 →
      ¬ (g=7 ∧ (triplingFiniteUpperPhase d u=3 ∨
        (d=2 ∧ triplingFiniteUpperPhase d u=4))) →
      TriplingAgreementBelowWith (rank base) ReachesOne b → (ReachesOne u↔ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply collatz_of_clocks_to_seven hb _ n pos
  intro b d u g v pb adm off narrow hd pr cap seven below
  by_cases deep : d=7
  · subst d
    have div : 128∣b := by
      rw [pr.base]
      exact ⟨u,by norm_num⟩
    have solved := TriplingDepthSevenAgreement.agreement reachesStep hb pb div below
    exact (triplingFiniteUpper_comparison reachesStep pr).mp solved
  by_cases target : g=7 ∧ (triplingFiniteUpperPhase d u=3 ∨
      (d=2 ∧ triplingFiniteUpperPhase d u=4))
  · rcases target with ⟨rfl,ph|⟨rfl,ph⟩⟩
    · have solved := third_phase reachesStep pr.odd_v
        (by simpa only [ph] using phase d u)
        (by simpa only [ph,show (3:ℕ)^3=27 by decide,
          show (2:ℕ)^7=128 by decide] using pr.upper)
      exact (triplingFiniteUpper_comparison reachesStep pr).mp
        (by simpa only [pr.base] using solved)
    · have shape : 81*u=1+128*v := by
        simpa only [ph,show (3:ℕ)^4=81 by decide,
          show (2:ℕ)^7=128 by decide] using pr.upper
      have solved := TriplingDepthSevenFourthProfile.agreement reachesStep hb pr.odd_v
        (by simpa using pr.base ▸ adm) shape (by simpa using pr.base ▸ below)
      exact (triplingFiniteUpper_comparison reachesStep pr).mp
        (by simpa [pr.base] using solved)
  exact low b d u g v pb adm off narrow (by omega) pr cap target below

#print axioms collatz_of_clocks_to_seven
#print axioms collatz_of_remaining_low_profiles
#print axioms third_phase
end CollatzConjecture.TriplingDepthSevenReduction
