import Collatz.Community.Ledger.TriplingAffineClockEleven
import Collatz.Community.Ledger.TriplingClockElevenPriceBank
import Collatz.Community.Ledger.TriplingClockThirteenGateBudget

namespace CollatzConjecture.TriplingAffineElevenReduction
open TriplingAffinePriceBank
open private reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction
open private dispatch large twelve_residue from Collatz.Community.Ledger.TriplingAffineTwelveReduction

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem transport : TriplingAffineClockTransport.Certified TriplingClockElevenPriceBank.rule := by
  refine ⟨?_,TriplingClockElevenPriceBank.high_words,?_⟩ <;> decide +kernel

private theorem clock_twelve : TriplingAffineClockTwelve.Certified TriplingClockElevenPriceBank.rule := by
  decide +kernel

private theorem clock_eleven : TriplingAffineClockEleven.Certified TriplingClockElevenPriceBank.rule := by
  decide +kernel

open private masked from Collatz.Community.Ledger.TriplingAffineTwelveReduction

private theorem masked_budget (base : ℕ → ℕ) (b : ℕ) (m : mask b) : 152*b≤TriplingClockElevenPriceBank.rank base b := by
  exact (masked base b m).trans (TriplingClockElevenPriceBank.extends_rank base b)

open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

/-- The full physical twelfth clock at the amended rank, for both phases,
every depth, and every shortcut-invariant predicate. -/
private theorem twelve_agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^12*v)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have prices := TriplingClockElevenPriceBank.prices hb
  have interval {b n : ℕ} (paid : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P b)
      (pos : 0<n) (fee : 38*n<TriplingClockElevenPriceBank.rank base b) : P n ↔ P 1 :=
    TriplingClockElevenPriceBank.initial_interval hp prices paid pos fee
  have pos : 0<u := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at shape; omega
  by_cases mark : mask (2^d*u)
  · exact large hp interval (by positivity) (masked_budget base _ mark) below
  have depth : d≤7 := by
    by_contra! hi
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hi).trans (dvd_mul_right _ _))))
  have ends : (P u ↔ P 1) ∧ (P v ↔ P 1) := by
    by_cases positive : 1≤d
    · have raw := (extendedTriplingWeight_ge (2^d*u)).trans
        ((hb.1 _).trans (TriplingClockElevenPriceBank.bounds hb _).1)
      exact TriplingAffineClockTwelve.positive hp prices clock_twelve positive
        (by omega) odd ph adm shape raw (fun _ pn fee => interval below pn fee) below
    obtain rfl : d=0 := by omega
    simp only [pow_zero,one_mul] at mark adm below
    have three : D=3 := by
      by_contra no
      have two : D=2 := by clear * -ph no; omega
      rw [two] at shape
      exact mark (Or.inr (Or.inr (show u%4=1 by change 9*u=1+4096*v at shape;clear * -shape;omega)))
    have h : 27*u=1+4096*v := by rw [three] at shape; exact shape
    exact TriplingAffineClockTwelve.zero hp prices clock_twelve adm odd h
      (TriplingClockElevenPriceBank.clock_twelve_budget base (twelve_residue adm odd h))
      (fun _ pn fee => interval below pn fee) below
  exact (labels hp (shortcutFork_halvings d u)).trans
    (ends.1.trans (ends.2.symm.trans (triplingUpperHalving_upperLabel hp pos (by decide : 2≤12) ph shape).symm))


/-- Every physical depth and both phases of clock eleven under the rank
with the additional fivefold price on parents 4627 modulo 36864. -/
theorem clock_eleven_agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^11*v)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have prices := TriplingClockElevenPriceBank.prices hb
  exact TriplingAffineClockEleven.clock_eleven_agreement hp prices clock_eleven
    (TriplingClockElevenPriceBank.initial_interval hp prices) odd adm ph shape
    ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans (TriplingClockElevenPriceBank.bounds hb _).1))
    (masked_budget base _) (TriplingClockElevenPriceBank.clock_eleven_budget base) below

/-- Only clocks two through ten remain in this rank's global induction
hypothesis. At depth seven, only the phase nine and clocks through seven
occur in the hypothesis. -/
theorem collatz_of_clocks_to_ten {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤10 → (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have price := TriplingClockElevenPriceBank.prices hb
  apply dispatch price transport (TriplingClockElevenPriceBank.initial_interval reachesStep price)
    (fun b => (extendedTriplingWeight_ge b).trans ((hb.1 b).trans (TriplingClockElevenPriceBank.bounds hb b).1))
    _ _ (twelve_agreement reachesStep hb) (TriplingClockThirteenGateBudget.physical reachesStep hb) _ n pos
  · intro b selected
    exact selected.elim (masked_budget base b) (TriplingClockElevenPriceBank.residue192_budget base)
  · intro b residue
    apply le_trans _ (TriplingClockElevenPriceBank.extends_rank base b)
    apply le_trans _ (TriplingClockTwelvePriceBank.extends_rank base b)
    unfold TriplingAffinePriceBank.rank
    split
    · exact (Nat.mul_le_mul_right b (by decide : 4≤152)).trans (le_max_right ..)
    · rw [ite_eq_left (Or.inr residue)]
      exact le_max_right ..
  · intro b d u g v pb adm off narrow hd pr cap seven below
    by_cases is11 : g=11
    · subst g
      have solved := clock_eleven_agreement reachesStep hb pr.odd_v (pr.base ▸ adm)
        (phase d u) pr.upper (pr.base ▸ below)
      exact (triplingFiniteUpper_comparison reachesStep pr).mp (by simpa only [pr.base] using solved)
    exact low b d u g v pb adm off narrow hd pr (by omega) seven below

#print axioms clock_eleven_agreement
#print axioms collatz_of_clocks_to_ten
end CollatzConjecture.TriplingAffineElevenReduction
