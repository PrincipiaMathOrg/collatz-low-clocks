import Collatz.Community.Ledger.TriplingClockEightOneHigher
import Collatz.Community.Ledger.TriplingClockSevenRetainedEightHigh
import Collatz.Community.Ledger.TriplingClockSevenRetainedEightMiddle
import Collatz.Community.Ledger.TriplingClockSevenRetainedEightFifth
import Collatz.Community.Ledger.TriplingClockSevenRetainedEightZero
import Collatz.Community.Ledger.TriplingClockSevenRetainedEightOne

/-! Retention of every clock-eight comparison at the clock-seven fourth-exponent rank. -/
namespace CollatzConjecture.TriplingClockSevenRetainedEight
open TriplingClockSevenFourthPriceBank (rank)
open TriplingAffinePriceBank (mask)
open private reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction
open private masked_budget from Collatz.Community.Ledger.TriplingClockEightOneHigher
set_option maxHeartbeats 4000000

private theorem active_agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (hd : d≤7) (off : (2^d*u)%4≠1) (odd : Odd v)
    (adm : (2^d*u)%9=1) (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    P (2^d*u)↔P (9*(2^d*u)-1) := by
  by_cases three : D=3
  · subst D
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · have done := TriplingClockSevenRetainedEightZero.agreement hp hb odd
        (by simpa only [pow_zero,one_mul] using adm) shape
        (by simpa only [pow_zero,one_mul] using below)
      simpa only [pow_zero,one_mul] using done
    · exact TriplingClockSevenRetainedEightOne.agreement hp hb odd adm shape below
  by_cases four : D=4
  · subst D
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · exact TriplingClockSevenRetainedEightMiddle.One.agreement hp hb odd adm shape below
    · exact TriplingClockSevenRetainedEightMiddle.Two.agreement hp hb odd adm shape below
  by_cases five : D=5
  · subst D
    rcases (show d=2 ∨ d=3 by omega) with rfl|rfl
    · exact TriplingClockSevenRetainedEightFifth.agreement hp hb odd adm shape below
    · exact TriplingClockSevenRetainedEightMiddle.Three.agreement hp hb odd adm shape below
  have high : 6≤D := by
    by_contra! small
    have two : D=2 := by omega
    have zero : d=0 := by omega
    subst d; subst D
    norm_num at off shape
    omega
  have eq := TriplingClockSevenRetainedEightHigh.all_high hp hb (show 1≤d by omega)
    hd odd high ph adm shape below
  have pos : 0<u := by by_contra! h; simp [show u=0 by omega] at shape; omega
  have upper := triplingUpperHalving_upperLabel hp (h:=d) (d:=D) (g:=8)
    pos (by decide) ph shape
  have lower := labels hp (shortcutFork_halvings d u)
  exact lower.trans (eq.trans upper.symm)

/-- The complete physical eighth clock, with every depth and both phases,
uses only the original parent's actual capped-rank induction hypothesis. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    P (2^d*u)↔P (9*(2^d*u)-1) := by
  have pos : 0<u := by by_contra! h; simp [show u=0 by omega] at shape; omega
  have interval {b n : ℕ} (ih : TriplingAgreementBelowWith (rank base) P b)
      (pn : 0<n) (fee : 38*n<rank base b) : P n↔P 1 :=
    TriplingClockSevenFourthIntervalBank.initial_interval hp (TriplingClockSevenFourthPriceBank.prices hb) ih pn fee
  by_cases charged : mask (2^d*u)
  · exact large hp interval (by positivity) ((masked_budget base _ charged).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)) below
  have hd : d≤7 := by
    by_contra! too_deep
    exact charged (Or.inl (Nat.mod_eq_zero_of_dvd
      ((Nat.pow_dvd_pow 2 too_deep).trans (dvd_mul_right _ _))))
  have off : (2^d*u)%4≠1 := fun h => charged (Or.inr (Or.inr h))
  exact active_agreement hp hb hd off odd adm ph shape below

#print axioms agreement
end CollatzConjecture.TriplingClockSevenRetainedEight
