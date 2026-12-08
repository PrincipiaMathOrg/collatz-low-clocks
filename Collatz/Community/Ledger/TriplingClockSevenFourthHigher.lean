import Collatz.Community.Ledger.TriplingClockSevenFourthPricePorts
import Collatz.Community.Ledger.TriplingPoleRankReduction
import Collatz.Community.Ledger.TriplingAffineClockEleven
import Collatz.Community.Ledger.TriplingClockSevenFourthPriceBank
import Collatz.Community.Ledger.TriplingClockThirteenGateBudget

namespace CollatzConjecture.TriplingClockSevenFourthHigher
open TriplingAffinePriceBank
open private reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction
open private dispatch large twelve_residue from Collatz.Community.Ledger.TriplingAffineTwelveReduction

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open private masked from Collatz.Community.Ledger.TriplingAffineTwelveReduction

private theorem masked_budget (base : ℕ → ℕ) (b : ℕ) (m : mask b) : 152*b≤TriplingClockSevenFourthPriceBank.rank base b := by
  exact (((masked base b m).trans (TriplingClockElevenPriceBank.extends_rank base b)).trans (TriplingClockTenPolePriceBank.extends_rank base b)).trans (TriplingClockNineWeakPriceBank.extends_rank base b) |>.trans (TriplingClockSevenFourthPriceBank.extends_weak base b)

open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

/-- The full physical twelfth clock at the amended rank, for both phases,
every depth, and every shortcut-invariant predicate. -/
private theorem twelve_agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^12*v)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have prices := TriplingClockSevenFourthPriceBank.prices hb
  have interval {b n : ℕ} (paid : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P b)
      (pos : 0<n) (fee : 38*n<TriplingClockSevenFourthPriceBank.rank base b) : P n ↔ P 1 :=
    TriplingClockSevenFourthPriceBank.initial_interval hp prices paid pos fee
  have pos : 0<u := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at shape; omega
  by_cases mark : mask (2^d*u)
  · exact large hp interval (by positivity) (masked_budget base _ mark) below
  have depth : d≤7 := by
    by_contra! hi
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hi).trans (dvd_mul_right _ _))))
  have ends : (P u ↔ P 1) ∧ (P v ↔ P 1) := by
    by_cases positive : 1≤d
    · have raw := (extendedTriplingWeight_ge (2^d*u)).trans
        ((hb.1 _).trans (TriplingClockSevenFourthPriceBank.bounds hb _).1)
      exact TriplingAffineClockTwelve.positive hp prices TriplingClockSevenFourthPriceBank.clock_twelve_certified positive
        (by omega) odd ph adm shape raw (fun _ pn fee => interval below pn fee) below
    obtain rfl : d=0 := by omega
    simp only [pow_zero,one_mul] at mark adm below
    have three : D=3 := by
      by_contra no
      have two : D=2 := by clear * -ph no; omega
      rw [two] at shape
      exact mark (Or.inr (Or.inr (show u%4=1 by change 9*u=1+4096*v at shape;clear * -shape;omega)))
    have h : 27*u=1+4096*v := by rw [three] at shape; exact shape
    exact TriplingAffineClockTwelve.zero hp prices TriplingClockSevenFourthPriceBank.clock_twelve_certified adm odd h
      (TriplingClockSevenFourthPriceBank.clock_twelve_budget base (twelve_residue adm odd h))
      (fun _ pn fee => interval below pn fee) below
  exact (labels hp (shortcutFork_halvings d u)).trans
    (ends.1.trans (ends.2.symm.trans (triplingUpperHalving_upperLabel hp pos (by decide : 2≤12) ph shape).symm))


/-- Every physical depth and both phases of clock eleven under the rank
with the clamped clock-nine depth-zero floor. -/
theorem clock_eleven_agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^11*v)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have prices := TriplingClockSevenFourthPriceBank.prices hb
  exact TriplingAffineClockEleven.clock_eleven_agreement hp prices TriplingClockSevenFourthPriceBank.clock_eleven_certified
    (TriplingClockSevenFourthPriceBank.initial_interval hp prices) odd adm ph shape
    ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans (TriplingClockSevenFourthPriceBank.bounds hb _).1))
    (masked_budget base _) (TriplingClockSevenFourthPriceBank.clock_eleven_budget base) below

open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute
open private retained_gate_prices from Collatz.Community.Ledger.TriplingPoleRankReduction

private theorem zero_gate_prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base)
    (x : TriplingAffineRoute.Form) (k : ℕ) (mem:x∈TriplingClockThirteenGateBudget.gates) :
    TriplingClockSevenFourthPriceBank.rank base (TriplingAffineRoute.value x k)≤
      TriplingClockThirteenGateBudget.fee x*base (TriplingAffineRoute.value x k) :=
  TriplingClockSevenFourthPriceBank.thirteen_gate_prices hb x k mem

private theorem thirteen_agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base) (k : ℕ)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P (96787+147456*k)) :
    P (96787+147456*k) ↔ P (9*(96787+147456*k)-1) := by
  have interval {b n : ℕ} (lo : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P b)
      (pos : 0<n) (small : 38*n<TriplingClockSevenFourthPriceBank.rank base b) : P n ↔ P 1 :=
    TriplingClockSevenFourthPriceBank.initial_interval hp (TriplingClockSevenFourthPriceBank.prices hb) lo pos small
  by_cases done : k%4786794979138807529472≠3015671397721735913997
  · exact TriplingClockThirteenGateBudget.complement hp hb
      (fun n => (TriplingClockSevenFourthPriceBank.bounds hb n).1)
      (zero_gate_prices hb) interval k done below
  · apply TriplingClockThirteenGateBudget.charged hp interval k _ below
    apply TriplingClockSevenFourthPriceBank.sparse_budget
    simp only [TriplingAffinePriceBank.sparseMod,TriplingAffinePriceBank.sparseResidue]
    omega

private theorem thirteen_physical {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (adm : B%9=1) (oddv : Odd v) (shape : 3^3*B=1+2^13*v)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P B) :
    P B ↔ P (9*B-1) := by
  have odd := Nat.odd_iff.mp oddv
  have rep : B=96787+147456*(B/147456) := by norm_num at shape;omega
  rw [rep] at below ⊢
  exact thirteen_agreement hp hb _ below

/-- Only clocks two through ten remain in this rank's global induction
hypothesis. At depth seven, only the phase nine and clocks through seven
occur in the hypothesis. -/
theorem collatz_of_clocks_to_ten {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤10 → (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have price := TriplingClockSevenFourthPriceBank.prices hb
  apply dispatch price TriplingClockSevenFourthPriceBank.transport_certified (TriplingClockSevenFourthPriceBank.initial_interval reachesStep price)
    (fun b => (extendedTriplingWeight_ge b).trans ((hb.1 b).trans (TriplingClockSevenFourthPriceBank.bounds hb b).1))
    _ _ (twelve_agreement reachesStep hb) (thirteen_physical reachesStep hb) _ n pos
  · intro b selected
    exact selected.elim (masked_budget base b) (TriplingClockSevenFourthPriceBank.residue192_budget base)
  · intro b residue
    apply le_trans _ (TriplingClockSevenFourthPriceBank.extends_weak base b)
    apply le_trans _ (TriplingClockNineWeakPriceBank.extends_rank base b)
    apply le_trans _ (TriplingClockTenPolePriceBank.extends_rank base b)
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
end CollatzConjecture.TriplingClockSevenFourthHigher
