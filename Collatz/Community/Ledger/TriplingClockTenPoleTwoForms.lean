import Collatz.Community.Ledger.TriplingClockTenTwoForms
import Collatz.Community.Ledger.TriplingClockTenPolePriceBank

/-! Clock-ten affine reduction with the negative-seventeen half-parent price. -/
namespace CollatzConjecture.TriplingClockTenPoleTwoForms
open TriplingAffinePriceBank
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private Certified paid_row fold_three fold_four_five from Collatz.Community.Ledger.TriplingClockTenTwoForms
open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem checked : Certified TriplingClockTenPolePriceBank.rule := by decide +kernel

/-- The complete physical clock-ten comparison is equivalent to the two
ordinary cofactor comparisons at exponents three through five. -/
theorem clock_ten_iff {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔
      ((D=3 → (P v ↔ P (18*v+1))) ∧ ((D=4 ∨ D=5) → (P v ↔ P (2*v+1)))) := by
  have pos : 0<u := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at shape;omega
  have lower := labels hp (shortcutFork_halvings d u)
  have upper := triplingUpperHalving_upperLabel hp pos (by decide : 2≤10) phase shape
  have eqv := iff_congr lower upper
  constructor
  · intro parent
    have h := eqv.mp parent
    exact ⟨fun ht => h.symm.trans (fold_three hp (by simpa only [ht,show (3:ℕ)^3=27 by decide] using shape)),
      fun ht => h.symm.trans (fold_four_five hp ht shape)⟩
  rintro ⟨three,four⟩
  have price := TriplingClockTenPolePriceBank.prices hb
  by_cases mark : mask (2^d*u)
  · exact large hp (TriplingClockTenPolePriceBank.initial_interval hp price)
      (by positivity) ((masked_budget base _ mark).trans (TriplingClockTenPolePriceBank.extends_rank base _)) below
  apply eqv.mpr
  by_cases d3 : D=3
  · exact (fold_three hp (by simpa only [d3,show (3:ℕ)^3=27 by decide] using shape)).trans (three d3).symm
  by_cases d45 : D=4 ∨ D=5
  · exact (fold_four_five hp d45 shape).trans (four d45).symm
  have depth : d≤7 := by
    by_contra! hi
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hi).trans (dvd_mul_right _ _))))
  have high : 6≤D := by
    by_contra! small
    obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by clear * -phase d3 d45 small;omega
    change 9*u=1+1024*v at shape
    exact mark (Or.inr (Or.inr (show (2^0*u)%4=1 by simp only [pow_zero,one_mul];clear * -shape;omega)))
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockTenPolePriceBank.bounds hb _).1)
  obtain ⟨l,r⟩ := paid_row hp price checked (by omega) depth odd high phase adm shape raw
    (fun _ pn fee => TriplingClockTenPolePriceBank.initial_interval hp price below pn fee) below
  exact l.trans r.symm


#print axioms clock_ten_iff
end CollatzConjecture.TriplingClockTenPoleTwoForms
