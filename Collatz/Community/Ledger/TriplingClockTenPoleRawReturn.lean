import Collatz.Community.Ledger.TriplingClockTenZeroRawReturn
import Collatz.Community.Ledger.TriplingClockTenPolePriceBank

/-! The ternary-return comparison at the rank charging the negative-seventeen half-parent. -/
namespace CollatzConjecture.TriplingClockTenPoleRawReturn
open TriplingAffineRoute
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private avoid from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
set_option maxHeartbeats 2000000
private abbrev rank := TriplingClockTenPolePriceBank.rank
private abbrev rule := TriplingClockTenPolePriceBank.rule

theorem paid_v {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ} (odd : Odd v) (shape : 27*u=1+1024*v)
    (below : TriplingAgreementBelowWith (rank base) P u) : P v ↔ P 1 := by
  have ov := Nat.odd_iff.mp odd
  let k:=v/54
  have form : v=41+54*k := by dsimp [k];omega
  clear_value k
  have anc := link hp (27,36) (41,54) 1 0 (by decide) k
  dsimp only [value] at anc
  have raw := (extendedTriplingWeight_ge u).trans ((hb.1 u).trans (TriplingClockTenPolePriceBank.bounds hb u).1)
  rw [←form] at anc
  exact anc.symm.trans (TriplingClockTenPolePriceBank.initial_interval hp (TriplingClockTenPolePriceBank.prices hb) below
    (by clear * -k;omega) ((show 38*(27+36*k)<u by clear * -form shape;omega).trans_le raw))

/-- The affine gate from the lower-first ternary return closes the entire
positive ternary charge at c, already from eleven fixed ternary digits. -/
theorem charged_with_prices {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u v c : ℕ} (shape : 27*u=1+1024*v) (center : 3*c=4*v+1) (tr : c%177147=1)
    (raw : u≤V u) (gate : ∀ t,V (10+2654208*t)≤10+2654208*t)
    (interval : ∀ n,0<n → 38*n<V u → (P n↔P 1)) (paid : P v↔P 1)
    (below : TriplingAgreementBelowWith V P u) : P u ↔ P (9*u-1) := by
  let t:=c/177147
  have fc : c=1+177147*t := by dsimp [t];rw [←tr,Nat.mod_add_div]
  clear_value t
  have fu : u=19+5038848*t := by linarith only [shape,center,fc]
  have tp : 0<t := by
    by_contra! z
    have h : t=0:=by omega
    rw [h] at fc
    clear * -fc center
    omega
  have wg := gate t
  have ask := below (10+2654208*t) (by clear * -t;omega) (by clear * -t;omega) (wg.trans_lt ((show 10+2654208*t<u by clear * -fu;omega).trans_le raw))
  have donor := link hp (10,2654208) (1,104976) 11 0 (by decide) t
  have upper := link hp (89,23887872) (17,4251528) 12 0 (by decide) t
  have start := link hp (19,5038848) (17,4251528) 5 0 (by decide) t
  dsimp only [value] at donor upper start
  rw [show 9*(10+2654208*t)-1=89+23887872*t by clear * -t;omega] at ask
  rw [←fu] at start
  have pay := interval _
    (show 0<1+104976*t by clear * -t;omega) ((show 38*(1+104976*t)<u by clear * -fu tp;omega).trans_le raw)
  have left := start.trans (upper.symm.trans (ask.symm.trans (donor.trans pay)))
  have right := triplingUpperHalving_upperLabel hp (h:=0) (d:=3) (show 0<u by clear * -fu;omega) (by decide : 2≤10) (Or.inr rfl) shape
  simp only [pow_zero,one_mul] at right
  exact left.trans (paid.symm.trans right.symm)

theorem charged {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v c : ℕ} (odd : Odd v) (shape : 27*u=1+1024*v)
    (center : 3*c=4*v+1) (tr : c%177147=1) (below : TriplingAgreementBelowWith (rank base) P u) :
    P u ↔ P (9*u-1) := by
  apply charged_with_prices hp shape center tr
    ((extendedTriplingWeight_ge u).trans ((hb.1 u).trans (TriplingClockTenPolePriceBank.bounds hb u).1))
    _ (fun _ pos fee => TriplingClockTenPolePriceBank.initial_interval hp (TriplingClockTenPolePriceBank.prices hb) below pos fee)
    (paid_v hp hb odd shape below) below
  intro t
  have wg := TriplingClockTenPolePriceBank.prices hb (10,2654208) t (by decide +kernel)
  rw [show rule.fee (10,2654208)=1 by decide,one_mul] at wg
  exact wg

#print axioms paid_v
#print axioms charged_with_prices
#print axioms charged
end CollatzConjecture.TriplingClockTenPoleRawReturn
