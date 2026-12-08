import Collatz.Community.Ledger.TriplingClockSevenTriplingReceiver
import Collatz.Community.Ledger.TriplingClockSevenFourthIntervalBank

/-! The depth-two, fourth-exponent comparison at clock seven with the
capped physical parent rank. -/
namespace CollatzConjecture.TriplingClockSevenFourthProfile
open TriplingClockSevenFourthPriceBank
set_option maxHeartbeats 2400000

private theorem coordinates {u v : ℕ} (odd : Odd v) (adm : (4*u)%9=1)
    (shape : 81*u=1+128*v) : ∃ k, 4*u=3268+9216*k := by
  obtain ⟨n,hn⟩:=odd
  have uk : u=817+2304*(u/2304) := by omega
  exact ⟨u/2304,by omega⟩

/-- The cofactor table and the interval theorem apply at the original parent
on the entire depth-two progression. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (4*u)%9=1) (shape : 81*u=1+128*v)
    (below : TriplingAgreementBelowWith (rank base) P (4*u)) :
    P (4*u)↔P (9*(4*u)-1) := by
  obtain ⟨k,bk⟩:=coordinates odd adm shape
  have room:=budget base (n:=4*u) (by clear * -bk;omega)
  rw [bk] at room below ⊢
  exact TriplingClockSevenSecondFourth.comparison_at hp (prices hb) k room below
    (fun _ pos fee => TriplingClockSevenFourthIntervalBank.initial_interval hp (prices hb) below pos fee)

/-- An arbitrary parent can fund both native tripling labels using its own lower-rank hypothesis. -/
theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {parent : ℕ} (k : ℕ)
    (room : charge caps (3268+9216*k,0)*(3268+9216*k)≤rank base parent)
    (below : TriplingAgreementBelowWith (rank base) P parent) :
    (P (9*(17+48*k))↔P 1) ∧ (P (27*(17+48*k))↔P 1) :=
  TriplingClockSevenTriplingReceiver.paid_at hp (prices hb) k room below
    (fun _ pos fee => TriplingClockSevenFourthIntervalBank.initial_interval hp (prices hb) below pos fee)

#print axioms receiver
#print axioms agreement
end CollatzConjecture.TriplingClockSevenFourthProfile
