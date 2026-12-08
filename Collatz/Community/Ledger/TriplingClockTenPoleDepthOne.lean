import Collatz.Community.Ledger.TriplingClockTenDepthOne
import Collatz.Community.Ledger.TriplingClockTenPoleSecondValuation

namespace CollatzConjecture.TriplingClockTenPoleDepthOne
open Function TriplingAffineRoute
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private labels from Collatz.Community.Ledger.TriplingCrossClockSignedFold
open private fold_three from Collatz.Community.Ledger.TriplingClockTenTwoForms

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem certified : TriplingClockTenDepthOne.Certified TriplingClockTenPolePriceBank.rule := by
  decide +kernel

/-- The full affine target family can be bought from any pole-rank parent
with the displayed room, including parents from other physical profiles. -/
theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (k : ℕ) {B : ℕ} (room : 75*(311+486*k)≤B)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P B) :
    P (18*(311+486*k)+1) ↔ P 1 := by
  have price := TriplingClockTenPolePriceBank.prices hb
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingClockTenPolePriceBank.bounds hb B).1)
  have pr := price (9955,15552) k (by decide +kernel)
  rw [show TriplingClockTenPolePriceBank.rule.fee (9955,15552)=1 by decide +kernel,one_mul] at pr
  change TriplingClockTenPolePriceBank.rank base (9955+15552*k)≤9955+15552*k at pr
  have bought := below _ (by omega : 0<9955+15552*k) (by omega)
    (pr.trans_lt ((show 9955+15552*k<B by clear * -room;omega).trans_le raw))
  rw [show 9955+15552*k=32*(311+486*k)+3 by omega] at bought
  exact TriplingClockTenDepthOne.receiver_with_prices hp price certified k room below raw
    (fun _ pos size => TriplingClockTenPolePriceBank.initial_interval hp price below pos size)
    (TriplingClockTenPoleSecondValuation.selector_at_gate hp (by rw [Nat.odd_iff];omega) bought).2

theorem comparison {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P (2*u)) :
    P v ↔ P (18*v+1) := by
  have ov := Nat.odd_iff.mp odd
  let k := v/486
  have vk : v=311+486*k := by dsimp only [k];clear * -ov adm shape;omega
  have raw := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans (TriplingClockTenPolePriceBank.bounds hb _).1)
  have target := receiver hp hb k (B:=2*u) (by clear * -vk shape;omega) below
  have lower := link hp (207,324) (311,486) 1 0 (by decide) k
  dsimp only [value] at lower
  have paid := TriplingClockTenPolePriceBank.initial_interval hp
    (TriplingClockTenPolePriceBank.prices hb) below (by omega : 0<207+324*k)
    ((show 38*(207+324*k)<2*u by clear * -vk shape;omega).trans_le raw)
  rw [←vk] at lower target
  exact lower.symm.trans (paid.trans target.symm)

theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P (2*u)) :
    P (2*u) ↔ P (9*(2*u)-1) := by
  have upper := triplingUpperHalving_upperLabel (h:=1) (d:=3) (g:=10) hp
    (by clear * -shape;omega : 0<u) (by decide) (Or.inl rfl) shape
  exact (labels hp (shortcutFork_halvings 1 u)).trans
    ((fold_three hp shape).trans ((comparison hp hb odd adm shape below).symm.trans upper.symm))

#print axioms certified
#print axioms receiver
#print axioms comparison
#print axioms agreement
end CollatzConjecture.TriplingClockTenPoleDepthOne
