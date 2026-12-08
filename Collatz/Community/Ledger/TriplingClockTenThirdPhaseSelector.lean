import Collatz.Community.Ledger.TriplingClockTenTwoForms
import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich

namespace CollatzConjecture.TriplingClockTenThirdPhaseSelector
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
open Function TriplingAffineRoute
open private labels from Collatz.Community.Ledger.TriplingCrossClockSignedFold

private theorem fold_lower (v : ℕ) : shortcutStep^[5] (32*v+3)=9*v+1 := by
  have lift := shortcutIterate_add_pow 5 3 v
  rw [show (2:ℕ)^5=32 by decide,show shortcutStep^[5] 3=1 by decide,
    show shortcutSlope 5 3=9 by decide] at lift
  simpa only [Nat.add_comm 3,Nat.add_comm 1] using lift

private theorem fold_upper (v : ℕ) : shortcutStep^[5] (9*(32*v+3)-1)=81*v+8 := by
  have lift := shortcutIterate_add_pow 5 26 (9*v)
  rw [show (2:ℕ)^5=32 by decide,show shortcutStep^[5] 26=8 by decide,
    show shortcutSlope 5 26=9 by decide] at lift
  rw [show 9*(32*v+3)-1=26+32*(9*v) by omega,lift]
  omega

private theorem edge {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B u v : ℕ} (odd : Odd v) (shape : 27*u=1+1024*v) (room : u ≤ B)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P B) :
    P (81*v+8) ↔ P (3*v) := by
  have ov := Nat.odd_iff.mp odd
  have rep : v=41+54*(v/54) := by omega
  have pr := TriplingClockElevenPriceBank.prices hb (1315,1728) (v/54)
    (by decide : TriplingClockElevenPriceBank.rule.permit (1315,1728)=true)
  rw [show TriplingClockElevenPriceBank.rule.fee (1315,1728)=1 by decide,one_mul] at pr
  change TriplingClockElevenPriceBank.rank base (1315+1728*(v/54)) ≤ _ at pr
  change _ ≤ 1315+1728*(v/54) at pr
  rw [show 1315+1728*(v/54)=32*v+3 by omega] at pr
  have cap := (extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingClockElevenPriceBank.bounds hb B).1)
  have edge := below (32*v+3) (by omega) (by omega) (pr.trans_lt ((show 32*v+3 < B by omega).trans_le cap))
  have right := ((labels hp (fold_upper v)).symm.trans edge.symm).trans (labels hp (fold_lower v))
  have stepOdd (n : ℕ) (oddn : Odd n) : P n ↔ P (3*n+1) := by
    have step : 3*n+1 = 2*shortcutStep n := by
      rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr oddn)]
      have := Nat.odd_iff.mp oddn
      omega
    exact (hp n).trans (by rw [step];exact (labels hp (shortcutFork_halvings 1 (shortcutStep n))).symm)
  have crop := stepOdd (3*v) (((by decide : Odd (3:ℕ))).mul odd)
  rw [show 3*(3*v)+1=9*v+1 by omega] at crop
  exact right.trans crop.symm

private theorem target_step (v : ℕ) : shortcutStep (18*v+1)=27*v+2 := by
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
  omega

theorem alternative {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B u v : ℕ} (odd : Odd v) (shape : 27*u=1+1024*v) (room : u ≤ B)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P B) :
    (P (18*v+1) ↔ P (9*v)) ∨ (P (18*v+1) ↔ P (3*v)) := by
  have target := hp (18*v+1)
  rw [target_step] at target
  rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=9*v+1) (by omega) with e|e
  · left
    rw [show 9*v+1-1=9*v by omega,show 3*(9*v+1)-1=27*v+2 by omega] at e
    exact target.trans e.symm
  · right
    rw [show 9*(9*v+1)-1=81*v+8 by omega,show 3*(9*v+1)-1=27*v+2 by omega] at e
    exact target.trans (e.symm.trans (edge hp hb odd shape room below))

private theorem joined5 (k : ℕ) :
    shortcutStep^[5] (27*(95+96*k)+2)=shortcutStep^[5] (81*(95+96*k)+8) := by
  have l := shortcutIterate_add_pow 5 7 (80+81*k)
  have r := shortcutIterate_add_pow 5 23 (240+243*k)
  rw [show (2:ℕ)^5=32 by decide,show shortcutStep^[5] 7=20 by decide,show shortcutSlope 5 7=81 by decide] at l
  rw [show (2:ℕ)^5=32 by decide,show shortcutStep^[5] 23=20 by decide,show shortcutSlope 5 23=27 by decide] at r
  rw [show 27*(95+96*k)+2=7+32*(80+81*k) by omega,
    show 81*(95+96*k)+8=23+32*(240+243*k) by omega,l,r]
  omega

private theorem joined3 (k : ℕ) :
    shortcutStep^[3] (3*(95+96*k))=shortcutStep^[3] (31+32*k) := by
  have l := shortcutIterate_add_pow 3 5 (35+36*k)
  have r := shortcutIterate_add_pow 3 7 (3+4*k)
  rw [show (2:ℕ)^3=8 by decide,show shortcutStep^[3] 5=2 by decide,show shortcutSlope 3 5=3 by decide] at l
  rw [show (2:ℕ)^3=8 by decide,show shortcutStep^[3] 7=26 by decide,show shortcutSlope 3 7=27 by decide] at r
  rw [show 3*(95+96*k)=5+8*(35+36*k) by omega,
    show 31+32*k=7+8*(3+4*k) by omega,l,r]
  omega

private theorem merger {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {m x y : ℕ} (path : shortcutStep^[m] x=shortcutStep^[m] y) : P x ↔ P y :=
  (labels hp path).trans (labels hp (rfl : shortcutStep^[m] y=shortcutStep^[m] y)).symm

/-- The parent comparison on the entire long initial even block of v+1.
Both cofactors use the strict interval estimate at the same parent. -/
theorem long_tail {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1) (phase : 3=d+2 ∨ 3=d+3)
    (shape : 27*u=1+1024*v) (tail : 32∣v+1)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have r : u≤2^d*u := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
  let k := v/96
  have vk : v=95+96*k := by dsimp [k]; omega
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockElevenPriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (size : 38*n<u) : P n ↔ P 1 :=
    TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb)
      below pos (size.trans_le (r.trans raw))
  have paid₁ := pay (31+32*k) (by omega) (by clear * -vk shape; omega)
  have paid₂ := pay (63+64*k) (by omega) (by clear * -vk shape; omega)
  have cut := hp (63+64*k)
  rw [show shortcutStep (63+64*k)=v by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)];omega] at cut
  have rhs : P (18*v+1) ↔ P (81*v+8) := by
    apply (hp _).trans
    rw [target_step,vk]
    exact merger hp (joined5 k)
  have next := edge hp hb odd shape r below
  have small : P (3*v) ↔ P (31+32*k) := by rw [vk];exact merger hp (joined3 k)
  apply (TriplingClockTenTwoForms.clock_ten_iff hp hb odd adm phase (D:=3) shape below).mpr
  exact ⟨fun _ => (cut.symm.trans paid₂).trans (rhs.trans (next.trans (small.trans paid₁))).symm,by omega⟩

#print axioms alternative
#print axioms long_tail
end CollatzConjecture.TriplingClockTenThirdPhaseSelector
