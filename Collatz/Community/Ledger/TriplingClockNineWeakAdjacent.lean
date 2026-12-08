import Collatz.Community.Ledger.TriplingClockNineAdjacentProfiles
import Collatz.Community.Ledger.TriplingClockNineSignedBridge
import Collatz.Community.Ledger.TriplingClockNineWeakPriceBank

/-! The four adjacent profiles at the rank with a twofold floor on the
single remaining negative-one parent progression. -/
namespace CollatzConjecture.TriplingClockNineWeakAdjacent
open TriplingAffinePriceBank TriplingClockNineAdjacentProfiles
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
private abbrev rank := TriplingClockNineWeakPriceBank.rank
private abbrev rule := TriplingClockNineWeakPriceBank.rule
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000

private theorem checked : Certified (expanded rule) := by decide +kernel

/-- Exact conversion from the signed cofactor ray to its parent rank class. -/
private theorem parent_class {B v : ℕ} (row : v%4374=1729)
    (shape : 243*B=4+2048*v) (deep : 1099511627776 ∣ v+1) :
    B%20266198323167232=5912132844161260 := by
  obtain ⟨t,ht⟩ := deep
  have binary : 243*B ≡ 243*5912132844161260 [MOD 2251799813685248] := by
    change (243*B)%2251799813685248=(243*5912132844161260)%2251799813685248
    norm_num
    omega
  have bmod := binary.cancel_left_of_coprime (show Nat.Coprime 2251799813685248 243 by decide +kernel)
  have b9 : B ≡ 5912132844161260 [MOD 9] := by
    change B%9=5912132844161260%9
    norm_num
    omega
  have total := (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 9 2251799813685248 by decide +kernel)).mp ⟨b9,bmod⟩
  change B%20266198323167232=5912132844161260%20266198323167232 at total
  norm_num at total
  exact total

/-- Every adjacent profile at clock nine has equal labels at the original
physical parent. The twofold floor is needed only in the depth-two,
exponent-five deep cofactor case. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+512*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) : P (v+1) ↔ P v := by
  have prices := TriplingClockNineWeakPriceBank.prices hb
  have envelope : ∀ n,rank base n ≤ max (base n) (152*n) :=
    cap_raise _ _ _ _ _ (pole_cap base) (by decide)
  have floor := (extendedTriplingWeight_ge (2^d*u)).trans
    ((hb.1 _).trans (TriplingClockNineWeakPriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (cost : 38*n<rank base (2^d*u)) : P n ↔ P 1 :=
    TriplingClockNineWeakPriceBank.initial_interval hp prices below pos cost
  have folded : P u ↔ P (v+1) := by
    simpa only [Nat.add_comm 1 v] using labels hp (TriplingClockTenTwoForms.prefix_nine region shape)
  apply folded.symm.trans
  apply cofactors_of_certified hp (lift_prices hb prices envelope) checked odd adm phase region shape _ floor pay below
  intro hd hD deep
  subst d;subst D
  have raw : 243*u=1+512*v := shape
  have form : 243*(2^2*u)=4+2048*v := by norm_num;omega
  have pv := Nat.odd_iff.mp odd
  have row : v%4374=1729 := by norm_num at adm;clear * -pv raw adm;omega
  have cap := TriplingClockNineWeakPriceBank.marked_budget base (parent_class row form deep)
  apply folded.trans
  apply Iff.symm
  apply TriplingClockNineSignedBridge.physical hp (by clear * -row;omega) form
    ((by decide : 256∣1099511627776).trans deep) cap below pay
  let k := v/4374
  have vk : v=1729+4374*k := by dsimp [k];rw [←row,Nat.mod_add_div]
  have paid := prices (18442,46656) k (by decide +kernel)
  rw [show rule.fee (18442,46656)=1 by decide,one_mul] at paid
  change rank base (18442+46656*k)≤18442+46656*k at paid
  simpa only [show (32*v-2)/3=18442+46656*k by clear * -vk;omega] using paid

#print axioms agreement
end CollatzConjecture.TriplingClockNineWeakAdjacent
