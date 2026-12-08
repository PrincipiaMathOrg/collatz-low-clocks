import Collatz.Community.Ledger.TriplingClockNineFourthRetained
import Collatz.Community.Ledger.TriplingDepthSevenIntervalBank
import Collatz.Community.Ledger.TriplingDepthSevenCertificates
import Collatz.Community.Ledger.TriplingClockNinePhysical

/-! Clock-nine agreement at the original parent after raising the price on
the depth-seven class 384 modulo 512. -/
namespace CollatzConjecture.TriplingClockNineSevenRetained
open TriplingDepthSevenPriceBank
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute
open TriplingClockNineAdjacentProfiles
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private parent_class from Collatz.Community.Ledger.TriplingClockNineWeakAdjacent
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
open private Tile Tile.seed Tile.stride Tile.factor Tile.path tile cover from Collatz.Community.Ledger.TriplingClockNineZeroTripling

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

open private fourthRule fourthPrices from Collatz.Community.Ledger.TriplingClockNineFourthRetained
private abbrev depthRule := TriplingDepthSevenPriceBank.raiseRule fourthRule
private theorem depthPrices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) :
    Prices depthRule (TriplingDepthSevenPriceBank.rank base) :=
  TriplingDepthSevenPriceBank.prices_raise (fourthPrices hb) (fun _ => le_rfl)
private def test (t : Tile) : Bool :=
  let b : Form := ((Tile.factor t)*(19+9216*(Tile.seed t)),(Tile.factor t)*9216*(Tile.stride t))
  let v : Form := (1+486*(Tile.seed t),486*(Tile.stride t))
  accepts depthRule (Tile.path t) b v (3*v.1,3*v.2)
private theorem all_pass : ∀ i,test (tile i)=true := by decide +kernel

private theorem row {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (price : Prices depthRule V) {B v : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1))
    (i : Fin 20) (k : ℕ) (bv : B=19+9216*((Tile.seed (tile i))+(Tile.stride (tile i))*k))
    (vv : v=1+486*((Tile.seed (tile i))+(Tile.stride (tile i))*k))
    (room : (Tile.factor (tile i))*B ≤ V B) : P v ↔ P (3*v) := by
  let t:=tile i
  let b : Form := ((Tile.factor t)*(19+9216*(Tile.seed t)),(Tile.factor t)*9216*(Tile.stride t))
  let v' : Form := (1+486*(Tile.seed t),486*(Tile.stride t))
  have eb : value b k=(Tile.factor t)*B := by dsimp [b,t,value];rw [bv];ring
  have ec : value v' k=v := by dsimp [v',t,value];rw [vv];ring
  have et : value (3*v'.1,3*v'.2) k=3*v := by dsimp [v',t,value];rw [vv];ring
  have paid := TriplingAffinePairRoute.sound hp price below interval (Tile.path t) b v'
    (3*v'.1,3*v'.2) k (by rw [eb];exact room) (all_pass i)
  rwa [ec,et] at paid

private theorem cofactor {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (price : Prices depthRule V) {v B : ℕ} (odd : Odd v) (adm : B%9=1)
    (shape : 27*B=1+512*v) (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1))
    (room : TriplingClockNineZeroPriceBank.band (B,0)*B≤V B) : P v ↔ P (3*v) := by
  let k:=v/486
  have ov:=Nat.odd_iff.mp odd
  have vk : v=1+486*k := by dsimp only [k];clear * -ov adm shape;omega
  have bk : B=19+9216*k := by clear * -vk shape;omega
  obtain ⟨i,j,c,f⟩:=cover k
  apply row hp price below interval i j (bk.trans (congrArg (fun z => 19+9216*z) c))
    (vk.trans (congrArg (fun z => 1+486*z) c))
  rw [←bk] at f
  exact (Nat.mul_le_mul_right B f).trans room

/-- Every depth-zero, exponent-three clock-nine cofactor satisfies the tripling
comparison at its own clamped rank. -/
private theorem comparison {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {v B : ℕ} (odd : Odd v) (adm : B%9=1)
    (shape : 27*B=1+512*v) (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P B) :
    P v ↔ P (3*v) := by
  apply cofactor hp (depthPrices hb) odd adm shape below
    (fun _ pos cost => TriplingDepthSevenIntervalBank.initial_interval hp (TriplingDepthSevenPriceBank.prices hb) below pos cost)
  apply le_trans _ ((TriplingClockEightWeakPriceBank.extends_rank_old base B).trans ((TriplingClockEightThirdPriceBank.extends_rank base B).trans ((TriplingClockEightOnePriceBank.extends_rank base B).trans ((TriplingClockSevenFourthPriceBank.extends_rank base B).trans (extends_rank base B)))))
  apply TriplingClockNineZeroPriceBank.marked_budget base
  have ov:=Nat.odd_iff.mp odd
  omega


open TriplingClockNineRepairedRoutes
open private paid_ceiling from Collatz.Community.Ledger.TriplingClockNineFourthRetained
private theorem adjacent_certified : Adj.Certified (expanded depthRule) := by decide +kernel
private theorem tripling_certified : Trip.Certified (expanded depthRule) := by decide +kernel

open private ceiling from Collatz.Community.Ledger.TriplingClockNineRepairedRoutes
private theorem final_ceiling (base : ℕ→ℕ) : ∀ n,TriplingDepthSevenPriceBank.rank base n ≤ max (base n) (152*n) :=
  fun n => (upper base n).trans (max_le (paid_ceiling base n)
    ((Nat.mul_le_mul_right n (by decide : 152≤152)).trans (le_max_right ..)))
private theorem adjacent {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+512*v)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (2^d*u)) : P (v+1) ↔ P v := by
  have prices := depthPrices hb
  have envelope : ∀ n,TriplingDepthSevenPriceBank.rank base n ≤ max (base n) (152*n) :=
    final_ceiling base
  have floor := (extendedTriplingWeight_ge (2^d*u)).trans
    ((hb.1 _).trans (TriplingDepthSevenPriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (cost : 38*n<TriplingDepthSevenPriceBank.rank base (2^d*u)) : P n ↔ P 1 :=
    TriplingDepthSevenIntervalBank.initial_interval hp (TriplingDepthSevenPriceBank.prices hb) below pos cost
  have folded : P u ↔ P (v+1) := by
    simpa only [Nat.add_comm 1 v] using labels hp (TriplingClockTenTwoForms.prefix_nine region shape)
  apply folded.symm.trans
  apply Adj.cofactors_of_certified hp (lift_prices hb prices envelope) adjacent_certified odd adm phase region shape _ floor pay below
  intro hd hD deep
  subst d;subst D
  have raw : 243*u=1+512*v := shape
  have form : 243*(2^2*u)=4+2048*v := by norm_num;omega
  have pv := Nat.odd_iff.mp odd
  have row : v%4374=1729 := by norm_num at adm;clear * -pv raw adm;omega
  have cap := (TriplingClockNineWeakPriceBank.marked_budget base (parent_class row form deep)).trans ((TriplingClockNineZeroPriceBank.extends_rank base _).trans ((TriplingClockEightWeakPriceBank.extends_rank_old base _).trans ((TriplingClockEightThirdPriceBank.extends_rank base _).trans ((TriplingClockEightOnePriceBank.extends_rank base _).trans ((TriplingClockSevenFourthPriceBank.extends_rank base _).trans (extends_rank base _))))))
  apply folded.trans
  apply Iff.symm
  apply TriplingClockNineSignedBridge.physical hp (by clear * -row;omega) form
    ((by decide : 256∣1099511627776).trans deep) cap below pay
  let k := v/4374
  have vk : v=1729+4374*k := by dsimp [k];rw [←row,Nat.mod_add_div]
  have paid := prices (18442,46656) k (by decide +kernel)
  rw [show depthRule.fee (18442,46656)=1 by decide,one_mul] at paid
  change TriplingDepthSevenPriceBank.rank base (18442+46656*k)≤18442+46656*k at paid
  simpa only [show (32*v-2)/3=18442+46656*k by clear * -vk;omega] using paid

private theorem tripling_of_center {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ} (odd : Odd v)
    (adm : (2*u)%9=1) (shape : 27*u=1+512*v)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (2*u))
    (hard : 1073741824∣3*v+1 → (P (3*v)↔P 1)) : P (3*v) ↔ P v := by
  have prices := depthPrices hb
  have envelope : ∀ n,TriplingDepthSevenPriceBank.rank base n ≤ max (base n) (152*n) :=
    final_ceiling base
  have floor := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans (TriplingDepthSevenPriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (cost : 38*n<TriplingDepthSevenPriceBank.rank base (2*u)) : P n↔P 1 :=
    TriplingDepthSevenIntervalBank.initial_interval hp (TriplingDepthSevenPriceBank.prices hb) below pos cost
  have paid (deep : 1073741824∣3*v+1) : P v↔P 1 := by
    have four : 4∣3*v+1 := (by decide : 4∣1073741824).trans deep
    obtain ⟨z,h⟩ := four
    have t : shortcutStep v=2*z := by
      rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr odd)];omega
    have fold : P v ↔ P z := (hp v).trans (by rw [t]; exact labels hp (shortcutFork_halvings 1 z))
    exact fold.trans (pay z (by omega) ((show 38*z<2*u by omega).trans_le floor))
  apply Trip.of_certified hp (lift_prices hb prices envelope) tripling_certified odd adm shape below floor pay
  exact fun h => (hard h).trans (paid h).symm

private theorem paired : TriplingClockNineDepthFour.Checks TriplingDepthSevenPriceBank.rule := by decide +kernel
private theorem signed : TriplingClockNineSignedThird.Checks TriplingDepthSevenPriceBank.rule := by decide +kernel

open private local_clock from Collatz.Community.Ledger.TriplingClockNineOneRetained
open private site_price from Collatz.Community.Ledger.TriplingClockNineFourthRetained
private theorem two_site_price {base : ℕ→ℕ} (k n : ℕ)
    (site : n=1234+2592*k ∨ n=14806+31104*k) :
    TriplingDepthSevenPriceBank.rank base n≤TriplingClockElevenPriceBank.rank base n := by
  have free : n%512≠384 := by rcases site with h|h <;> omega
  rw [off base free]
  exact site_price k n site

/-- Every clock-nine parent, at every depth and either physical exponent. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+512*v) (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingDepthSevenPriceBank.bounds hb _).1)
  apply (local_clock hp hb (TriplingDepthSevenPriceBank.prices hb) paired two_site_price
    (TriplingDepthSevenIntervalBank.initial_interval hp (TriplingDepthSevenPriceBank.prices hb)) odd adm phase shape raw
    (fun h => (((masked_budget base _ h).trans (TriplingClockTenPolePriceBank.extends_rank base _)).trans
      (TriplingClockNineWeakPriceBank.extends_rank base _)).trans ((TriplingClockNineZeroPriceBank.extends_rank base _).trans ((TriplingClockEightWeakPriceBank.extends_rank_old base _).trans ((TriplingClockEightThirdPriceBank.extends_rank base _).trans ((TriplingClockEightOnePriceBank.extends_rank base _).trans ((TriplingClockSevenFourthPriceBank.extends_rank base _).trans (extends_rank base _))))))) below).mpr
  refine ⟨?_,fun r => adjacent hp hb odd adm phase r shape below⟩
  intro d3
  by_cases zero : d=0
  · subst d;subst D
    exact (comparison hp hb odd (by simpa using adm)
      shape (by simpa using below)).symm
  obtain ⟨rfl,rfl⟩ : d=1 ∧ D=3 := by clear * -phase d3 zero;omega
  apply tripling_of_center hp hb odd adm shape below
  intro deep
  apply TriplingClockNineSignedThird.paid3v_via hp (TriplingDepthSevenPriceBank.prices hb) signed _ adm shape deep raw
      (fun _ p h => TriplingDepthSevenIntervalBank.initial_interval hp (TriplingDepthSevenPriceBank.prices hb) below p h) below
  exact TriplingClockNineSignedThird.middle_of_weak hb
      (fun n h => ((((((off base (n:=n) (by clear * -h;omega)).trans (TriplingClockSevenFourthPriceBank.off base (by clear * -h;omega))).trans (TriplingClockEightOnePriceBank.off base (by clear * -h;omega))).trans (TriplingClockEightThirdPriceBank.off base (by clear * -h;omega))).trans (TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -h;omega))).trans (TriplingClockNineZeroPriceBank.rank_eq_of_off base (by clear * -h;omega))).le)

#print axioms agreement
end CollatzConjecture.TriplingClockNineSevenRetained
