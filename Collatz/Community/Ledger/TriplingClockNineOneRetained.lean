import Collatz.Community.Ledger.TriplingClockNineThirdRetained
import Collatz.Community.Ledger.TriplingClockEightOneIntervalBank
import Collatz.Community.Ledger.TriplingClockEightOneCertificates
import Collatz.Community.Ledger.TriplingClockNinePhysical

/-! Clock-nine agreement at the original parent after raising the price on
the capped even class 550 modulo 9216. -/
namespace CollatzConjecture.TriplingClockNineOneRetained
open TriplingClockEightOnePriceBank
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute
open TriplingClockNineAdjacentProfiles
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private parent_class from Collatz.Community.Ledger.TriplingClockNineWeakAdjacent
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
open private Tile Tile.seed Tile.stride Tile.factor Tile.path tile cover from Collatz.Community.Ledger.TriplingClockNineZeroTripling

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

private abbrev envelopeRule := TriplingClockEightOnePriceBank.raiseRule <| TriplingClockEightThirdPriceBank.raiseRule
  (TriplingClockTwelvePriceBank.raiseRule TriplingClockNineRepairedRoutes.worstRule 2359296 226540 2)

private theorem envelope_prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) :
    Prices envelopeRule (TriplingClockEightOnePriceBank.rank base) :=
  TriplingClockEightOnePriceBank.prices_raise (TriplingClockEightThirdPriceBank.prices_raise (TriplingClockTwelvePriceBank.prices_raise
    (TriplingClockNineZeroPriceBank.worst_prices hb) 2359296 226540 2) (fun _ => le_rfl)) (fun _ => le_rfl)

private def test (t : Tile) : Bool :=
  let b : Form := ((Tile.factor t)*(19+9216*(Tile.seed t)),(Tile.factor t)*9216*(Tile.stride t))
  let v : Form := (1+486*(Tile.seed t),486*(Tile.stride t))
  accepts envelopeRule (Tile.path t) b v (3*v.1,3*v.2)
private theorem all_pass : ∀ i,test (tile i)=true := by decide +kernel

private theorem row {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (price : Prices envelopeRule V) {B v : ℕ}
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
    (price : Prices envelopeRule V) {v B : ℕ} (odd : Odd v) (adm : B%9=1)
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
    (shape : 27*B=1+512*v) (below : TriplingAgreementBelowWith (TriplingClockEightOnePriceBank.rank base) P B) :
    P v ↔ P (3*v) := by
  apply cofactor hp (envelope_prices hb) odd adm shape below
    (fun _ pos cost => TriplingClockEightOneIntervalBank.initial_interval hp (TriplingClockEightOnePriceBank.prices hb) below pos cost)
  apply le_trans _ ((TriplingClockEightWeakPriceBank.extends_rank_old base B).trans ((TriplingClockEightThirdPriceBank.extends_rank base B).trans (extends_rank base B)))
  apply TriplingClockNineZeroPriceBank.marked_budget base
  have ov:=Nat.odd_iff.mp odd
  omega


open TriplingClockNineRepairedRoutes
open private envelope from Collatz.Community.Ledger.TriplingClockNineThirdRetained
private theorem adjacent_certified : Adj.Certified (expanded envelopeRule) := by decide +kernel
private theorem tripling_certified : Trip.Certified (expanded envelopeRule) := by decide +kernel

open private ceiling from Collatz.Community.Ledger.TriplingClockNineRepairedRoutes
private theorem new_envelope (base : ℕ→ℕ) : ∀ n,TriplingClockEightOnePriceBank.rank base n ≤ max (base n) (152*n) :=
  fun n => (upper base n).trans (max_le (envelope base n)
    ((Nat.mul_le_mul_right n (by decide : 5≤152)).trans (le_max_right ..)))
private theorem adjacent {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+512*v)
    (below : TriplingAgreementBelowWith (TriplingClockEightOnePriceBank.rank base) P (2^d*u)) : P (v+1) ↔ P v := by
  have prices := envelope_prices hb
  have envelope : ∀ n,TriplingClockEightOnePriceBank.rank base n ≤ max (base n) (152*n) :=
    new_envelope base
  have floor := (extendedTriplingWeight_ge (2^d*u)).trans
    ((hb.1 _).trans (TriplingClockEightOnePriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (cost : 38*n<TriplingClockEightOnePriceBank.rank base (2^d*u)) : P n ↔ P 1 :=
    TriplingClockEightOneIntervalBank.initial_interval hp (TriplingClockEightOnePriceBank.prices hb) below pos cost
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
  have cap := (TriplingClockNineWeakPriceBank.marked_budget base (parent_class row form deep)).trans ((TriplingClockNineZeroPriceBank.extends_rank base _).trans ((TriplingClockEightWeakPriceBank.extends_rank_old base _).trans ((TriplingClockEightThirdPriceBank.extends_rank base _).trans (extends_rank base _))))
  apply folded.trans
  apply Iff.symm
  apply TriplingClockNineSignedBridge.physical hp (by clear * -row;omega) form
    ((by decide : 256∣1099511627776).trans deep) cap below pay
  let k := v/4374
  have vk : v=1729+4374*k := by dsimp [k];rw [←row,Nat.mod_add_div]
  have paid := prices (18442,46656) k (by decide +kernel)
  rw [show envelopeRule.fee (18442,46656)=1 by decide,one_mul] at paid
  change TriplingClockEightOnePriceBank.rank base (18442+46656*k)≤18442+46656*k at paid
  simpa only [show (32*v-2)/3=18442+46656*k by clear * -vk;omega] using paid

private theorem tripling_of_center {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ} (odd : Odd v)
    (adm : (2*u)%9=1) (shape : 27*u=1+512*v)
    (below : TriplingAgreementBelowWith (TriplingClockEightOnePriceBank.rank base) P (2*u))
    (hard : 1073741824∣3*v+1 → (P (3*v)↔P 1)) : P (3*v) ↔ P v := by
  have prices := envelope_prices hb
  have envelope : ∀ n,TriplingClockEightOnePriceBank.rank base n ≤ max (base n) (152*n) :=
    new_envelope base
  have floor := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans (TriplingClockEightOnePriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (cost : 38*n<TriplingClockEightOnePriceBank.rank base (2*u)) : P n↔P 1 :=
    TriplingClockEightOneIntervalBank.initial_interval hp (TriplingClockEightOnePriceBank.prices hb) below pos cost
  have paid (deep : 1073741824∣3*v+1) : P v↔P 1 := by
    have four : 4∣3*v+1 := (by decide : 4∣1073741824).trans deep
    obtain ⟨z,h⟩ := four
    have t : shortcutStep v=2*z := by
      rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr odd)];omega
    have fold : P v ↔ P z := (hp v).trans (by rw [t]; exact labels hp (shortcutFork_halvings 1 z))
    exact fold.trans (pay z (by omega) ((show 38*z<2*u by omega).trans_le floor))
  apply Trip.of_certified hp (lift_prices hb prices envelope) tripling_certified odd adm shape below floor pay
  exact fun h => (hard h).trans (paid h).symm

private theorem paired : TriplingClockNineDepthFour.Checks TriplingClockEightOnePriceBank.rule := by decide +kernel
private theorem signed : TriplingClockNineSignedThird.Checks TriplingClockEightOnePriceBank.rule := by decide +kernel

open private coordinate pole_index poleRoute seven_paid from Collatz.Community.Ledger.TriplingClockNineDepthFour
open private paired_row from Collatz.Community.Ledger.TriplingClockNinePairReduction
open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction
open private even_price from Collatz.Community.Ledger.TriplingClockTenHalfParent
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open TriplingClockNineDepthFour (Checks)
private theorem local_paid {P : ℕ → Prop} {base V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (price : Prices r V) (cert : Checks r)
    (evenPrice : ∀ k n,n=1234+2592*k ∨ n=14806+31104*k → V n≤TriplingClockElevenPriceBank.rank base n)
    {u v : ℕ} (odd : Odd v) (adm : (16*u)%9=1) (shape : 2187*u=1+512*v)
    (raw : 16*u≤V (16*u))
    (pay : ∀ n,0<n → 38*n<V (16*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (16*u)) : P v ↔ P 1 := by
  obtain ⟨k,uk,vk⟩:=coordinate odd adm shape
  by_cases pole : (14806+31104*k)%4782969=4782952
  · have res:=pole_index pole
    let t:=k/19683
    have kt : k=14608+19683*t := by dsimp [t];omega
    have bu : value (2154107440,2902376448) t=16*u := by dsimp only [value];clear * -uk kt;omega
    have vu : value (575077267,774840978) t=v := by dsimp only [value];clear * -vk kt;omega
    have lab:=sound hp price below pay poleRoute (2154107440,2902376448) (1,0)
      (575077267,774840978) t (bu ▸ raw) cert.2
    rw [vu] at lab
    simpa only [value,Nat.zero_mul,Nat.add_zero] using lab.symm
  let g:=14806+31104*k
  let c:=1234+2592*k
  have buy (n : ℕ) (origin : n=c ∨ n=g) (two : n%4=2) (nz : n%64≠0) (bin : n%1099511627776≠1099511627768)
      (plus : n%4782969≠1) (minus : n%4782969≠4782952) (pos : 0<n) (ad : n%9=1)
      (cost : n<16*u) : P n ↔ P (9*n-1) := by
    apply below n pos ad
    exact ((evenPrice k n origin).trans (even_price hb (by omega) nz bin plus minus)).trans_lt (cost.trans_le raw)
  have cg := buy c (Or.inl rfl) (by dsimp [c];omega) (by dsimp [c];omega) (by dsimp [c];omega)
    (by dsimp [c];omega) (by dsimp [c];omega) (by dsimp [c];omega)
    (by dsimp [c];omega) (by dsimp [c];clear * -uk;omega)
  have gg := buy g (Or.inr rfl) (by dsimp [g];omega) (by dsimp [g];omega) (by dsimp [g];omega)
    (by dsimp [g];omega) pole (by dsimp [g];omega)
    (by dsimp [g];omega) (by dsimp [g];clear * -uk;omega)
  have pc:=pay c (by dsimp [c];omega)
    ((show 38*c<16*u by dsimp [c];clear * -uk;omega).trans_le raw)
  have a:=link hp (133253,279936) (18739,39366) 6 0 (by decide) k
  have b:=link hp (14806,31104) (11105,23328) 3 1 (by decide) k
  dsimp only [value] at a b
  have gq : 9*g-1=133253+279936*k := by dsimp [g];omega
  have cq : 9*c-1=11105+23328*k := by dsimp [c];omega
  rw [gq] at gg
  rw [cq] at cg
  exact vk ▸ a.symm.trans (gg.symm.trans (b.trans (cg.symm.trans pc)))


private theorem local_clock {P : ℕ → Prop} {base V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (price : Prices r V) (cert : Checks r)
    (evenPrice : ∀ k n,n=1234+2592*k ∨ n=14806+31104*k → V n≤TriplingClockElevenPriceBank.rank base n)
    (interval : ∀ {b n},TriplingAgreementBelowWith V P b → 0<n → 38*n<V b → (P n ↔ P 1))
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+512*v)
    (raw : 2^d*u≤V (2^d*u)) (heavy : mask (2^d*u) → 152*(2^d*u)≤V (2^d*u))
    (below : TriplingAgreementBelowWith V P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔
      ((D=3 → (P (3*v) ↔ P v)) ∧ ((D=4 ∨ D=5) → (P (v+1) ↔ P v))) := by
  have pos : 0<u := by by_contra! no;simp [Nat.eq_zero_of_le_zero no] at shape;omega
  have lower := labels hp (shortcutFork_halvings d u)
  have upper := triplingUpperHalving_upperLabel hp (h:=d) (d:=D) (g:=9) pos (by decide) phase shape
  have pair := iff_congr lower upper
  have t3 (d3 : D=3) : P u ↔ P (3*v) := by
    have e := TriplingOddZeroFold.odd_merger (b:=u) (v:=v) 1 odd
      (by change 27*u=1+512*v; simpa only [d3,show (3:ℕ)^3=27 by decide] using shape)
    simpa only [pow_one] using (labels hp e).trans (hp _).symm
  have t45 (r : D=4 ∨ D=5) : P u ↔ P (v+1) := by
    simpa only [Nat.add_comm 1 v] using labels hp (TriplingClockTenTwoForms.prefix_nine r shape)
  have t7 (d4 : d=4) (d7 : D=7) : P u ↔ P 1 := by
    subst d;subst D
    exact seven_paid hp shape raw (fun _ => interval below)
  constructor
  · intro agr
    have uv := pair.mp agr
    exact ⟨fun h => (t3 h).symm.trans uv,fun h => (t45 h).symm.trans uv⟩
  rintro ⟨three,four⟩
  by_cases mark : mask (2^d*u)
  · exact large hp interval (by positivity) (heavy mark) below
  apply pair.mpr
  by_cases is3 : D=3
  · exact (t3 is3).trans (three is3)
  by_cases is45 : D=4 ∨ D=5
  · exact (t45 is45).trans (four is45)
  by_cases special : d=4 ∧ D=7
  · obtain ⟨rfl,rfl⟩:=special
    exact (t7 rfl rfl).trans (local_paid hp hb price cert evenPrice odd adm shape raw (fun _ => interval below) below).symm
  have dmax : d≤7 := by
    by_contra! big
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 big).trans (dvd_mul_right _ _))))
  have high : 6≤D := by
    by_contra! low
    obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by clear * -phase is3 is45 low;omega
    change 9*u=1+512*v at shape
    exact mark (Or.inr (Or.inr (show (2^0*u)%4=1 by simp only [pow_zero,one_mul];clear * -shape;omega)))
  exact paired_row hp price cert.1 (by omega) dmax odd high (by omega) phase adm shape raw
    (fun _ => interval below) below


private theorem two_price {base : ℕ → ℕ} (k n : ℕ) (atSite : n=1234+2592*k ∨ n=14806+31104*k) :
    TriplingClockEightOnePriceBank.rank base n≤TriplingClockElevenPriceBank.rank base n := by
  have newOff : n%9216≠550 := by rcases atSite with h|h <;> omega
  have two : n%4=2 := by rcases atSite with h|h <;> omega
  rw [off base newOff,TriplingClockEightThirdPriceBank.off base (by omega),TriplingClockEightWeakPriceBank.rank_eq_of_off base (by omega),TriplingClockNineZeroPriceBank.rank_eq_of_off base (by omega),TriplingClockNineWeakPriceBank.rank_eq_of_off base (by omega),
    TriplingClockTenPolePriceBank.rank_eq_of_even base (Nat.even_iff.mpr (by omega))]

/-- Every clock-nine parent, at every depth and either physical exponent. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+512*v) (below : TriplingAgreementBelowWith (TriplingClockEightOnePriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockEightOnePriceBank.bounds hb _).1)
  apply (local_clock hp hb (TriplingClockEightOnePriceBank.prices hb) paired two_price
    (TriplingClockEightOneIntervalBank.initial_interval hp (TriplingClockEightOnePriceBank.prices hb)) odd adm phase shape raw
    (fun h => (((masked_budget base _ h).trans (TriplingClockTenPolePriceBank.extends_rank base _)).trans
      (TriplingClockNineWeakPriceBank.extends_rank base _)).trans ((TriplingClockNineZeroPriceBank.extends_rank base _).trans ((TriplingClockEightWeakPriceBank.extends_rank_old base _).trans ((TriplingClockEightThirdPriceBank.extends_rank base _).trans (extends_rank base _))))) below).mpr
  refine ⟨?_,fun r => adjacent hp hb odd adm phase r shape below⟩
  intro d3
  by_cases zero : d=0
  · subst d;subst D
    exact (comparison hp hb odd (by simpa using adm)
      shape (by simpa using below)).symm
  obtain ⟨rfl,rfl⟩ : d=1 ∧ D=3 := by clear * -phase d3 zero;omega
  apply tripling_of_center hp hb odd adm shape below
  intro deep
  apply TriplingClockNineSignedThird.paid3v_via hp (TriplingClockEightOnePriceBank.prices hb) signed _ adm shape deep raw
      (fun _ p h => TriplingClockEightOneIntervalBank.initial_interval hp (TriplingClockEightOnePriceBank.prices hb) below p h) below
  exact TriplingClockNineSignedThird.middle_of_weak hb
      (fun n h => ((((off base (n:=n) (by clear * -h;omega)).trans (TriplingClockEightThirdPriceBank.off base (by clear * -h;omega))).trans (TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -h;omega))).trans (TriplingClockNineZeroPriceBank.rank_eq_of_off base (by clear * -h;omega))).le)

#print axioms agreement
end CollatzConjecture.TriplingClockNineOneRetained
