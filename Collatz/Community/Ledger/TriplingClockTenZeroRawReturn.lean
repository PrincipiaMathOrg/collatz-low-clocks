import Collatz.Community.Ledger.TriplingClockTenThirdPhaseSelector
import Collatz.Community.Ledger.TriplingClockTenSecondForm

/-! The original lower-first ternary return at the clock-ten zero-depth
parent, and the two uncharged comparisons on its centered even coordinate. -/
namespace CollatzConjecture.TriplingClockTenZeroRawReturn
open TriplingAffineRoute
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private avoid from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
set_option maxHeartbeats 2000000
private abbrev rank := TriplingClockElevenPriceBank.rank
private abbrev rule := TriplingClockElevenPriceBank.rule

private theorem paid_v {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ} (odd : Odd v) (shape : 27*u=1+1024*v)
    (below : TriplingAgreementBelowWith (rank base) P u) : P v ↔ P 1 := by
  have ov := Nat.odd_iff.mp odd
  let k:=v/54
  have form : v=41+54*k := by dsimp [k];omega
  clear_value k
  have anc := link hp (27,36) (41,54) 1 0 (by decide) k
  dsimp only [value] at anc
  have raw := (extendedTriplingWeight_ge u).trans ((hb.1 u).trans (TriplingClockElevenPriceBank.bounds hb u).1)
  rw [←form] at anc
  exact anc.symm.trans (TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
    (by clear * -k;omega) ((show 38*(27+36*k)<u by clear * -form shape;omega).trans_le raw))

/-- The affine gate from the lower-first ternary return closes the entire
positive ternary charge at c, already from eleven fixed ternary digits. -/
theorem charged {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v c : ℕ} (odd : Odd v) (shape : 27*u=1+1024*v)
    (center : 3*c=4*v+1) (tr : c%177147=1) (below : TriplingAgreementBelowWith (rank base) P u) :
    P u ↔ P (9*u-1) := by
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
  have raw := (extendedTriplingWeight_ge u).trans ((hb.1 u).trans (TriplingClockElevenPriceBank.bounds hb u).1)
  have wg := TriplingClockElevenPriceBank.prices hb (10,2654208) t (by decide +kernel)
  rw [show rule.fee (10,2654208)=1 by decide,one_mul] at wg
  change rank base (10+2654208*t)≤10+2654208*t at wg
  have ask := below (10+2654208*t) (by clear * -t;omega) (by clear * -t;omega) (wg.trans_lt ((show 10+2654208*t<u by clear * -fu;omega).trans_le raw))
  have donor := link hp (10,2654208) (1,104976) 11 0 (by decide) t
  have upper := link hp (89,23887872) (17,4251528) 12 0 (by decide) t
  have start := link hp (19,5038848) (17,4251528) 5 0 (by decide) t
  dsimp only [value] at donor upper start
  rw [show 9*(10+2654208*t)-1=89+23887872*t by clear * -t;omega] at ask
  rw [←fu] at start
  have pay := TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
    (show 0<1+104976*t by clear * -t;omega) ((show 38*(1+104976*t)<u by clear * -fu tp;omega).trans_le raw)
  have left := start.trans (upper.symm.trans (ask.symm.trans (donor.trans pay)))
  have right := triplingUpperHalving_upperLabel hp (h:=0) (d:=3) (show 0<u by clear * -fu;omega) (by decide : 2≤10) (Or.inr rfl) shape
  simp only [pow_zero,one_mul] at right
  exact left.trans ((paid_v hp hb odd shape below).symm.trans right.symm)
private theorem triple_price {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) {g : ℕ}
    (bi : g%16=4 ∨ g%16=7) (te : g%27=1) (off : g%177147≠1) : rank base g≤g := by
  have b (n r : ℕ) (dvd : 16∣n) (d4 : r%16≠4) (d7 : r%16≠7) : g%n≠r :=
    avoid dvd (by clear * -bi d4 d7;omega)
  have f : g%4≠1 := by clear * -bi;omega
  have plus : g%4782969≠1 := avoid (by decide : 177147∣4782969) (by simpa using off)
  have neg : g%4782969≠4782952 := avoid (by decide : 27∣4782969) (by rw [te];decide)
  have small : extendedTriplingWeight g=g := by
    simp only [extendedTriplingWeight,ite_eq_right (b 8192 2031 (by decide) (by decide) (by decide)),
      ite_eq_right (b 16 1 (by decide) (by decide) (by decide)),ite_eq_right plus,ite_eq_right neg,
      ite_eq_right (b 1099511627776 0 (by decide) (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627775 (by decide) (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627768 (by decide) (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627759 (by decide) (by decide) (by decide)),one_mul]
  have old := hb.2.2 g small (Or.inl f) (b _ _ (by decide) (by decide) (by decide))
  have mask : ¬TriplingAffinePriceBank.mask g := by
    simp only [TriplingAffinePriceBank.mask,not_or];exact ⟨b _ _ (by decide) (by decide) (by decide),b _ _ (by decide) (by decide) (by decide),f⟩
  have spr : ¬(g%TriplingAffinePriceBank.sparseMod=TriplingAffinePriceBank.sparseResidue ∨ g%512=384) := by
    simp only [not_or];exact ⟨b _ _ (by decide) (by decide) (by decide),b _ _ (by decide) (by decide) (by decide)⟩
  simpa only [rank,TriplingClockElevenPriceBank.rank,TriplingClockTwelvePriceBank.rank,TriplingClockTwelvePriceBank.raiseRank,
    TriplingAffinePriceBank.rank,ite_eq_right (b 36864 4627 (by decide) (by decide) (by decide)),
    ite_eq_right (b 73728 59923 (by decide) (by decide) (by decide)),ite_eq_right (b 512 192 (by decide) (by decide) (by decide)),
    ite_eq_right spr,ite_eq_right mask] using old

private theorem coordinate {u v : ℕ} (odd : Odd v) (adm : u%9=1) (shape : 27*u=1+1024*v) :
    ∃ k, v=365+486*k ∧ u=13843+18432*k := by
  have um : u=1+9*(u/9) := by rw [←adm,Nat.mod_add_div]
  have mt : 1024*v ≡ 1024*122 [MOD 243] := by
    change (1024*v)%243=(1024*122)%243
    rw [show 1024*v=26+243*(u/9) by linarith only [um,shape],Nat.add_mul_mod_self_left]
  have vmod : v%243=122 := mt.cancel_left_of_coprime (by decide)
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 243)).mp
    ⟨(show v≡365 [MOD 2] from Nat.odd_iff.mp odd),(show v≡365 [MOD 243] from vmod)⟩
  change v%486=365 at both
  let k:=v/486
  have vk : v=365+486*k := by dsimp [k];rw [←both,Nat.mod_add_div]
  clear_value k
  exact ⟨k,vk,by linarith only [shape,vk]⟩

private theorem fourth_grade {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v x : ℕ} (k : ℕ) (vk : v=365+486*k) (uk : u=13843+18432*k)
    (xk : x=548+729*k) (even4 : x%4=0) (off : (487+648*k)%177147≠1)
    (vp : P v↔P 1) (below : TriplingAgreementBelowWith (rank base) P u) : P (4*x-1) ↔ P 1 := by
  let q:=122+162*k
  let c:=487+648*k
  have cb : c%16=7 := by dsimp [c];clear * -even4 xk;omega
  have qb : (2*q)%16=4 := by dsimp [q];clear * -even4 xk;omega
  have ct : c%27=1 := by dsimp [c];clear * -k;omega
  have qt : (2*q)%27=1 := by dsimp [q];clear * -k;omega
  have cq : c=4*q-1 := by dsimp [c,q];omega
  have offq : (2*q)%177147≠1 := by
    intro hit
    let j:=(2*q)/177147
    have e : 2*q=1+177147*j := by dsimp [j];rw [←hit,Nat.mod_add_div]
    clear_value j
    apply off
    change c%177147=1
    rw [show c=1+177147*(2*j) by clear * -cq e;omega,Nat.add_mul_mod_self_left]
  have raw := (extendedTriplingWeight_ge u).trans ((hb.1 u).trans (TriplingClockElevenPriceBank.bounds hb u).1)
  have qp : 0<q := by dsimp [q];omega
  have pq := TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below qp
    ((show 38*q<u by dsimp [q];clear * -uk;omega).trans_le raw)
  have buyq := below (2*q) (by positivity) (by clear * -qt;omega)
    ((triple_price hb (Or.inl qb) qt offq).trans_lt ((show 2*q<u by dsimp [q];clear * -uk;omega).trans_le raw))
  have two : P (2*q) ↔ P q := labels hp (shortcutFork_halvings 1 q)
  have hit : shortcutStep (9*(2*q)-1)=27*q-1 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];clear * -qp;omega)];clear * -qp;omega
  have far := (hit ▸ (hp (9*(2*q)-1)).symm).trans (buyq.symm.trans (two.trans pq))
  have low : P (3*q-1) ↔ P 1 := by rw [show 3*q-1=v by dsimp [q];clear * -vk;omega];exact vp
  have mid : P (9*q-1) ↔ P 1 := by
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=3*q) (by positivity) with l|r
    · simpa only [show 3*(3*q)=9*q by ring] using l.symm.trans low
    · rw [show 9*(3*q)=27*q by ring,show 3*(3*q)=9*q by ring] at r;exact r.symm.trans far
  have ch : P c ↔ P (9*q-1) := cq ▸ labels hp (adaptive_odd_shift 2 q qp)
  have cg := below c (by dsimp [c];omega) (by clear * -ct;omega)
    ((triple_price hb (Or.inr cb) ct off).trans_lt ((show c<u by dsimp [c];clear * -uk;omega).trans_le raw))
  have two' : P (2*(4*x-1)) ↔ P (4*x-1) := labels hp (shortcutFork_halvings 1 (4*x-1))
  rw [←show 9*c-1=2*(4*x-1) by dsimp [c];clear * -xk;omega] at two'
  exact two'.symm.trans (cg.symm.trans (ch.trans mid))
private theorem price_three {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) {g : ℕ}
    (bi : g%16=3) (te : g%27=1) (plus : g%4782969≠1) : rank base g≤5*g := by
  have b (n r : ℕ) (dvd : 16∣n) (d4 : r%16≠3) : g%n≠r :=
    avoid dvd (by clear * -bi d4;omega)
  have f : g%4≠1 := by clear * -bi;omega
  have neg : g%4782969≠4782952 := avoid (by decide : 27∣4782969) (by rw [te];decide)
  have small : extendedTriplingWeight g=g := by
    simp only [extendedTriplingWeight,ite_eq_right (b 8192 2031 (by decide) (by decide)),
      ite_eq_right (b 16 1 (by decide) (by decide)),ite_eq_right plus,ite_eq_right neg,
      ite_eq_right (b 1099511627776 0 (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627775 (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627768 (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627759 (by decide) (by decide)),one_mul]
  have old := hb.2.2 g small (Or.inl f) (b _ _ (by decide) (by decide))
  have mask : ¬TriplingAffinePriceBank.mask g := by
    simp only [TriplingAffinePriceBank.mask,not_or];exact ⟨b _ _ (by decide) (by decide),b _ _ (by decide) (by decide),f⟩
  have p₄ : TriplingAffinePriceBank.rank base g≤4*g := by
    unfold TriplingAffinePriceBank.rank
    rw [ite_eq_right mask]
    split <;> omega
  have p₃ : TriplingClockTwelvePriceBank.rank base g≤4*g := by
    unfold TriplingClockTwelvePriceBank.rank TriplingClockTwelvePriceBank.raiseRank
    rw [ite_eq_right (b 512 192 (by decide) (by decide))]
    split <;> omega
  unfold rank TriplingClockElevenPriceBank.rank TriplingClockTwelvePriceBank.raiseRank
  split <;> omega

open private coordinates from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private ordinary from Collatz.Community.Ledger.TriplingAffineClockEleven

private theorem shelf_lower {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u x : ℕ} (k : ℕ) (uk : u=13843+18432*k)
    (xk : x=548+729*k) (dyn : x%8=0) (off : (487+648*k)%177147≠1)
    (below : TriplingAgreementBelowWith (rank base) P u) : P (x-1) ↔ P 1 := by
  let g:=1459+1944*k
  have cb : g%16=3 := by dsimp [g];clear * -dyn xk;omega
  have ct : g%27=1 := by dsimp [g];clear * -k;omega
  have nt : g%4782969≠1 := by
    intro h
    let j:=g/4782969
    have f : g=1+4782969*j := by dsimp [j];rw [←h,Nat.mod_add_div]
    clear_value j
    apply off
    rw [show 487+648*k=1+177147*(9*j) by dsimp [g] at f;linarith only [f],Nat.add_mul_mod_self_left]
  have raw := (extendedTriplingWeight_ge u).trans ((hb.1 u).trans (TriplingClockElevenPriceBank.bounds hb u).1)
  have gate:=below g (by dsimp [g];omega) (by clear * -ct;omega)
    ((price_three hb cb ct nt).trans_lt ((show 5*g<u by dsimp [g];clear * -uk;omega).trans_le raw))
  let a:=3+4*k
  have ap : 0<a := by dsimp [a];omega
  have sh := labels hp (adaptive_odd_shift 6 a ap)
  change P (64*a-1) ↔ P (729*a-1) at sh
  have paid := TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
    (show 0<64*a-1 by clear * -ap;omega) ((show 38*(64*a-1)<u by dsimp [a];clear * -uk;omega).trans_le raw)
  have tr : x%729=548 := by rw [xk,Nat.add_mul_mod_self_left]
  obtain ⟨j,fac⟩:=coordinates (q:=x) (M:=8) (N:=729) (r:=3464) (by decide) (by decide) dyn tr
  change x=3464+5832*j at fac
  have source := ordinary hp "HOHHODDDDID" 13850 23328 83114 139968 (by decide) j
  have sink := ordinary hp "OOHHI" 9235 15552 3463 5832 (by decide) j
  have gg : g=9235+15552*j := by dsimp [g];linarith only [xk,fac]
  rw [gg,show 9*(9235+15552*j)-1=83114+139968*j by omega] at gate
  have known : P (13850+23328*j) ↔ P 1 := by
    rw [←show 729*a-1=13850+23328*j by dsimp [a];clear * -xk fac;omega]
    exact sh.symm.trans paid
  rw [show x-1=3463+5832*j by clear * -fac;omega]
  exact sink.symm.trans (gate.trans (source.symm.trans known))
/-- All upper cofactors on the eight-divisible displacement or the adjacent free phase
satisfy the original parent comparison, including every compatible baseline. -/
theorem high_center {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v x : ℕ} (odd : Odd v) (adm : u%9=1)
    (shape : 27*u=1+1024*v) (center : 2*x=3*v+1) (selected : 8∣x ∨ x%16=4)
    (below : TriplingAgreementBelowWith (rank base) P u) : P u ↔ P (9*u-1) := by
  obtain ⟨k,vk,uk⟩ := coordinate odd adm shape
  have xk : x=548+729*k := by linarith only [vk,center]
  let c:=487+648*k
  have ck : 3*c=4*v+1 := by dsimp [c];linarith only [vk]
  by_cases ch : c%177147=1
  · exact charged hp hb odd shape ck ch below
  have raw := (extendedTriplingWeight_ge u).trans ((hb.1 u).trans (TriplingClockElevenPriceBank.bounds hb u).1)
  have pv := paid_v hp hb odd shape below
  have ev4 : x%4=0 := by
    rcases selected with high|r
    · exact Nat.mod_eq_zero_of_dvd ((by decide : 4∣8).trans high)
    · clear * -r;omega
  have target : P (18*v+1) ↔ P 1 := by
    have lo : P (x-1) ↔ P 1 := by
      rcases selected with high|f
      · exact shelf_lower hp hb k uk xk (Nat.mod_eq_zero_of_dvd high) ch below
      let w:=x/4
      have fac : x=4*w := by dsimp [w];clear * -ev4;omega
      have wp : 0<w := by clear * -fac f;omega
      have p := TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
        (show 0<2*w-1 by clear * -wp;omega) ((show 38*(2*w-1)<u by clear * -uk xk fac;omega).trans_le raw)
      have l : P (2*w-1) ↔ P (3*w-1) := labels hp (adaptive_odd_shift 1 w wp)
      have r : P (4*w-1) ↔ P (9*w-1) := labels hp (adaptive_odd_shift 2 w wp)
      have e := adaptive_free_phase hp (show (3*w)%4=3 by clear * -f fac;omega)
      rw [show 3*(3*w)=9*w by ring] at e
      rw [fac]
      exact r.trans (e.symm.trans (l.symm.trans p))
    have high4 := fourth_grade hp hb k vk uk xk ev4 ch pv below
    have xp : 0<x := by clear * -xk;omega
    have shift : P (4*x-1) ↔ P (9*x-1) := labels hp (adaptive_odd_shift 2 x xp)
    have p3x : P (3*x-1) ↔ P 1 := by
      rcases TriplingLowerFirstHeightOneSandwich.neighbors hp xp with e|e
      · exact e.symm.trans lo
      · exact e.symm.trans (shift.symm.trans high4)
    have p3 : P (3*v) ↔ P 1 := by
      apply (hp _).trans
      rw [show shortcutStep (3*v)=3*x-1 by rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr ((by decide : Odd (3:ℕ)).mul odd))];clear * -center;omega]
      exact p3x
    let z:=x/4-1
    have xz : x=4+4*z := by dsimp [z];clear * -ev4 xp;omega
    have pair := link hp (21,24) (3,4) 3 2 (by decide) z
    dsimp only [value] at pair
    have p9 : P (9*v) ↔ P 1 := by
      rw [show 9*v=21+24*z by clear * -center xz;omega]
      exact pair.trans (by rwa [←show x-1=3+4*z by clear * -xz;omega])
    rcases TriplingClockTenThirdPhaseSelector.alternative hp hb odd shape (le_refl u) below with e|e
    · exact e.trans p9
    · exact e.trans p3
  have original := TriplingClockTenTwoForms.clock_ten_iff hp hb (d:=0) (D:=3) odd (by simpa using adm)
    (Or.inr rfl) shape (by simpa using below)
  simpa only [pow_zero,one_mul] using original.mpr ⟨fun _ => pv.trans target.symm,by omega⟩

#print axioms charged
#print axioms high_center
end CollatzConjecture.TriplingClockTenZeroRawReturn
