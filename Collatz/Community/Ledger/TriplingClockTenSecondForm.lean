import Collatz.Community.Ledger.TriplingClockTenEvenProfiles

/-! The two lower-budget clock-ten profiles with exponents four and five.
The first uses the alternative upper native grade. In the second,
27q−8 provides an affordable gate below the deep dyadic tail. -/
namespace CollatzConjecture.TriplingClockTenSecondForm
open TriplingAffineRoute
open private ordinary from Collatz.Community.Ledger.TriplingAffineClockEleven
open private free from Collatz.Community.Ledger.TriplingClockTenEvenReceiver
open private regular_price coordinates avoid walk_from from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
private abbrev rank := TriplingClockElevenPriceBank.rank
private abbrev rule := TriplingClockElevenPriceBank.rule

/-- A single admitted comparison sends the alternative upper native label
back to the centered cofactor on the entire progression. -/
theorem relay {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (k : ℕ)
    (gate : P (1990+6912*k) ↔ P (9*(1990+6912*k)-1)) :
    P (27*(140+486*k)-1) ↔ P (140+486*k) := by
  have l := ordinary hp "IIDDDDI" 3779 13122 17909 62208 (by decide) k
  have r := ordinary hp "HOOHHHH" 1990 6912 140 486 (by decide) k
  rw [show 9*(1990+6912*k)-1=17909+62208*k by omega] at gate
  rw [show 27*(140+486*k)-1=3779+13122*k by omega]
  exact l.trans (gate.symm.trans r)

private theorem cheap4 {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B q : ℕ} (tr : q%243=140) (ev : Even q)
    (room : 15*q≤rank base B) (paid : P q ↔ P 1) (below : TriplingAgreementBelowWith (rank base) P B) :
    P (27*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=2) (N:=243) (r:=140) (by decide) (by decide) (Nat.even_iff.mp ev) tr
  change q=140+486*k at fac
  subst q
  have pr := TriplingClockElevenPriceBank.prices hb (1990,6912) k (by decide +kernel)
  rw [show rule.fee (1990,6912)=1 by decide,one_mul] at pr
  change rank base (1990+6912*k)≤1990+6912*k at pr
  exact (relay hp k (below _ (by omega) (by omega) (pr.trans_lt (by clear * -room;omega)))).trans paid

private theorem signed_price {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    {q : ℕ} (dy : q%32=0) (tr : q%729=653) (short : q%16777216≠0) :
    rank base (27*q-8)≤27*q-8 := by
  let g:=27*q-8
  change rank base g≤g
  have bi : g%16=8 := by dsimp [g];clear * -dy tr;omega
  have te : g%81=46 := by dsimp [g];clear * -tr;omega
  have b (n r : ℕ) (dvd : 16∣n) (diff : r%16≠8) : g%n≠r := avoid dvd (by clear * -bi diff;omega)
  have t (r : ℕ) (diff : r%81≠46) : g%4782969≠r := avoid (by decide : 81∣4782969) (by clear * -te diff;omega)
  have neg : g%1099511627776≠1099511627768 := by
    intro hit
    have m : g ≡ 1099511627768 [MOD 16777216] :=
      (show g ≡ 1099511627768 [MOD 1099511627776] from hit).of_dvd (by decide)
    have e : g+8=27*q := by dsimp [g];clear * -tr;omega
    have mg : 27*q ≡ 27*0 [MOD 16777216] := by
      rw [←e]
      exact Nat.ModEq.add_right 8 m
    exact short (mg.cancel_left_of_coprime (by decide))
  have four : g%4≠1 := by clear * -bi;omega
  have li : extendedTriplingWeight g=g := by
    simp only [extendedTriplingWeight,ite_eq_right (b 8192 2031 (by decide) (by decide)),
      ite_eq_right (b 16 1 (by decide) (by decide)),ite_eq_right (t 1 (by decide)),ite_eq_right (t 4782952 (by decide)),
      ite_eq_right (b 1099511627776 0 (by decide) (by decide)),ite_eq_right (b 1099511627776 1099511627775 (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627759 (by decide) (by decide)),ite_eq_right neg,one_mul]
  have cheap := hb.2.2 g li (Or.inl four) (b _ _ (by decide) (by decide))
  have off : ¬TriplingAffinePriceBank.mask g := by
    simp only [TriplingAffinePriceBank.mask,not_or]
    exact ⟨b _ _ (by decide) (by decide), b _ _ (by decide) (by decide),four⟩
  have sparse : ¬(g%TriplingAffinePriceBank.sparseMod=TriplingAffinePriceBank.sparseResidue ∨ g%512=384) := by
    simp only [not_or];exact ⟨b _ _ (by decide) (by decide),b _ _ (by decide) (by decide)⟩
  simpa only [rank,TriplingClockElevenPriceBank.rank,TriplingClockTwelvePriceBank.rank,
    TriplingClockTwelvePriceBank.raiseRank,TriplingAffinePriceBank.rank,
    ite_eq_right (b 36864 4627 (by decide) (by decide)),ite_eq_right (b 73728 59923 (by decide) (by decide)),
    ite_eq_right (b 512 192 (by decide) (by decide)),ite_eq_right off,ite_eq_right sparse] using cheap

private def gates (x : Form) : Bool := decide (x=(184996,497664) ∨ x=(234136,629856))
private theorem middle5 {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B q : ℕ} (dy : q%32=0) (tr : q%729=653)
    (short : q%16777216≠0) (room : 50*q≤rank base B) (lower : P (q-1) ↔ P 1)
    (below : TriplingAgreementBelowWith (rank base) P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=32) (N:=729) (r:=8672) (by decide) (by decide) dy tr
  change q=8672+23328*k at fac
  have p₂ := signed_price hb dy tr short
  subst q
  have gate : ∀ c,0<value c k → value c k%9=1 → gates c=true → (P (value c k) ↔ P (9*value c k-1)) := by
    intro c pos adm allowed
    apply below _ pos adm
    rcases of_decide_eq_true allowed with rfl|rfl
    · have g := TriplingClockElevenPriceBank.prices hb (184996,497664) k (by decide +kernel)
      rw [show rule.fee (184996,497664)=1 by decide,one_mul] at g
      apply g.trans_lt; dsimp only [value]; clear * -room;omega
    · dsimp only [value]
      rw [show 27*(8672+23328*k)-8=234136+629856*k by omega] at p₂
      exact p₂.trans_lt (by clear * -room;omega)
  have hit := walk_label hp gate (decode "IIDIDDGOOHHHOOOOHODDIIIRHHH") (78047,209952) (29267,78732) (by decide +kernel)
  dsimp only [value] at hit
  have down := labels hp (adaptive_odd_shift 3 (1084+2916*k) (by omega))
  change P (8*(1084+2916*k)-1) ↔ P (27*(1084+2916*k)-1) at down
  rw [show 8*(1084+2916*k)-1=8672+23328*k-1 by omega,
    show 27*(1084+2916*k)-1=29267+78732*k by omega] at down
  rw [show 9*(8672+23328*k)-1=78047+209952*k by omega]
  exact hit.trans (down.symm.trans lower)
private theorem exceptional5 {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {q B : ℕ}
    (dy : q%549755813888=549755813884) (tri : q%729=653) (room : 50*q≤rank base B)
    (below : TriplingAgreementBelowWith (rank base) P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=549755813888) (N:=729) (r:=262233523224572) (by decide) (by decide)
    (show q ≡ 262233523224572 [MOD 549755813888] from dy) (show q ≡ 262233523224572 [MOD 729] from tri)
  change q=262233523224572+400771988324352*k at fac
  subst q
  have hit := walk_from hp hb 262233523224572 400771988324352 50 315035549171707 481469424205824 "IDDIDGOHOOOHHOHHHOHOHHHHH" k (by decide +kernel) (by decide) room below
  exact hit.trans (TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
    (show 0<315035549171707+481469424205824*k by omega) (show 38*(315035549171707+481469424205824*k)<rank base B by clear * -room; omega))

private theorem deep5 {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {q B : ℕ}
    (dy : q%16777216=0) (tri : q%729=653) (room : 50*q≤rank base B)
    (below : TriplingAgreementBelowWith (rank base) P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=16777216) (N:=729) (r:=4764729344) (by decide) (by decide)
    (show q ≡ 4764729344 [MOD 16777216] from dy) (show q ≡ 4764729344 [MOD 729] from tri)
  change q=4764729344+12230590464*k at fac
  subst q
  have hit := walk_from hp hb 4764729344 12230590464 50 4293098495 11019960576 "IIDIDDGOOHHIDIIIGHOOOOOOHOOHHOOHHOHHOHHHHHHIII" k (by decide +kernel) (by decide) room below
  exact hit.trans (TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
    (show 0<4293098495+11019960576*k by omega) (show 38*(4293098495+11019960576*k)<rank base B by clear * -room; omega))

private theorem lower_price {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B q : ℕ} (tr : q%27=5) (ev : Even q)
    (sector : (q%243=140 ∧ 15*q≤rank base B) ∨ (q%729=653 ∧ 50*q≤rank base B))
    (lower : P (q-1) ↔ P 1) (paid : P q ↔ P 1) (below : TriplingAgreementBelowWith (rank base) P B) :
    P (3*q-1) ↔ P (9*q-1) := by
  have qp : 0<q := by clear * -tr;omega
  rcases sector with ⟨t,room⟩|⟨t,room⟩
  · apply TriplingClockTenEvenReceiver.of_hard_target hp qp lower
    intro h w fac odd phase
    have edge := free hp fac odd phase 9 (by decide)
    rw [show 3*(9*q)=27*q by ring] at edge
    exact edge.trans (cheap4 hp hb t ev room paid below)
  have solve (h : P (9*q-1) ↔ P 1) := TriplingClockTenEvenReceiver.of_hard_target hp qp lower (fun _ _ _ _ _ => h)
  by_cases deep : q%16777216=0
  · exact solve (deep5 hp hb deep t room below)
  by_cases mid : q%32=0
  · exact solve (middle5 hp hb mid t deep room lower below)
  by_cases bin : (2*q)%1099511627776=1099511627768
  · have dy : q%549755813888=549755813884 := by
      have hm := Nat.mul_mod_mul_left 2 q 549755813888
      change (2*q)%1099511627776 = 2*(q%549755813888) at hm
      clear * -hm bin;omega
    exact solve (exceptional5 hp hb dy t room below)
  have ter : (2*q)%4782969≠4782952 := by
    have z : (2*q)%729=577 := by rw [Nat.mul_mod,t]
    exact avoid (by decide : 729∣4782969) (by rw [z];decide)
  exact TriplingClockTenEvenReceiver.of_gate hp tr paid lower
    ((regular_price hb tr mid bin ter).trans_lt (show 2*q<rank base B by clear * -room qp;omega)) below


private theorem low_agreement {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ}
    (profiles : (d=1 ∧ D=4) ∨ (d=2 ∧ D=5)) (odd : Odd v) (adm : (2^d*u)%9=1)
    (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have phase : D=d+2 ∨ D=d+3 := by rcases profiles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have region : D=4 ∨ D=5 := by rcases profiles with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  let q := (v+1)/3
  obtain ⟨tr,ev,vq,_,lower,paid,_⟩ := TriplingClockTenEvenReceiver.physical_inputs hp hb odd region phase shape below
  change q%27=5 at tr
  change v=3*q-1 at vq
  have qp : 0<q := by clear * -tr;omega
  have foot := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockElevenPriceBank.bounds hb _).1)
  have sector : (q%243=140 ∧ 15*q≤rank base (2^d*u)) ∨ (q%729=653 ∧ 50*q≤rank base (2^d*u)) := by
    rcases profiles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left
      change 81*u=1+1024*v at shape
      change (2*u)%9=1 at adm
      have um : u ≡ 5 [MOD 9] := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 9 2)
        (show 2*u ≡ 2*5 [MOD 9] from adm)
      have qr : 1024*q=27*u+341 := by clear * -shape vq qp; omega
      have mt : 1024*q ≡ 1024*140 [MOD 243] := by
        rw [qr]
        exact Nat.ModEq.add_right 341 (Nat.ModEq.mul_left' 27 um)
      have residue : q%243=140 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 243 1024) mt
      have big : 140≤q := residue ▸ Nat.mod_le q 243
      refine ⟨residue, ?_⟩
      exact (show 15*q≤2*u by clear * -qr big;omega).trans foot
    · right
      change 243*u=1+1024*v at shape
      change (4*u)%9=1 at adm
      have um : u ≡ 7 [MOD 9] := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 9 4)
        (show 4*u ≡ 4*7 [MOD 9] from adm)
      have qr : 1024*q=81*u+341 := by clear * -shape vq qp; omega
      have mt : 1024*q ≡ 1024*653 [MOD 729] := by
        rw [qr]
        exact Nat.ModEq.add_right 341 (Nat.ModEq.mul_left' 81 um)
      have residue : q%729=653 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 729 1024) mt
      have big : 653≤q := residue ▸ Nat.mod_le q 729
      refine ⟨residue, ?_⟩
      exact (show 50*q≤4*u by clear * -qr big;omega).trans foot
  have eqn := lower_price hp hb tr ev sector lower paid below
  have step : shortcutStep (2*v+1)=9*q-1 := by
    rw [shortcutStep,ite_eq_right (show ¬ Even (2*v+1) by rw [Nat.even_iff];omega)]
    clear * -vq qp; omega
  apply (TriplingClockTenTwoForms.clock_ten_iff hp hb odd adm phase shape below).mpr
  refine ⟨by omega,fun _ => ?_⟩
  have vl : P v ↔ P (9*q-1) := by simpa only [←vq] using eqn
  exact vl.trans (step ▸ (hp (2*v+1)).symm)

/-- All four physical clock-ten profiles with phase exponent four or five
agree at the unchanged rank for every shortcut-invariant predicate. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (region : D=4 ∨ D=5)
    (phase : D=d+2 ∨ D=d+3) (odd : Odd v) (adm : (2^d*u)%9=1) (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases high : (d=2 ∧ D=4) ∨ (d=3 ∧ D=5)
  · exact TriplingClockTenEvenProfiles.agreement hp hb high odd adm shape below
  exact low_agreement hp hb (by clear * -region phase high;omega) odd adm shape below

open private reachesStep from Collatz.Community.Ledger.TriplingDyadicRankReduction

/-- At clock ten the only remaining callback has phase exponent three.
Its two physical depths retain their own parent comparison hypotheses. -/
theorem collatz_of_one_form_and_lower {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (three : ∀ {d u v : ℕ}, (3=d+2 ∨ 3=d+3) → Odd v → (2^d*u)%9=1 → 27*u=1+1024*v →
      TriplingAgreementBelowWith (rank base) ReachesOne (2^d*u) → (ReachesOne v ↔ ReachesOne (18*v+1)))
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤9 → (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (rank base) ReachesOne b → (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingClockTenTwoForms.collatz_of_two_forms_and_lower hb three _ low n pos
  intro d D u v region phase odd adm shape below
  have h := agreement reachesStep hb region phase odd adm shape below
  exact ((TriplingClockTenTwoForms.clock_ten_iff reachesStep hb odd adm phase shape below).mp h).2 region

#print axioms relay
#print axioms agreement
#print axioms collatz_of_one_form_and_lower
end CollatzConjecture.TriplingClockTenSecondForm
