import Collatz.Community.Ledger.TriplingClockTenEvenReceiver

namespace CollatzConjecture.TriplingClockTenEvenProfiles
open TriplingAffineRoute
open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private abbrev rank := TriplingClockElevenPriceBank.rank
private abbrev rule := TriplingClockElevenPriceBank.rule

private theorem avoid {a m n r : ℕ} (dvd : m∣n) (no : a%m≠r%m) : a%n≠r := by
  intro h
  exact no (by rw [←Nat.mod_mod_of_dvd a dvd,h])

private theorem regular_price {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    {q : ℕ} (tr : q%27=5) (low : q%32≠0) (bin : (2*q)%1099511627776≠1099511627768)
    (ter : (2*q)%4782969≠4782952) : rank base (2*q) ≤ 2*q := by
  have even : (2*q)%2=0 := by omega
  have nz : (2*q)%64≠0 := by clear * -low; omega
  have et : (2*q)%27=10 := by rw [Nat.mul_mod,tr]
  have oddResidue (n r : ℕ) (hn : 2∣n) (hr : r%2=1) : (2*q)%n≠r := by
    apply avoid hn
    rw [even,hr]; decide
  have zeroResidue (n r : ℕ) (hn : 64∣n) (hr : r%64=0) : (2*q)%n≠r :=
    avoid hn (hr ▸ nz)
  have light : extendedTriplingWeight (2*q) = 2*q := by
    simp only [extendedTriplingWeight,ite_eq_right (oddResidue 8192 2031 (by decide) (by decide)),
      ite_eq_right (oddResidue 16 1 (by decide) (by decide)),
      ite_eq_right (avoid (by decide : 27∣4782969) (by rw [et];decide : (2*q)%27≠1%27)),
      ite_eq_right ter,ite_eq_right (oddResidue 1099511627776 1099511627759 (by decide) (by decide)),
      ite_eq_right bin,ite_eq_right (oddResidue 1099511627776 1099511627775 (by decide) (by decide)),
      ite_eq_right (zeroResidue 1099511627776 0 (by decide) (by decide)),one_mul]
  have cheap := hb.2.2 _ light (Or.inl (oddResidue 4 1 (by decide) (by decide))) (oddResidue 262144 194543 (by decide) (by decide))
  have off : ¬TriplingAffinePriceBank.mask (2*q) := by
    simp only [TriplingAffinePriceBank.mask,not_or]
    exact ⟨zeroResidue 256 0 (by decide) (by decide),zeroResidue 512 128 (by decide) (by decide),oddResidue 4 1 (by decide) (by decide)⟩
  have sparse : ¬((2*q)%TriplingAffinePriceBank.sparseMod=TriplingAffinePriceBank.sparseResidue ∨ (2*q)%512=384) := by
    simp only [not_or]; exact ⟨oddResidue _ _ (by decide) (by decide),zeroResidue 512 384 (by decide) (by decide)⟩
  simpa only [rank,TriplingClockElevenPriceBank.rank,TriplingClockTwelvePriceBank.rank,
    TriplingClockTwelvePriceBank.raiseRank,TriplingAffinePriceBank.rank,
    ite_eq_right (oddResidue 36864 4627 (by decide) (by decide)),ite_eq_right (oddResidue 73728 59923 (by decide) (by decide)),
    ite_eq_right (zeroResidue 512 192 (by decide) (by decide)),ite_eq_right off, ite_eq_right sparse] using cheap

private theorem coordinates {q M N r : ℕ} (cop : Nat.Coprime M N)
    (small : r<M*N) (two : q ≡ r [MOD M]) (three : q ≡ r [MOD N]) :
    ∃ k, q=r+(M*N)*k := by
  have h := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨two,three⟩
  change q%(M*N)=r%(M*N) at h
  rw [Nat.mod_eq_of_lt small] at h
  exact ⟨q/(M*N),by rw [←h,Nat.mod_add_div]⟩

private def permit (a s F : ℕ) (x : Form) : Bool :=
  rule.permit x && decide (rule.fee x*x.1 < F*a ∧ rule.fee x*x.2 ≤ F*s)

private theorem walk_from {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (a s F y t : ℕ) (path : String) (k : ℕ) {B : ℕ}
    (checked : walk (permit a s F) (9*a-1,9*s) (decode path)=some (y,t))
    (ha : 0<a) (room : F*(a+s*k)≤rank base B)
    (below : TriplingAgreementBelowWith (rank base) P B) :
    P (9*(a+s*k)-1) ↔ P (y+t*k) := by
  have gate : ∀ c, 0<value c k → value c k%9=1 → permit a s F c = true →
      (P (value c k) ↔ P (9*value c k-1)) := by
    intro c pos adm ht
    obtain ⟨ok,lim⟩:=Bool.and_eq_true_iff.mp ht
    obtain ⟨start,slope⟩:=of_decide_eq_true lim
    have price := TriplingClockElevenPriceBank.prices hb c k ok
    have boundary := Nat.add_lt_add_of_lt_of_le start (Nat.mul_le_mul_right k slope)
    have bound : rule.fee c*value c k < F*(a+s*k) := by simpa only [value,Nat.mul_add,Nat.mul_assoc] using boundary
    exact below _ pos adm (price.trans_lt (bound.trans_le room))
  have hit := walk_label hp gate (decode path) (9*a-1,9*s) (y,t) checked
  dsimp only [value] at hit
  exact (show 9*(a+s*k)-1=9*a-1+9*s*k by rw [Nat.mul_add,←Nat.mul_assoc];omega) ▸ hit

private theorem high4 {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {q B : ℕ}
    (dy : q%32=0) (tri : q%243=113) (room : 100*q≤rank base B)
    (lower : P (q-1) ↔ P 1) (below : TriplingAgreementBelowWith (rank base) P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=32) (N:=243) (r:=5216) (by decide) (by decide)
    (show q ≡ 5216 [MOD 32] from dy) (show q ≡ 5216 [MOD 243] from tri)
  change q=5216+7776*k at fac
  subst q
  have hit := walk_from hp hb 5216 7776 100 17603 26244 "IIDIDDGOOHHHOOOOHODDIIIIDDIDROOHHHHHH" k (by decide +kernel) (by decide) room below
  have down := labels hp (adaptive_odd_shift 3 (652+972*k) (by omega))
  change P (8*(652+972*k)-1) ↔ P (27*(652+972*k)-1) at down
  rw [show 8*(652+972*k)-1=5216+7776*k-1 by omega,
    show 27*(652+972*k)-1=17603+26244*k by omega] at down
  exact hit.trans (down.symm.trans lower)

private theorem high5 {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {q B : ℕ}
    (dy : q%32=0) (tri : q%729=248) (room : 100*q≤rank base B)
    (lower : P (q-1) ↔ P 1) (below : TriplingAgreementBelowWith (rank base) P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=32) (N:=729) (r:=6080) (by decide) (by decide)
    (show q ≡ 6080 [MOD 32] from dy) (show q ≡ 6080 [MOD 729] from tri)
  change q=6080+23328*k at fac
  subst q
  have hit := walk_from hp hb 6080 23328 100 20519 78732 "IIDIDDGOOHHHOOOOHODDIIIIDDIDROOHHHHHH" k (by decide +kernel) (by decide) room below
  have down := labels hp (adaptive_odd_shift 3 (760+2916*k) (by omega))
  change P (8*(760+2916*k)-1) ↔ P (27*(760+2916*k)-1) at down
  rw [show 8*(760+2916*k)-1=6080+23328*k-1 by omega,
    show 27*(760+2916*k)-1=20519+78732*k by omega] at down
  exact hit.trans (down.symm.trans lower)

private theorem bin4 {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {q B : ℕ}
    (dy : q%549755813888=549755813884) (tri : q%243=113) (room : 150*q≤rank base B)
    (below : TriplingAgreementBelowWith (rank base) P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=549755813888) (N:=243) (r:=24739011624956) (by decide) (by decide)
    (show q ≡ 24739011624956 [MOD 549755813888] from dy) (show q ≡ 24739011624956 [MOD 243] from tri)
  change q=24739011624956+133590662774784*k at fac
  subst q
  have hit := walk_from hp hb 24739011624956 133590662774784 150 79254226206707 427972821516288 "OOHOOOHHIDIDGOHOHHORH" k (by decide +kernel) (by decide) room below
  exact hit.trans (TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
    (show 0<79254226206707+427972821516288*k by omega) (show 38*(79254226206707+427972821516288*k)<rank base B by clear * -room; omega))

private theorem bin5 {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {q B : ℕ}
    (dy : q%549755813888=549755813884) (tri : q%729=248) (room : 100*q≤rank base B)
    (below : TriplingAgreementBelowWith (rank base) P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=549755813888) (N:=729) (r:=84112639524860) (by decide) (by decide)
    (show q ≡ 84112639524860 [MOD 549755813888] from dy) (show q ≡ 84112639524860 [MOD 729] from tri)
  change q=84112639524860+400771988324352*k at fac
  subst q
  have hit := walk_from hp hb 84112639524860 400771988324352 100 179642912735223 855945643032576 "OOHOOOHHIDIDGOHOHHORHI" k (by decide +kernel) (by decide) room below
  exact hit.trans (TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
    (show 0<179642912735223+855945643032576*k by omega) (show 38*(179642912735223+855945643032576*k)<rank base B by clear * -room; omega))

private theorem tern {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {q B : ℕ}
    (dy : q%2=0) (tri : q%4782969=2391476) (room : 150*q≤rank base B)
    (below : TriplingAgreementBelowWith (rank base) P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=2) (N:=4782969) (r:=2391476) (by decide) (by decide)
    (show q ≡ 2391476 [MOD 2] from dy) (show q ≡ 2391476 [MOD 4782969] from tri)
  change q=2391476+9565938*k at fac
  subst q
  have hit := walk_from hp hb 2391476 9565938 150 5971946 23887872 "IIDDDIIDIDIDDIIRH" k (by decide +kernel) (by decide) room below
  exact hit.trans (TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
    (show 0<5971946+23887872*k by omega) (show 38*(5971946+23887872*k)<rank base B by clear * -room; omega))

private theorem normalized {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B q : ℕ} (tr : q%27=5) (ev : Even q)
    (sector : (q%243=113 ∧ 150*q≤rank base B) ∨ (q%729=248 ∧ 100*q≤rank base B))
    (lower : P (q-1) ↔ P 1) (paid : P q ↔ P 1) (below : TriplingAgreementBelowWith (rank base) P B) :
    P (3*q-1) ↔ P (9*q-1) := by
  have qp : 0<q := by clear * -tr; omega
  have solve (pay : P (9*q-1) ↔ P 1) :=
    TriplingClockTenEvenReceiver.of_hard_target hp qp lower (fun _ _ _ _ _ => pay)
  by_cases hi : q%32=0
  · apply solve
    rcases sector with ⟨t,room⟩|⟨t,room⟩
    · exact high4 hp hb hi t (by clear * -room;omega) lower below
    · exact high5 hp hb hi t room lower below
  by_cases bin : (2*q)%1099511627776=1099511627768
  · have dy : q%549755813888=549755813884 := by
      have hm := Nat.mul_mod_mul_left 2 q 549755813888
      change (2*q)%1099511627776 = 2*(q%549755813888) at hm
      clear * -hm bin; omega
    apply solve
    rcases sector with ⟨t,room⟩|⟨t,room⟩
    · exact bin4 hp hb dy t room below
    · exact bin5 hp hb dy t room below
  by_cases ter : (2*q)%4782969=4782952
  · have div : q ≡ 2391476 [MOD 4782969] :=
      Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 4782969 2)
        (show 2*q ≡ 2*2391476 [MOD 4782969] from ter)
    apply solve
    rcases sector with ⟨_,room⟩|⟨t,_⟩
    · exact tern hp hb (Nat.even_iff.mp ev) div room below
    · have a : q%729=2391476%729 := div.of_dvd (by decide : 729∣4782969)
      omega
  exact TriplingClockTenEvenReceiver.of_gate hp tr paid lower ((regular_price hb tr hi bin ter).trans_lt
    (by rcases sector with ⟨_,room⟩|⟨_,room⟩ <;> clear * -room qp <;> omega)) below
/-- Both complete phase-two profiles use the original clock-ten parent. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ}
    (profiles : (d=2 ∧ D=4) ∨ (d=3 ∧ D=5)) (odd : Odd v) (adm : (2^d*u)%9=1)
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
  have sector : (q%243=113 ∧ 150*q≤rank base (2^d*u)) ∨ (q%729=248 ∧ 100*q≤rank base (2^d*u)) := by
    rcases profiles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left
      change 81*u=1+1024*v at shape
      change (4*u)%9=1 at adm
      have um : u ≡ 7 [MOD 9] := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 9 4)
        (show 4*u ≡ 4*7 [MOD 9] from adm)
      have qr : 1024*q=27*u+341 := by clear * -shape vq qp; omega
      have mt : 1024*q ≡ 1024*113 [MOD 243] := by
        rw [qr]
        exact Nat.ModEq.add_right 341 (Nat.ModEq.mul_left' 27 um)
      have residue : q%243=113 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 243 1024) mt
      have big : 113≤q := residue ▸ Nat.mod_le q 243
      refine ⟨residue, ?_⟩
      exact (show 150*q≤4*u by clear * -qr big;omega).trans foot
    · right
      change 243*u=1+1024*v at shape
      change (8*u)%9=1 at adm
      have um : u ≡ 8 [MOD 9] := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 9 8)
        (show 8*u ≡ 8*8 [MOD 9] from adm)
      have qr : 1024*q=81*u+341 := by clear * -shape vq qp; omega
      have mt : 1024*q ≡ 1024*248 [MOD 729] := by
        rw [qr]
        exact Nat.ModEq.add_right 341 (Nat.ModEq.mul_left' 81 um)
      have residue : q%729=248 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 729 1024) mt
      have big : 248≤q := residue ▸ Nat.mod_le q 729
      refine ⟨residue, ?_⟩
      exact (show 100*q≤8*u by clear * -qr big;omega).trans foot
  have eqn := normalized hp hb tr ev sector lower paid below
  have step : shortcutStep (2*v+1)=9*q-1 := by
    rw [shortcutStep,ite_eq_right (show ¬ Even (2*v+1) by rw [Nat.even_iff];omega)]
    clear * -vq qp; omega
  apply (TriplingClockTenTwoForms.clock_ten_iff hp hb odd adm phase shape below).mpr
  refine ⟨by omega,fun _ => ?_⟩
  have vl : P v ↔ P (9*q-1) := by simpa only [←vq] using eqn
  exact vl.trans (step ▸ (hp (2*v+1)).symm)

#print axioms agreement
end CollatzConjecture.TriplingClockTenEvenProfiles
