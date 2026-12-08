import Collatz.Community.Ledger.TriplingClockTenPoleTwoForms
import Collatz.Community.Ledger.TriplingClockTenSecondForm

/-! The clock-ten second-form diagram uses fourteen fixed affine gate
progressions and two direct comparisons at even arguments. -/
namespace CollatzConjecture.TriplingClockTenPoleSecondForm
open TriplingAffineRoute
open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private free from Collatz.Community.Ledger.TriplingClockTenEvenReceiver
open private coordinates avoid regular_price from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private signed_price gates from Collatz.Community.Ledger.TriplingClockTenSecondForm
open private fold_four_five from Collatz.Community.Ledger.TriplingClockTenTwoForms
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

def gateForms : List Form := [
  (1990,6912),
  (111268,165888),
  (129700,497664),
  (184996,497664),
  (500707,746496),
  (583651,2239488),
  (11943892,47775744),
  (101647559332,260919263232),
  (203295118663,521838526464),
  (158508452413414,855945643032576),
  (375723739054018,2028908190892032),
  (538928738205670,2567836929097728),
  (1277460712783810,6086724572676096),
  (8391472743186298,12824703626379264)]

/-- Local prices measured at the physical parent. -/
structure Supplies (base V : ℕ → ℕ) (P : ℕ → Prop) (B : ℕ) : Prop where
  gates : ∀ x ∈ gateForms, ∀ k, V (value x k) ≤ value x k
  even_le : ∀ n, Even n → V n ≤ TriplingClockElevenPriceBank.rank base n
  interval : ∀ n, 0<n → 38*n<V B → (P n ↔ P 1)
  floor : B≤V B

structure LocalSupplies (base V : ℕ → ℕ) (P : ℕ → Prop) (B : ℕ) : Prop where
  gates : ∀ x ∈ gateForms, ∀ k, V (value x k) ≤ value x k
  even_le : ∀ n, Even n → TriplingClockElevenPriceBank.rank base n ≤ n → V n ≤ 2*n ∧ (n%8≠4 → V n ≤ n)
  interval : ∀ n, 0<n → 38*n<V B → (P n ↔ P 1)
  floor : B≤V B

private def permit (a s F : ℕ) (x : Form) : Bool :=
  decide (x∈gateForms ∧ x.1<F*a ∧ x.2≤F*s)
private theorem walk_from {P : ℕ → Prop} {base V : ℕ → ℕ} {B : ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (ctx : LocalSupplies base V P B)
    (a s F y t : ℕ) (path : String) (k : ℕ)
    (checked : walk (permit a s F) (9*a-1,9*s) (decode path)=some (y,t))
    (ha : 0<a) (room : F*(a+s*k)≤V B)
    (below : TriplingAgreementBelowWith V P B) :
    P (9*(a+s*k)-1) ↔ P (y+t*k) := by
  have gate : ∀ c, 0<value c k → value c k%9=1 → permit a s F c = true →
      (P (value c k) ↔ P (9*value c k-1)) := by
    intro c pos adm ht
    obtain ⟨mem,start,slope⟩:=of_decide_eq_true ht
    have price := ctx.gates c mem k
    have boundary := Nat.add_lt_add_of_lt_of_le start (Nat.mul_le_mul_right k slope)
    have bound : value c k < F*(a+s*k) := by simpa only [value,Nat.mul_add,Nat.mul_assoc] using boundary
    exact below _ pos adm (price.trans_lt (bound.trans_le room))
  have hit := walk_label hp gate (decode path) (9*a-1,9*s) (y,t) checked
  dsimp only [value] at hit
  exact (show 9*(a+s*k)-1=9*a-1+9*s*k by rw [Nat.mul_add,←Nat.mul_assoc];omega) ▸ hit

private theorem high4 {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {q B : ℕ} (ctx : LocalSupplies base V P B)
    (dy : q%32=0) (tri : q%243=113) (room : 100*q≤V B)
    (lower : P (q-1) ↔ P 1) (below : TriplingAgreementBelowWith V P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=32) (N:=243) (r:=5216) (by decide) (by decide)
    (show q ≡ 5216 [MOD 32] from dy) (show q ≡ 5216 [MOD 243] from tri)
  change q=5216+7776*k at fac
  subst q
  have hit := walk_from hp ctx 5216 7776 100 17603 26244 "IIDIDDGOOHHHOOOOHODDIIIIDDIDROOHHHHHH" k (by decide +kernel) (by decide) room below
  have down := labels hp (adaptive_odd_shift 3 (652+972*k) (by omega))
  change P (8*(652+972*k)-1) ↔ P (27*(652+972*k)-1) at down
  rw [show 8*(652+972*k)-1=5216+7776*k-1 by omega,
    show 27*(652+972*k)-1=17603+26244*k by omega] at down
  exact hit.trans (down.symm.trans lower)

private theorem high5 {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {q B : ℕ} (ctx : LocalSupplies base V P B)
    (dy : q%32=0) (tri : q%729=248) (room : 100*q≤V B)
    (lower : P (q-1) ↔ P 1) (below : TriplingAgreementBelowWith V P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=32) (N:=729) (r:=6080) (by decide) (by decide)
    (show q ≡ 6080 [MOD 32] from dy) (show q ≡ 6080 [MOD 729] from tri)
  change q=6080+23328*k at fac
  subst q
  have hit := walk_from hp ctx 6080 23328 100 20519 78732 "IIDIDDGOOHHHOOOOHODDIIIIDDIDROOHHHHHH" k (by decide +kernel) (by decide) room below
  have down := labels hp (adaptive_odd_shift 3 (760+2916*k) (by omega))
  change P (8*(760+2916*k)-1) ↔ P (27*(760+2916*k)-1) at down
  rw [show 8*(760+2916*k)-1=6080+23328*k-1 by omega,
    show 27*(760+2916*k)-1=20519+78732*k by omega] at down
  exact hit.trans (down.symm.trans lower)

private theorem bin4 {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {q B : ℕ} (ctx : LocalSupplies base V P B)
    (dy : q%549755813888=549755813884) (tri : q%243=113) (room : 150*q≤V B)
    (below : TriplingAgreementBelowWith V P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=549755813888) (N:=243) (r:=24739011624956) (by decide) (by decide)
    (show q ≡ 24739011624956 [MOD 549755813888] from dy) (show q ≡ 24739011624956 [MOD 243] from tri)
  change q=24739011624956+133590662774784*k at fac
  subst q
  have hit := walk_from hp ctx 24739011624956 133590662774784 150 79254226206707 427972821516288 "OOHOOOHHIDIDGOHOHHORH" k (by decide +kernel) (by decide) room below
  exact hit.trans (ctx.interval _
    (show 0<79254226206707+427972821516288*k by omega) (show 38*(79254226206707+427972821516288*k)<V B by clear * -room; omega))

private theorem bin5 {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {q B : ℕ} (ctx : LocalSupplies base V P B)
    (dy : q%549755813888=549755813884) (tri : q%729=248) (room : 100*q≤V B)
    (below : TriplingAgreementBelowWith V P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=549755813888) (N:=729) (r:=84112639524860) (by decide) (by decide)
    (show q ≡ 84112639524860 [MOD 549755813888] from dy) (show q ≡ 84112639524860 [MOD 729] from tri)
  change q=84112639524860+400771988324352*k at fac
  subst q
  have hit := walk_from hp ctx 84112639524860 400771988324352 100 179642912735223 855945643032576 "OOHOOOHHIDIDGOHOHHORHI" k (by decide +kernel) (by decide) room below
  exact hit.trans (ctx.interval _
    (show 0<179642912735223+855945643032576*k by omega) (show 38*(179642912735223+855945643032576*k)<V B by clear * -room; omega))

private theorem tern {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {q B : ℕ} (ctx : LocalSupplies base V P B)
    (dy : q%2=0) (tri : q%4782969=2391476) (room : 150*q≤V B)
    (below : TriplingAgreementBelowWith V P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=2) (N:=4782969) (r:=2391476) (by decide) (by decide)
    (show q ≡ 2391476 [MOD 2] from dy) (show q ≡ 2391476 [MOD 4782969] from tri)
  change q=2391476+9565938*k at fac
  subst q
  have hit := walk_from hp ctx 2391476 9565938 150 5971946 23887872 "IIDDDIIDIDIDDIIRH" k (by decide +kernel) (by decide) room below
  exact hit.trans (ctx.interval _
    (show 0<5971946+23887872*k by omega) (show 38*(5971946+23887872*k)<V B by clear * -room; omega))

private theorem normalized {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B q : ℕ} (hb : TriplingRaisedWeightCompatible base) (ctx : LocalSupplies base V P B) (tr : q%27=5) (ev : Even q)
    (sector : (q%243=113 ∧ 150*q≤V B) ∨ (q%729=248 ∧ 100*q≤V B))
    (lower : P (q-1) ↔ P 1) (paid : P q ↔ P 1) (below : TriplingAgreementBelowWith V P B) :
    P (3*q-1) ↔ P (9*q-1) := by
  have qp : 0<q := by clear * -tr; omega
  have solve (pay : P (9*q-1) ↔ P 1) :=
    TriplingClockTenEvenReceiver.of_hard_target hp qp lower (fun _ _ _ _ _ => pay)
  by_cases hi : q%32=0
  · apply solve
    rcases sector with ⟨t,room⟩|⟨t,room⟩
    · exact high4 hp ctx hi t (by clear * -room;omega) lower below
    · exact high5 hp ctx hi t room lower below
  by_cases bin : (2*q)%1099511627776=1099511627768
  · have dy : q%549755813888=549755813884 := by
      have hm := Nat.mul_mod_mul_left 2 q 549755813888
      change (2*q)%1099511627776 = 2*(q%549755813888) at hm
      clear * -hm bin; omega
    apply solve
    rcases sector with ⟨t,room⟩|⟨t,room⟩
    · exact bin4 hp ctx dy t room below
    · exact bin5 hp ctx dy t room below
  by_cases ter : (2*q)%4782969=4782952
  · have div : q ≡ 2391476 [MOD 4782969] :=
      Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 4782969 2)
        (show 2*q ≡ 2*2391476 [MOD 4782969] from ter)
    apply solve
    rcases sector with ⟨_,room⟩|⟨t,_⟩
    · exact tern hp ctx (Nat.even_iff.mp ev) div room below
    · have a : q%729=2391476%729 := div.of_dvd (by decide : 729∣4782969)
      omega
  exact TriplingClockTenEvenReceiver.of_gate hp tr paid lower (((ctx.even_le (2*q) ⟨q,by omega⟩ (regular_price hb tr hi bin ter)).1).trans_lt
    (by rcases sector with ⟨_,room⟩|⟨_,room⟩ <;> clear * -room qp <;> omega)) below
private theorem cheap4 {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B q : ℕ} (ctx : LocalSupplies base V P B) (tr : q%243=140) (ev : Even q)
    (room : 15*q≤V B) (paid : P q ↔ P 1) (below : TriplingAgreementBelowWith V P B) :
    P (27*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=2) (N:=243) (r:=140) (by decide) (by decide) (Nat.even_iff.mp ev) tr
  change q=140+486*k at fac
  subst q
  have pr := ctx.gates (1990,6912) (by decide +kernel) k
  change V (1990+6912*k)≤1990+6912*k at pr
  exact (TriplingClockTenSecondForm.relay hp k (below _ (by omega) (by omega) (pr.trans_lt (by clear * -room;omega)))).trans paid

private theorem middle5 {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B q : ℕ} (hb : TriplingRaisedWeightCompatible base) (ctx : LocalSupplies base V P B) (dy : q%32=0) (tr : q%729=653)
    (short : q%16777216≠0) (room : 50*q≤V B) (lower : P (q-1) ↔ P 1)
    (below : TriplingAgreementBelowWith V P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=32) (N:=729) (r:=8672) (by decide) (by decide) dy tr
  change q=8672+23328*k at fac
  have p₂ := (ctx.even_le (27*q-8) (by rw [Nat.even_iff];clear * -dy;omega) (signed_price hb dy tr short)).2 (by clear * -dy;omega)
  subst q
  have gate : ∀ c,0<value c k → value c k%9=1 → gates c=true → (P (value c k) ↔ P (9*value c k-1)) := by
    intro c pos adm allowed
    apply below _ pos adm
    rcases of_decide_eq_true allowed with rfl|rfl
    · have g := ctx.gates (184996,497664) (by decide +kernel) k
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
private theorem exceptional5 {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {q B : ℕ} (ctx : LocalSupplies base V P B)
    (dy : q%549755813888=549755813884) (tri : q%729=653) (room : 50*q≤V B)
    (below : TriplingAgreementBelowWith V P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=549755813888) (N:=729) (r:=262233523224572) (by decide) (by decide)
    (show q ≡ 262233523224572 [MOD 549755813888] from dy) (show q ≡ 262233523224572 [MOD 729] from tri)
  change q=262233523224572+400771988324352*k at fac
  subst q
  have hit := walk_from hp ctx 262233523224572 400771988324352 50 315035549171707 481469424205824 "IDDIDGOHOOOHHOHHHOHOHHHHH" k (by decide +kernel) (by decide) room below
  exact hit.trans (ctx.interval _
    (show 0<315035549171707+481469424205824*k by omega) (show 38*(315035549171707+481469424205824*k)<V B by clear * -room; omega))

private theorem deep5 {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {q B : ℕ} (ctx : LocalSupplies base V P B)
    (dy : q%16777216=0) (tri : q%729=653) (room : 50*q≤V B)
    (below : TriplingAgreementBelowWith V P B) : P (9*q-1) ↔ P 1 := by
  obtain ⟨k,fac⟩ := coordinates (q:=q) (M:=16777216) (N:=729) (r:=4764729344) (by decide) (by decide)
    (show q ≡ 4764729344 [MOD 16777216] from dy) (show q ≡ 4764729344 [MOD 729] from tri)
  change q=4764729344+12230590464*k at fac
  subst q
  have hit := walk_from hp ctx 4764729344 12230590464 50 4293098495 11019960576 "IIDIDDGOOHHIDIIIGHOOOOOOHOOHHOOHHOHHOHHHHHHIII" k (by decide +kernel) (by decide) room below
  exact hit.trans (ctx.interval _
    (show 0<4293098495+11019960576*k by omega) (show 38*(4293098495+11019960576*k)<V B by clear * -room; omega))

private theorem lower_price {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B q : ℕ} (hb : TriplingRaisedWeightCompatible base) (ctx : LocalSupplies base V P B) (tr : q%27=5) (ev : Even q)
    (sector : (q%243=140 ∧ 15*q≤V B) ∨ (q%729=653 ∧ 50*q≤V B))
    (lower : P (q-1) ↔ P 1) (paid : P q ↔ P 1) (below : TriplingAgreementBelowWith V P B) :
    P (3*q-1) ↔ P (9*q-1) := by
  have qp : 0<q := by clear * -tr;omega
  rcases sector with ⟨t,room⟩|⟨t,room⟩
  · apply TriplingClockTenEvenReceiver.of_hard_target hp qp lower
    intro h w fac odd phase
    have edge := free hp fac odd phase 9 (by decide)
    rw [show 3*(9*q)=27*q by ring] at edge
    exact edge.trans (cheap4 hp ctx t ev room paid below)
  have solve (h : P (9*q-1) ↔ P 1) := TriplingClockTenEvenReceiver.of_hard_target hp qp lower (fun _ _ _ _ _ => h)
  by_cases deep : q%16777216=0
  · exact solve (deep5 hp ctx deep t room below)
  by_cases mid : q%32=0
  · exact solve (middle5 hp hb ctx mid t deep room lower below)
  by_cases bin : (2*q)%1099511627776=1099511627768
  · have dy : q%549755813888=549755813884 := by
      have hm := Nat.mul_mod_mul_left 2 q 549755813888
      change (2*q)%1099511627776 = 2*(q%549755813888) at hm
      clear * -hm bin;omega
    exact solve (exceptional5 hp ctx dy t room below)
  have ter : (2*q)%4782969≠4782952 := by
    have z : (2*q)%729=577 := by rw [Nat.mul_mod,t]
    exact avoid (by decide : 729∣4782969) (by rw [z];decide)
  exact TriplingClockTenEvenReceiver.of_gate hp tr paid lower
    (((ctx.even_le (2*q) ⟨q,by omega⟩ (regular_price hb tr mid bin ter)).1).trans_lt (show 2*(2*q)<V B by clear * -room qp;omega)) below


private theorem large_pair {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ}
    (profiles : (d=2 ∧ D=4) ∨ (d=3 ∧ D=5)) (odd : Odd v) (adm : (2^d*u)%9=1)
    (shape : 3^D*u=1+1024*v)
    (ctx : LocalSupplies base V P (2^d*u)) (below : TriplingAgreementBelowWith V P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have phase : D=d+2 ∨ D=d+3 := by rcases profiles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have region : D=4 ∨ D=5 := by rcases profiles with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  let q := (v+1)/3
  have geom := TriplingClockTenEvenReceiver.physical_inputs (P:=fun _ => True) (fun _ => Iff.rfl) hb
    odd region phase shape (fun _ _ _ _ => Iff.rfl)
  obtain ⟨tr,ev,vq,room,_,_,_⟩ := geom
  have lower := ctx.interval (q-1) (by change q%27=5 at tr;clear * -tr;omega)
    ((show 38*(q-1)<2^d*u by change 38*(q+1)<2^d*u at room;clear * -room;omega).trans_le ctx.floor)
  have paid := ctx.interval q (by change q%27=5 at tr;clear * -tr;omega)
    ((show 38*q<2^d*u by change 38*(q+1)<2^d*u at room;clear * -room;omega).trans_le ctx.floor)
  change q%27=5 at tr
  change v=3*q-1 at vq
  have qp : 0<q := by clear * -tr;omega
  have foot := ctx.floor
  have sector : (q%243=113 ∧ 150*q≤V (2^d*u)) ∨ (q%729=248 ∧ 100*q≤V (2^d*u)) := by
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
  have eqn := normalized hp hb ctx tr ev sector lower paid below
  have step : shortcutStep (2*v+1)=9*q-1 := by
    rw [shortcutStep,ite_eq_right (show ¬ Even (2*v+1) by rw [Nat.even_iff];omega)]
    clear * -vq qp; omega
  have pos : 0<u := by by_contra! no;simp [Nat.eq_zero_of_le_zero no] at shape;omega
  have up := triplingUpperHalving_upperLabel hp pos (by decide : 2≤10) phase shape
  apply ((labels hp (shortcutFork_halvings d u)).trans (fold_four_five hp region shape)).trans
  apply Iff.trans _ up.symm
  symm
  have vl : P v ↔ P (9*q-1) := by simpa only [←vq] using eqn
  exact vl.trans (step ▸ (hp (2*v+1)).symm)

private theorem low_agreement {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ}
    (profiles : (d=1 ∧ D=4) ∨ (d=2 ∧ D=5)) (odd : Odd v) (adm : (2^d*u)%9=1)
    (shape : 3^D*u=1+1024*v)
    (ctx : LocalSupplies base V P (2^d*u)) (below : TriplingAgreementBelowWith V P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have phase : D=d+2 ∨ D=d+3 := by rcases profiles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have region : D=4 ∨ D=5 := by rcases profiles with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  let q := (v+1)/3
  have geom := TriplingClockTenEvenReceiver.physical_inputs (P:=fun _ => True) (fun _ => Iff.rfl) hb
    odd region phase shape (fun _ _ _ _ => Iff.rfl)
  obtain ⟨tr,ev,vq,room,_,_,_⟩ := geom
  have lower := ctx.interval (q-1) (by change q%27=5 at tr;clear * -tr;omega)
    ((show 38*(q-1)<2^d*u by change 38*(q+1)<2^d*u at room;clear * -room;omega).trans_le ctx.floor)
  have paid := ctx.interval q (by change q%27=5 at tr;clear * -tr;omega)
    ((show 38*q<2^d*u by change 38*(q+1)<2^d*u at room;clear * -room;omega).trans_le ctx.floor)
  change q%27=5 at tr
  change v=3*q-1 at vq
  have qp : 0<q := by clear * -tr;omega
  have foot := ctx.floor
  have sector : (q%243=140 ∧ 15*q≤V (2^d*u)) ∨ (q%729=653 ∧ 50*q≤V (2^d*u)) := by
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
  have eqn := lower_price hp hb ctx tr ev sector lower paid below
  have step : shortcutStep (2*v+1)=9*q-1 := by
    rw [shortcutStep,ite_eq_right (show ¬ Even (2*v+1) by rw [Nat.even_iff];omega)]
    clear * -vq qp; omega
  have pos : 0<u := by by_contra! no;simp [Nat.eq_zero_of_le_zero no] at shape;omega
  have up := triplingUpperHalving_upperLabel hp pos (by decide : 2≤10) phase shape
  apply ((labels hp (shortcutFork_halvings d u)).trans (fold_four_five hp region shape)).trans
  apply Iff.trans _ up.symm
  symm
  have vl : P v ↔ P (9*q-1) := by simpa only [←vq] using eqn
  exact vl.trans (step ▸ (hp (2*v+1)).symm)

/-- The four physical profiles share a finite list of gate prices and the
strict interval at their own parent. -/
theorem via_local {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (region : D=4 ∨ D=5)
    (phase : D=d+2 ∨ D=d+3) (odd : Odd v) (adm : (2^d*u)%9=1) (shape : 3^D*u=1+1024*v)
    (ctx : LocalSupplies base V P (2^d*u)) (below : TriplingAgreementBelowWith V P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases high : (d=2 ∧ D=4) ∨ (d=3 ∧ D=5)
  · exact large_pair hp hb high odd adm shape ctx below
  exact low_agreement hp hb (by clear * -region phase high;omega) odd adm shape ctx below

theorem via {P : ℕ → Prop} {base V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (region : D=4 ∨ D=5)
    (phase : D=d+2 ∨ D=d+3) (odd : Odd v) (adm : (2^d*u)%9=1) (shape : 3^D*u=1+1024*v)
    (ctx : Supplies base V P (2^d*u)) (below : TriplingAgreementBelowWith V P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  apply via_local hp hb region phase odd adm shape _ below
  refine ⟨ctx.gates,?_,ctx.interval,ctx.floor⟩
  intro n ev cheap
  have h := (ctx.even_le n ev).trans cheap
  exact ⟨by omega,fun _ => h⟩

private theorem checked : gateForms.all (fun x => TriplingClockTenPolePriceBank.rule.permit x &&
    decide (TriplingClockTenPolePriceBank.rule.fee x=1))=true := by decide +kernel

/-- The four profiles satisfy the full parent agreement at the pole-price rank. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (region : D=4 ∨ D=5)
    (phase : D=d+2 ∨ D=d+3) (odd : Odd v) (adm : (2^d*u)%9=1) (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  apply via hp hb region phase odd adm shape _ below
  refine ⟨?_,fun n hn => (TriplingClockTenPolePriceBank.rank_eq_of_even base hn).le,?_,?_⟩
  · intro x hx k
    obtain ⟨ok,fee⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked x hx)
    have h := TriplingClockTenPolePriceBank.prices hb x k ok
    rw [of_decide_eq_true fee,one_mul] at h
    exact h
  · exact fun _ hn hf => TriplingClockTenPolePriceBank.initial_interval hp (TriplingClockTenPolePriceBank.prices hb) below hn hf
  · exact (extendedTriplingWeight_ge _).trans ((hb.1 _).trans (TriplingClockTenPolePriceBank.bounds hb _).1)

#print axioms via_local
#print axioms via
#print axioms agreement
end CollatzConjecture.TriplingClockTenPoleSecondForm
