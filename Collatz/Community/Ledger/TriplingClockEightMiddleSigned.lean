import Collatz.Community.Ledger.TriplingClockEightThirdSigned
import Collatz.Community.Ledger.TriplingClockEightMiddleSandwich

namespace CollatzConjecture.TriplingClockEightMiddleSigned
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockNineZeroPriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private coordinates from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private safe from Collatz.Community.Ledger.TriplingClockEightThirdSigned
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

private def Shift (q : ℕ) : Prop :=
  q%4096=1016 ∨ q%131072=97272 ∨ q%549755813888=549755813880 ∨ q%16777216=0
private instance (q : ℕ) : Decidable (Shift q) := by unfold Shift; infer_instance

/-- The signed pair uses a smaller odd parameter on the four binary tests. -/
def parameter (q : ℕ) := if Shift q then (2*q+1)/3 else q
private def p0 : Route := .interval (decode "OOHOHOHOOHODDIRHOOHHOHHH") (decode "")
private theorem ok0 : accepts rule p0 (995232,1327104) (884651,1179648) (1,0)=true := by decide +kernel
private def p1 : Route := .join (decode "OOHOHOHOOHOHHHOOHHHOHO") (decode "GOOOHHOOHHHHHOHOHO")
private theorem ok1 : accepts rule p1 (4312992,42467328) (3833771,37748736) (359416,3538944)=true := by decide +kernel
private def p2 : Route := .interval (decode "OOHOHOHOOHOHHHOHHHHOO") (decode "")
private theorem ok2 : accepts rule p2 (178120883699616,178120883699712) (158329674399659,158329674399744) (1,0)=true := by decide +kernel
private def p3 : Route := .interval (decode "OOHOHOHOHOHOHOHOHOHOHOHOHOHOH") (decode "")
private theorem ok3 : accepts rule p3 (2013265920,5435817984) (1789569707,4831838208) (1,0)=true := by decide +kernel

private theorem shifted {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B q : ℕ} (tr : q%27=19)
    (room : 12*q≤rank base B) (fund : P q↔P 1) (test : Shift q)
    (below : TriplingAgreementBelowWith (rank base) P B) : P (16*((2*q+1)/3)-5)↔P 1 := by
  have pr := prices hb
  have pay := fun n pos cost => initial_interval (P:=P) (V:=rank base) (B:=B) (n:=n) hp pr below pos cost
  rcases test with h|h|h|h
  · obtain ⟨k,hk⟩:=coordinates (q:=q) (M:=4096) (N:=27) (r:=82936) (by decide) (by decide) h tr
    change q=82936+110592*k at hk
    have room' : value (995232,1327104) k≤rank base B := by
      change 995232+1327104*k≤_; rw [hk] at room; linarith only [room]
    have lhs : value (884651,1179648) k=16*((2*q+1)/3)-5 := by dsimp only [value];clear * -hk;omega
    have hit := sound hp pr below pay p0 _ _ _ k room' ok0
    rw [lhs] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit
  · obtain ⟨k,hk⟩:=coordinates (q:=q) (M:=131072) (N:=27) (r:=359416) (by decide) (by decide) h tr
    change q=359416+3538944*k at hk
    have room' : value (4312992,42467328) k≤rank base B := by
      change 4312992+42467328*k≤_; rw [hk] at room; linarith only [room]
    have lhs : value (3833771,37748736) k=16*((2*q+1)/3)-5 := by dsimp only [value];clear * -hk;omega
    have hit := sound hp pr below pay p1 _ _ _ k room' ok1
    rw [lhs,show value (359416,3538944) k=q from hk.symm] at hit
    exact hit.trans fund
  · obtain ⟨k,hk⟩:=coordinates (q:=q) (M:=549755813888) (N:=27) (r:=14843406974968) (by decide) (by decide) h tr
    change q=14843406974968+14843406974976*k at hk
    have room' : value (178120883699616,178120883699712) k≤rank base B := by
      change 178120883699616+178120883699712*k≤_; rw [hk] at room; linarith only [room]
    have lhs : value (158329674399659,158329674399744) k=16*((2*q+1)/3)-5 := by dsimp only [value];clear * -hk;omega
    have hit := sound hp pr below pay p2 _ _ _ k room' ok2
    rw [lhs] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit
  · obtain ⟨k,hk⟩:=coordinates (q:=q) (M:=16777216) (N:=27) (r:=167772160) (by decide) (by decide) h tr
    change q=167772160+452984832*k at hk
    have room' : value (2013265920,5435817984) k≤rank base B := by
      change 2013265920+5435817984*k≤_; rw [hk] at room; linarith only [room]
    have lhs : value (1789569707,4831838208) k=16*((2*q+1)/3)-5 := by dsimp only [value];clear * -hk;omega
    have hit := sound hp pr below pay p3 _ _ _ k room' ok3
    rw [lhs] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit

private theorem ordinary {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {a q v : ℕ}
    (qf : q=3*a+1) (vf : v=9*a+2) : (P v↔P (8*((2*q+1)/3)-5)) ∧
    (P (16*q-5)↔P (81*a+20)) ∧ (P (6*v+1)↔P (81*a+20)) := by
  have lhs : P (16*a+3)↔P (4*v) := by
    have h := shortcutIterate_add_pow 2 3 (4*a)
    rw [show shortcutStep^[2] 3=8 by decide,show shortcutSlope 2 3=9 by decide] at h
    exact labels hp (show shortcutStep^[2] (16*a+3)=4*v by
      rw [show 16*a+3=3+2^2*(4*a) by omega,h];omega)
  have rhs := labels hp (shortcutFork_halvings 2 v)
  have source : 8*((2*q+1)/3)-5=16*a+3 := by omega
  have mid : P (16*q-5)↔P (81*a+20) := by
    have eq:=shortcutIterate_add_pow 4 11 (3*a)
    rw [show shortcutStep^[4] 11=20 by decide,show shortcutSlope 4 11=27 by decide] at eq
    exact labels hp (show shortcutStep^[4] (16*q-5)=81*a+20 by
      rw [show 16*q-5=11+2^4*(3*a) by omega,eq];omega)
  have fin : shortcutStep (6*v+1)=81*a+20 := by
    have m:=shortcutIterate_add_pow 1 1 (3*v)
    rw [show shortcutStep^[1] 1=2 by decide,show shortcutSlope 1 1=3 by decide,Function.iterate_one] at m
    rw [show 6*v+1=1+2^1*(3*v) by omega,m];omega
  rw [source]
  exact ⟨(lhs.trans rhs).symm,mid,(hp _).trans (Iff.of_eq (congrArg P fin))⟩

/-- This comparison is at the original parent's rank; only its signed parameter changes. -/
theorem comparison {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+256*v) (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    let q := (v+1)/3
    let t := parameter q
    (P (16*t-5)↔P 1) ∧ ((P (2^d*u)↔P (9*(2^d*u)-1)) ↔ (P (8*t-5)↔P (16*t-5))) := by
  let q := (v+1)/3
  let a := (q-1)/3
  change (P (16*parameter q-5)↔P 1) ∧ ((P (2^d*u)↔P (9*(2^d*u)-1))↔_)
  obtain ⟨pa,pu,vf,_⟩ := TriplingClockEightMiddleSandwich.sites hp hb odd adm phase region shape below
  change P a↔P 1 at pa
  change P (81*a+20)↔P 1 at pu
  change v=9*a+2 at vf
  have qf : q=3*a+1 := by dsimp only [q] at *; omega
  have coord : 3*q=v+1 := by omega
  have pos : 0<u := by by_contra! h; rw [show u=0 by omega,Nat.mul_zero] at shape; omega
  have pv := Nat.odd_iff.mp odd
  have foot := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (bounds hb _).1)
  have trits : (q%243=73 ∨ q%243=208 ∨ q%243=181 ∨ q%243=19) ∧ 12*q≤2^d*u := by
    rcases (show (d=1 ∧ D=4) ∨ (d=2 ∧ D=4) ∨ (d=2 ∧ D=5) ∨ (d=3 ∧ D=5) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at adm shape ⊢
    · have uk : u=2993+4608*(u/4608) := by clear * -pv adm shape;omega
      clear * -uk coord shape
      omega
    · have uk : u=1969+4608*(u/4608) := by clear * -pv adm shape;omega
      clear * -uk coord shape
      omega
    · have uk : u=1339+4608*(u/4608) := by clear * -pv adm shape;omega
      clear * -uk coord shape
      omega
    · have uk : u=827+4608*(u/4608) := by clear * -pv adm shape;omega
      clear * -uk coord shape
      omega

  obtain ⟨res,fee⟩:=trits
  have tr : q%27=19 := by clear * -res;rcases res with h|h|h|h <;> omega
  have qr : q%2=0 := by clear * -coord pv;omega
  have pqq := (TriplingClockEightFundedBase.sites hp hb odd adm phase region shape below).2.1
  change P q↔P 1 at pqq
  have hi := triplingUpperHalving_upperLabel hp (h:=d) (d:=D) (g:=8) pos (by decide) phase shape
  have lo := (labels hp (shortcutFork_halvings d u)).trans (TriplingClockEightPairReduction.middle_labels hp region shape coord)
  have org := iff_congr lo hi
  have ⟨alt,top,native⟩ := ordinary hp qf vf
  by_cases h : Shift q
  · rw [parameter,ite_eq_left h]
    have paid := shifted hp hb tr (fee.trans foot) pqq h below
    exact ⟨paid,org.trans (Iff.comm.trans (iff_congr alt (pqq.trans paid.symm)))⟩
  · rw [parameter,ite_eq_right h]
    let c:=2*q-1
    have cp : c+1=2*q := by dsimp [c];clear * -tr;omega
    have plus : c%4782969≠1 := by clear * -res cp;rcases res with r|r|r|r <;> omega
    have minus : c%4782969≠4782952 := by clear * -res cp;rcases res with r|r|r|r <;> omega
    have mask : c%8192≠2031 ∧ c%262144≠194543 ∧ c%1099511627776≠1099511627759 ∧ c%1099511627776≠1099511627775 := by
      unfold Shift at h;clear * -cp h;omega
    have cost := safe hb (c:=c) (by clear * -qr cp;omega) plus minus mask.1 mask.2.1 mask.2.2.1 mask.2.2.2
    have gate := below c (by clear * -tr cp;omega) (by clear * -tr cp;omega) (cost.trans_lt
      ((show 6*c<12*q by clear * -cp;omega).trans_le (fee.trans foot)))
    have link := TriplingClockEightThirdSigned.signed_at_gate hp coord gate
    exact ⟨top.trans pu,org.trans (Iff.comm.trans ((iff_congr Iff.rfl (pqq.trans (native.trans pu).symm)).trans link))⟩

#print axioms comparison
end CollatzConjecture.TriplingClockEightMiddleSigned
