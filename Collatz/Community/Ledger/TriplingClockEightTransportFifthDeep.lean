import Collatz.Community.Ledger.TriplingClockEightTransportContract
import Collatz.Community.Ledger.TriplingClockEightSeventeenShelves
import Collatz.Community.Ledger.TriplingClockEightWeakDeep
import Collatz.Community.Ledger.TriplingClockEightWeakPriceFacts
import Collatz.Community.Ledger.TriplingClockEightMiddleSigned
import Collatz.Community.Ledger.TriplingClockTenHalfParent

/-! The depth-two, exponent-five comparison at the capped clock-eight rank.
The deep residue uses the inherited doubled parent budget. -/
namespace CollatzConjecture.TriplingClockEightTransportFifth.Deep
open TriplingAffineRoute TriplingAffinePairRoute TriplingAffinePriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private even_price from Collatz.Community.Ledger.TriplingClockTenHalfParent
open private low_high from Collatz.Community.Ledger.TriplingClockTenEvenReceiver
open private regular_price from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

open private poleLower poleUpper eLower eUpper aLower aUpper gLower gUpper bLower bUpper from Collatz.Community.Ledger.TriplingClockEightWeakDeep
private theorem poleLower_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule poleLower (234901173484, 417942208512) (18581049855, 33059881728) (1, 0)=true := by
  exact ctx.cert.checkDeep0

private theorem poleUpper_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule poleUpper (234901173484, 417942208512) (55743149567, 99179645184) (1, 0)=true := by
  exact ctx.cert.checkDeep1

private theorem eLower_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule eLower (226540, 2359296) (84952, 884736) (1, 0)=true := by
  exact ctx.cert.checkDeep2

private theorem eUpper_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule eUpper (226540, 2359296) (764567, 7962624) (17919, 186624)=true := by
  exact ctx.cert.checkDeep3

private theorem aLower_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule aLower (226540, 2359296) (169903, 1769472) (17919, 186624)=true := by
  exact ctx.cert.checkDeep4

private theorem aUpper_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule aUpper (226540, 2359296) (169903, 1769472) (161275, 1679616)=true := by
  exact ctx.cert.checkDeep5

private theorem gLower_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule gLower (226540, 2359296) (254854, 2654208) (53759, 559872)=true := by
  exact ctx.cert.checkDeep6

private theorem gUpper_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule gUpper (226540, 2359296) (2293685, 23887872) (161275, 1679616)=true := by
  exact ctx.cert.checkDeep7

private theorem bLower_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule bLower (226540, 2359296) (226540, 2359296) (17920, 186624)=true := by
  exact ctx.cert.checkDeep8

private theorem bUpper_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule bUpper (226540, 2359296) (2038859, 21233664) (53759, 559872)=true := by
  exact ctx.cert.checkDeep9

private theorem pole_crt {e k j : ℕ} (ek:e=2008+6912*k) (off:e%4782969=4782952) (kj:k=12+128*j) :
    k=12744204+22674816*(k/22674816) := by omega

/-- On the full deep ray G is admitted and its upper arm is funded.
The parent comparison is equivalent to the comparison at G at the original rank. -/
private theorem reduction {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v q : ℕ} (odd : Odd v)
    (adm : (4*u)%9=1) (shape : 243*u=1+256*v) (coord : 3*q=v+1) (deep : 256∣q)
    (below : TriplingAgreementBelowWith (ctx.V) P (4*u)) :
    let G:=(128*q-74)/9
    let E:=(128*q-56)/27
    (P (q-1)↔P 1) ∧ (P (9*q-5)↔P 1) ∧ (P (9*G-1)↔P 1) ∧
      (P G↔P v) ∧ 9*G+74=128*q ∧ G%9=1 ∧ 8*G+28=9*(4*u) ∧
      ((P (4*u)↔P (9*(4*u)-1))↔(P G↔P (9*G-1))) ∧
      (E%4782969=4782952 → (P (4*u)↔P (9*(4*u)-1))) := by
  let G:=(128*q-74)/9
  let E:=(128*q-56)/27
  let A:=(256*q-139)/27
  let j:=(u/4608)/128
  let k:=u/4608
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have kj:k=12+128*j := by change k=12+128*(k/128);clear * -qk deep;omega
  have floor:4*u≤ctx.V (4*u):= (extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  have pr:=ctx.price
  have pay:=fun n pos fee => ctx.pay (P:=P)  (B:=4*u) (n:=n) hp below pos fee
  have cost:value (226540, 2359296) j≤ctx.V (4*u) := by change 226540+2359296*j≤_;exact ((show _=4*u by clear * -uk kj;omega).le.trans floor)
  have eq_b:value (226540, 2359296) j=4*u := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_e:value (84952, 884736) j=E := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_qe:value (764567, 7962624) j=9*E-1 := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_q:value (17920, 186624) j=q := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_qm:value (17919, 186624) j=q-1 := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_a:value (169903, 1769472) j=A := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_nine:value (161275, 1679616) j=9*q-5 := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_g:value (254854, 2654208) j=G := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_qg:value (2293685, 23887872) j=9*G-1 := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_v:value (53759, 559872) j=v := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_one:value (1, 0) j=1 := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eq_ub:value (2038859, 21233664) j=9*(4*u)-1 := by dsimp only [value,G,E,A];clear * -qk uk kj coord;omega
  have eLowerHit := sound hp pr below pay eLower _ _ _ j cost (eLower_ok ctx)
  rw [eq_e,eq_one] at eLowerHit
  have eUpperHit := sound hp pr below pay eUpper _ _ _ j cost (eUpper_ok ctx)
  rw [eq_qe,eq_qm] at eUpperHit
  have aLowerHit := sound hp pr below pay aLower _ _ _ j cost (aLower_ok ctx)
  rw [eq_a,eq_qm] at aLowerHit
  have aUpperHit := sound hp pr below pay aUpper _ _ _ j cost (aUpper_ok ctx)
  rw [eq_a,eq_nine] at aUpperHit
  have gLowerHit := sound hp pr below pay gLower _ _ _ j cost (gLower_ok ctx)
  rw [eq_g,eq_v] at gLowerHit
  have gUpperHit := sound hp pr below pay gUpper _ _ _ j cost (gUpper_ok ctx)
  rw [eq_qg,eq_nine] at gUpperHit
  have bLowerHit := sound hp pr below pay bLower _ _ _ j cost (bLower_ok ctx)
  rw [eq_b,eq_q] at bLowerHit
  have bUpperHit := sound hp pr below pay bUpper _ _ _ j cost (bUpper_ok ctx)
  rw [eq_ub,eq_v] at bUpperHit
  have eprice (off:E%4782969≠4782952) : ctx.V E≤E := by
    have eq : E=2*(E/2) := by dsimp only [E];clear * -qk;omega
    have ek : E=2008+6912*k := by dsimp only [E];clear * -qk;omega
    have prior:=regular_price hb (q:=E/2) (by clear * -ek;omega) (by clear * -ek;omega)
      (by clear * -ek;omega) (eq ▸ off)
    rw [←eq] at prior
    simpa only [ctx.direct E (by clear * -ek;omega), TriplingClockEightOnePriceBank.off base (by clear * -ek;omega : E%9216≠550), TriplingClockEightThirdPriceBank.off base (by clear * -ek;omega : E%4608≠2323),
      TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -ek;omega : E%2359296≠226540),
      TriplingClockNineZeroPriceBank.rank_eq_of_off base (by clear * -ek;omega : E%9216≠19),
      TriplingClockNineWeakPriceBank.rank,TriplingClockTenPolePriceBank.rank,
      TriplingClockTwelvePriceBank.raiseRank,ite_eq_right (by clear * -ek;omega : E%20266198323167232≠5912132844161260),
      ite_eq_right (by clear * -ek;omega : E%9795520512≠5385623059)] using prior
  have pole (off:E%4782969=4782952) : (P (q-1)↔P 1) ∧ (P v↔P 1) := by
    let t:=k/22674816
    have ek : E=2008+6912*k := by dsimp only [E];clear * -qk;omega
    have kt:k=12744204+22674816*t := pole_crt ek off kj
    have pcost:value (234901173484, 417942208512) t≤ctx.V (4*u) := by change 234901173484+417942208512*t≤_;exact ((show _=4*u by clear * -uk kt;omega).le.trans floor)
    have poleLowerHit:=sound hp pr below pay poleLower _ _ _ t pcost (poleLower_ok ctx)
    rw [show value (18581049855, 33059881728) t=q-1 by dsimp only [value];clear * -qk kt coord;omega] at poleLowerHit
    have poleUpperHit:=sound hp pr below pay poleUpper _ _ _ t pcost (poleUpper_ok ctx)
    rw [show value (55743149567, 99179645184) t=v by dsimp only [value];clear * -qk kt coord;omega] at poleUpperHit
    exact ⟨by simpa only [value,zero_mul,Nat.add_zero] using poleLowerHit, by simpa only [value,zero_mul,Nat.add_zero] using poleUpperHit⟩
  have qm:P (q-1)↔P 1 := by
    by_cases off:E%4782969=4782952
    · exact (pole off).1
    have gate:=below E (by dsimp only [E];clear * -qk;omega) (by dsimp only [E];clear * -qk;omega)
      ((eprice off).trans_lt ((show E<4*u by dsimp only [E];clear * -qk uk;omega).trans_le floor))
    exact eUpperHit.symm.trans (gate.symm.trans eLowerHit)
  have nine:=aUpperHit.symm.trans (aLowerHit.trans qm)
  have paidQ:=gUpperHit.trans nine
  have qf : 2^8*(q/256)=q := by norm_num;clear * -qk kj;omega
  have pq : P q↔P 1 := by
    have h:=labels hp (shortcutFork_halvings 8 (q/256))
    rw [qf] at h
    exact h.trans (ctx.pay hp below (by clear * -qk kj;omega)
      ((show 38*(q/256)<4*u by clear * -qk uk kj;omega).trans_le floor))
  have lower:=bLowerHit.trans pq
  have orig : (P (4*u)↔P (9*(4*u)-1)) ↔ (P G↔P (9*G-1)) := by
    exact ⟨fun h => gLowerHit.trans (bUpperHit.symm.trans (h.symm.trans (lower.trans paidQ.symm))),
      fun h => lower.trans (paidQ.symm.trans (h.symm.trans (gLowerHit.trans bUpperHit.symm)))⟩
  have gformula:9*G+74=128*q := by dsimp only [G];clear * -qk;omega
  have gadm:G%9=1 := by dsimp only [G];clear * -qk;omega
  have gb:8*G+28=9*(4*u) := by dsimp only [G];clear * -qk uk;omega
  exact ⟨qm,nine,paidQ,gLowerHit,gformula,gadm,gb,orig,
    fun off => lower.trans ((pole off).2.symm.trans bUpperHit.symm)⟩

theorem agreement {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v q : ℕ} (odd : Odd v)
    (adm : (4*u)%9=1) (shape : 243*u=1+256*v) (coord : 3*q=v+1) (deep : 256∣q)
    (below : TriplingAgreementBelowWith (ctx.V) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  let G:=(128*q-74)/9
  obtain ⟨_,_,_,_,formula,gadm,parent,compare,_⟩:=reduction ctx hp hb odd adm shape coord deep below
  change 9*G+74=128*q at formula
  change G%9=1 at gadm
  change 8*G+28=9*(4*u) at parent
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*(u/4608) := by clear * -ov shape adm;omega
  have qk:q=424+1458*(u/4608) := by clear * -uk shape coord;omega
  have gk:G=6022+20736*(u/4608) := by clear * -formula qk;omega
  have pr0:=even_price hb (n:=G) (by clear * -gk;omega) (by clear * -gk;omega)
    (by clear * -gk;omega) (by clear * -gk;omega) (by clear * -gk;omega)
  have gprice:ctx.V G≤G := by
    simpa only [ctx.direct G (by clear * -gk;omega), TriplingClockEightOnePriceBank.off base (by clear * -gk;omega : G%9216≠550), TriplingClockEightThirdPriceBank.off base (by clear * -gk;omega : G%4608≠2323),
      TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -gk;omega : G%2359296≠226540),
      TriplingClockNineZeroPriceBank.rank_eq_of_off base (by clear * -gk;omega : G%9216≠19),
      TriplingClockNineWeakPriceBank.rank,TriplingClockTenPolePriceBank.rank,
      TriplingClockTwelvePriceBank.raiseRank,
      ite_eq_right (by clear * -gk;omega : G%20266198323167232≠5912132844161260),
      ite_eq_right (by clear * -gk;omega : G%9795520512≠5385623059)] using pr0
  have room:=(TriplingClockEightWeakPriceBank.marked base (n:=4*u) (by clear * -uk qk deep;omega)).trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))
  apply compare.mpr
  exact below G (by clear * -gk;omega) gadm
    (gprice.trans_lt ((show G<2*(4*u) by clear * -gk uk;omega).trans_le room))
#print axioms agreement
end CollatzConjecture.TriplingClockEightTransportFifth.Deep
