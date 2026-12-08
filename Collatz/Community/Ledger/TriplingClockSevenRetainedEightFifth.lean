import Collatz.Community.Ledger.TriplingClockSevenRetainedEightBooks
import Collatz.Community.Ledger.TriplingClockSevenFourthIntervalBank
import Collatz.Community.Ledger.TriplingClockEightSeventeenShelves
import Collatz.Community.Ledger.TriplingClockEightWeakDeep
import Collatz.Community.Ledger.TriplingClockEightWeakPriceFacts
import Collatz.Community.Ledger.TriplingClockEightMiddleSigned
import Collatz.Community.Ledger.TriplingClockTenHalfParent

/-! The depth-two, exponent-five comparison at the capped clock-eight rank.
The deep residue uses the inherited doubled parent budget. -/
namespace CollatzConjecture.TriplingClockSevenRetainedEightFifth.Deep
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockSevenFourthPriceBank TriplingClockSevenFourthIntervalBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private even_price from Collatz.Community.Ledger.TriplingClockTenHalfParent
open private low_high from Collatz.Community.Ledger.TriplingClockTenEvenReceiver
open private regular_price from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

open private poleLower poleUpper eLower eUpper aLower aUpper gLower gUpper bLower bUpper from Collatz.Community.Ledger.TriplingClockEightWeakDeep
private theorem poleLower_ok : accepts rule poleLower (234901173484, 417942208512) (18581049855, 33059881728) (1, 0)=true := by decide +kernel

private theorem poleUpper_ok : accepts rule poleUpper (234901173484, 417942208512) (55743149567, 99179645184) (1, 0)=true := by decide +kernel

private theorem eLower_ok : accepts rule eLower (226540, 2359296) (84952, 884736) (1, 0)=true := by decide +kernel

private theorem eUpper_ok : accepts rule eUpper (226540, 2359296) (764567, 7962624) (17919, 186624)=true := by decide +kernel

private theorem aLower_ok : accepts rule aLower (226540, 2359296) (169903, 1769472) (17919, 186624)=true := by decide +kernel

private theorem aUpper_ok : accepts rule aUpper (226540, 2359296) (169903, 1769472) (161275, 1679616)=true := by decide +kernel

private theorem gLower_ok : accepts rule gLower (226540, 2359296) (254854, 2654208) (53759, 559872)=true := by decide +kernel

private theorem gUpper_ok : accepts rule gUpper (226540, 2359296) (2293685, 23887872) (161275, 1679616)=true := by decide +kernel

private theorem bLower_ok : accepts rule bLower (226540, 2359296) (226540, 2359296) (17920, 186624)=true := by decide +kernel

private theorem bUpper_ok : accepts rule bUpper (226540, 2359296) (2038859, 21233664) (53759, 559872)=true := by decide +kernel

private theorem pole_crt {e k j : ℕ} (ek:e=2008+6912*k) (off:e%4782969=4782952) (kj:k=12+128*j) :
    k=12744204+22674816*(k/22674816) := by omega

/-- On the full deep ray G is admitted and its upper arm is funded.
The parent comparison is equivalent to the comparison at G at the original rank. -/
private theorem reduction {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v q : ℕ} (odd : Odd v)
    (adm : (4*u)%9=1) (shape : 243*u=1+256*v) (coord : 3*q=v+1) (deep : 256∣q)
    (below : TriplingAgreementBelowWith (rank base) P (4*u)) :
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
  have floor:4*u≤rank base (4*u):= (extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  have pr:=prices hb
  have pay:=fun n pos fee => initial_interval (P:=P) (V:=rank base) (B:=4*u) (n:=n) hp pr below pos fee
  have cost:value (226540, 2359296) j≤rank base (4*u) := by change 226540+2359296*j≤_;exact ((show _=4*u by clear * -uk kj;omega).le.trans floor)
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
  have eLowerHit := sound hp pr below pay eLower _ _ _ j cost eLower_ok
  rw [eq_e,eq_one] at eLowerHit
  have eUpperHit := sound hp pr below pay eUpper _ _ _ j cost eUpper_ok
  rw [eq_qe,eq_qm] at eUpperHit
  have aLowerHit := sound hp pr below pay aLower _ _ _ j cost aLower_ok
  rw [eq_a,eq_qm] at aLowerHit
  have aUpperHit := sound hp pr below pay aUpper _ _ _ j cost aUpper_ok
  rw [eq_a,eq_nine] at aUpperHit
  have gLowerHit := sound hp pr below pay gLower _ _ _ j cost gLower_ok
  rw [eq_g,eq_v] at gLowerHit
  have gUpperHit := sound hp pr below pay gUpper _ _ _ j cost gUpper_ok
  rw [eq_qg,eq_nine] at gUpperHit
  have bLowerHit := sound hp pr below pay bLower _ _ _ j cost bLower_ok
  rw [eq_b,eq_q] at bLowerHit
  have bUpperHit := sound hp pr below pay bUpper _ _ _ j cost bUpper_ok
  rw [eq_ub,eq_v] at bUpperHit
  have eprice (off:E%4782969≠4782952) : rank base E≤E := by
    have eq : E=2*(E/2) := by dsimp only [E];clear * -qk;omega
    have ek : E=2008+6912*k := by dsimp only [E];clear * -qk;omega
    have prior:=regular_price hb (q:=E/2) (by clear * -ek;omega) (by clear * -ek;omega)
      (by clear * -ek;omega) (eq ▸ off)
    rw [←eq] at prior
    simpa only [TriplingClockSevenFourthPriceBank.off base (by clear * -ek;omega : E%9216≠3268), TriplingClockEightOnePriceBank.off base (by clear * -ek;omega : E%9216≠550), TriplingClockEightThirdPriceBank.off base (by clear * -ek;omega : E%4608≠2323),
      TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -ek;omega : E%2359296≠226540),
      TriplingClockNineZeroPriceBank.rank_eq_of_off base (by clear * -ek;omega : E%9216≠19),
      TriplingClockNineWeakPriceBank.rank,TriplingClockTenPolePriceBank.rank,
      TriplingClockTwelvePriceBank.raiseRank,ite_eq_right (by clear * -ek;omega : E%20266198323167232≠5912132844161260),
      ite_eq_right (by clear * -ek;omega : E%9795520512≠5385623059)] using prior
  have pole (off:E%4782969=4782952) : (P (q-1)↔P 1) ∧ (P v↔P 1) := by
    let t:=k/22674816
    have ek : E=2008+6912*k := by dsimp only [E];clear * -qk;omega
    have kt:k=12744204+22674816*t := pole_crt ek off kj
    have pcost:value (234901173484, 417942208512) t≤rank base (4*u) := by change 234901173484+417942208512*t≤_;exact ((show _=4*u by clear * -uk kt;omega).le.trans floor)
    have poleLowerHit:=sound hp pr below pay poleLower _ _ _ t pcost poleLower_ok
    rw [show value (18581049855, 33059881728) t=q-1 by dsimp only [value];clear * -qk kt coord;omega] at poleLowerHit
    have poleUpperHit:=sound hp pr below pay poleUpper _ _ _ t pcost poleUpper_ok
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
    exact h.trans (initial_interval hp pr below (by clear * -qk kj;omega)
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

theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v q : ℕ} (odd : Odd v)
    (adm : (4*u)%9=1) (shape : 243*u=1+256*v) (coord : 3*q=v+1) (deep : 256∣q)
    (below : TriplingAgreementBelowWith (rank base) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  let G:=(128*q-74)/9
  obtain ⟨_,_,_,_,formula,gadm,parent,compare,_⟩:=reduction hp hb odd adm shape coord deep below
  change 9*G+74=128*q at formula
  change G%9=1 at gadm
  change 8*G+28=9*(4*u) at parent
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*(u/4608) := by clear * -ov shape adm;omega
  have qk:q=424+1458*(u/4608) := by clear * -uk shape coord;omega
  have gk:G=6022+20736*(u/4608) := by clear * -formula qk;omega
  have pr0:=even_price hb (n:=G) (by clear * -gk;omega) (by clear * -gk;omega)
    (by clear * -gk;omega) (by clear * -gk;omega) (by clear * -gk;omega)
  have gprice:rank base G≤G := by
    simpa only [TriplingClockSevenFourthPriceBank.off base (by clear * -gk;omega : G%9216≠3268), TriplingClockEightOnePriceBank.off base (by clear * -gk;omega : G%9216≠550), TriplingClockEightThirdPriceBank.off base (by clear * -gk;omega : G%4608≠2323),
      TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -gk;omega : G%2359296≠226540),
      TriplingClockNineZeroPriceBank.rank_eq_of_off base (by clear * -gk;omega : G%9216≠19),
      TriplingClockNineWeakPriceBank.rank,TriplingClockTenPolePriceBank.rank,
      TriplingClockTwelvePriceBank.raiseRank,
      ite_eq_right (by clear * -gk;omega : G%20266198323167232≠5912132844161260),
      ite_eq_right (by clear * -gk;omega : G%9795520512≠5385623059)] using pr0
  have room:=(TriplingClockEightWeakPriceBank.marked base (n:=4*u) (by clear * -uk qk deep;omega)).trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))
  apply compare.mpr
  exact below G (by clear * -gk;omega) gadm
    (gprice.trans_lt ((show G<2*(4*u) by clear * -gk uk;omega).trans_le room))
#print axioms agreement
end CollatzConjecture.TriplingClockSevenRetainedEightFifth.Deep

/-! Full clock-eight agreement at depth two and exponent five under the
rank that doubles the deep physical progression. Every purchase uses the
original parent in the new rank. -/
namespace CollatzConjecture.TriplingClockSevenRetainedEightFifth
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockSevenFourthPriceBank TriplingClockSevenFourthIntervalBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private low_high from Collatz.Community.Ledger.TriplingClockTenEvenReceiver
open private weak triple_odd from Collatz.Community.Ledger.TriplingClockEightFundedBase
open private raw positiveIndex negativeIndex eMinusIndex positive negative direct target neighborM neighborH
  ePriceLo ePriceUp eExceptLow eExceptHigh phaseCell getPhase shortBook from Collatz.Community.Ledger.TriplingClockEightSeventeenShelves
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

private theorem site {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    (P (((v+1)/3-1)/3)↔P 1) ∧ (P q↔P 1) := by
  let k:=u/4608
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have ak:((v+1)/3-1)/3=141+486*k := by clear * -coord qk;omega
  have floor:4*u≤rank base (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  have pass:accepts rule weak (5356,18432) (141,486) (1,0)=true:=by decide +kernel
  have a0:=sound hp (prices hb) below (fun n pos fee=>initial_interval hp (prices hb) below pos fee)
    weak _ _ _ k ((show value (5356,18432) k=4*u by dsimp only [value];clear * -uk;omega).le.trans floor) pass
  have a:P (141+486*k)↔P 1:=by simpa only [value,zero_mul,Nat.add_zero] using a0
  exact ⟨ak ▸ a,(triple_odd hp (show q=3*(141+486*k)+1 by clear * -qk;omega)
    (Nat.odd_iff.mpr (by clear * -k;omega))).trans a⟩

private theorem current {base:ℕ→ℕ} (hb:TriplingRaisedWeightCompatible base) {n:ℕ}
    (dy:n%16=2∨n%16=8) (bin:n%1099511627776≠1099511627768)
    (tr:n%4782969≠1) (tm:n%4782969≠4782952) : rank base n≤n := by
  rw [TriplingClockSevenFourthPriceBank.off base (by clear * -dy;omega), TriplingClockEightOnePriceBank.off base (by clear * -dy;omega), TriplingClockEightThirdPriceBank.off base (by clear * -dy;omega), TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -dy;omega)]
  exact raw hb dy bin tr tm

private theorem ePriceLo_ok : accepts rule ePriceLo (5356, 36864) (2008, 13824) (111, 768)=true := by decide +kernel

private theorem ePriceUp_ok : accepts rule ePriceUp (5356, 36864) (18071, 124416) (423, 2916)=true := by decide +kernel

private theorem eExceptLow_ok : accepts rule eExceptLow (6339028204, 6530347008) (501427035, 516560652) (1, 0)=true := by decide +kernel

private theorem eExceptHigh_ok : accepts rule eExceptHigh (6339028204, 6530347008) (1504281107, 1549681956) (1, 0)=true := by decide +kernel

private theorem original {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    ((P (4*u)↔P (9*(4*u)-1)) ↔ (P v↔P 1)) := by
  have pq:=(site hp hb odd adm shape coord below).2
  have pos:0<u:=by clear * -shape;omega
  have upper:=triplingUpperHalving_upperLabel (h:=2) (d:=5) (g:=8) hp pos (by decide) (by decide) shape
  have lower:=(labels hp (shortcutFork_halvings 2 u)).trans (TriplingClockEightPairReduction.middle_labels hp (Or.inr rfl) shape coord)
  change P (4*u)↔P q at lower
  change P (9*(4*u)-1)↔P v at upper
  exact (iff_congr (lower.trans pq) upper).trans Iff.comm

/-- Throughout 4∣q the lower native grade is funded at the physical parent.
The exceptional ternary charge also funds v directly. -/
private theorem lower {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1) (four:4∣q)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    (P (q-1)↔P 1) ∧ (((128*q-56)/27)%4782969=4782952 → (P v↔P 1)) := by
  let k:=u/4608
  let j:=k/2
  let e:=2008+6912*k
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have kj:k=2*j := by dsimp only [j];clear * -qk four;omega
  have floor:4*u≤rank base (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  have pr:=prices hb
  have pay:=fun n pos fee => initial_interval (P:=P) (V:=rank base) (B:=4*u) (n:=n) hp pr below pos fee
  rw [show (128*q-56)/27=e by dsimp only [e];clear * -qk;omega]
  by_cases off:e%4782969=4782952
  · obtain ⟨t,kt⟩:=eMinusIndex (x:=e) rfl (by clear * -kj;omega) off
    have pc:value (6339028204, 6530347008) t≤rank base (4*u) := by
      change 6339028204+6530347008*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have eExceptLowHit:=sound hp pr below pay eExceptLow _ _ _ t pc eExceptLow_ok
    rw [show value (501427035, 516560652) t=q-1 by dsimp only [value];clear * -qk kt coord;omega] at eExceptLowHit
    have eExceptHighHit:=sound hp pr below pay eExceptHigh _ _ _ t pc eExceptHigh_ok
    rw [show value (1504281107, 1549681956) t=v by dsimp only [value];clear * -qk kt coord;omega] at eExceptHighHit
    exact ⟨by simpa only [value,zero_mul,Nat.add_zero] using eExceptLowHit,fun _ => by
      simpa only [value,zero_mul,Nat.add_zero] using eExceptHighHit⟩
  refine ⟨?_,fun contra => False.elim (off contra)⟩
  have cost:value (5356, 36864) j≤rank base (4*u) := by
    change 5356+36864*j≤_
    exact (show _=4*u by clear * -uk kj;omega).le.trans floor
  have ePriceLoHit:=sound hp pr below pay ePriceLo _ _ _ j cost ePriceLo_ok
  rw [show value (2008, 13824) j=e by dsimp only [value,e];clear * -kj;omega,
    show value (111, 768) j=111+384*k by dsimp only [value];clear * -qk kj;omega] at ePriceLoHit
  have ePriceUpHit:=sound hp pr below pay ePriceUp _ _ _ j cost ePriceUp_ok
  rw [show value (18071, 124416) j=9*e-1 by dsimp only [value,e];clear * -kj;omega,
    show value (423, 2916) j=q-1 by dsimp only [value];clear * -qk kj;omega] at ePriceUpHit
  have price:=current hb (n:=e) (Or.inr (by dsimp only [e];clear * -k;omega)) (by dsimp only [e];clear * -k;omega)
    (by dsimp only [e];clear * -k;omega) off
  have gate:=below e (by dsimp only [e];clear * -k;omega) (by dsimp only [e];clear * -k;omega)
    (price.trans_lt ((show e<4*u by dsimp only [e];clear * -uk;omega).trans_le floor))
  have small:=pay (111+384*k) (by clear * -k;omega) ((show 38*(111+384*k)<4*u by clear * -uk;omega).trans_le floor)
  exact ePriceUpHit.symm.trans (gate.symm.trans (ePriceLoHit.trans small))

/-- The native residue-three phase settles this whole row already from height two. -/
private theorem agreement_of_phase {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q h w:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1) (four:4∣q)
    (fac:q=2^h*w) (ow:Odd w) (sign:(3^h*w)%4=3)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  apply (original hp hb odd adm shape coord below).mpr
  have fn:=(low_high hp fac ow sign).1
  rw [show 3*q-1=v by clear * -coord;omega] at fn
  exact fn.trans (lower hp hb odd adm shape coord four below).1
/-- A single negative-eight comparison pays the negative-seventeen site
at native heights five, six and seven. -/
private theorem firstShelf {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {q B:ℕ} (qpos:0<q) (tr:q%27=19)
    (wallet:81*B+340=1024*q) (deep:32∣q) (cap:¬256∣q)
    (half:P (q/2-1)↔P 1) (below:TriplingAgreementBelowWith (rank base) P B) : P (18*q-17)↔P 1 := by
  let F:=9*q-8
  let j:=q/32-1
  have qj:q=32+32*j:=by dsimp only [j];clear * -qpos deep;omega
  have p:=current hb (n:=F) (Or.inr (by dsimp only [F];clear * -qj;omega))
    (by dsimp only [F];clear * -qpos cap;omega)
    (by dsimp only [F];clear * -tr;omega) (by dsimp only [F];clear * -tr;omega)
  have floor:B≤rank base B:=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  have gate:=below F (by dsimp only [F];clear * -qj;omega) (by dsimp only [F];clear * -qj;omega)
    (p.trans_lt ((show F<B by dsimp only [F];clear * -wallet qj;omega).trans_le floor))
  have low:accepts rule (.join (decode "HHH") (decode "OO")) (1,0) (280,288) (15,16)=true:=by decide +kernel
  have high:accepts rule (.join (decode "OOOHH") (decode "OOOOHO")) (1,0) (2519,2592) (559,576)=true:=by decide +kernel
  have small:value (1,0) j≤rank base B:=by change 1+0*j≤_;exact (show 1+0*j≤B by clear * -wallet qj;omega).trans floor
  have pay:=fun n pos fee=>initial_interval (P:=P) (V:=rank base) (B:=B) (n:=n) hp (prices hb) below pos fee
  have lh:=sound hp (prices hb) below pay _ _ _ _ j small low
  have uh:=sound hp (prices hb) below pay _ _ _ _ j small high
  rw [show value (280,288) j=F by dsimp only [value,F];clear * -qj;omega,
    show value (15,16) j=q/2-1 by dsimp only [value];clear * -qj;omega] at lh
  rw [show value (2519,2592) j=9*F-1 by dsimp only [value,F];clear * -qj;omega,
    show value (559,576) j=18*q-17 by dsimp only [value];clear * -qj;omega] at uh
  exact uh.symm.trans (gate.symm.trans (lh.trans half))

private theorem positive_ok : accepts rule positive (1769698540, 156728328192) (419957759, 37192366944) (1, 0)=true := by decide +kernel

private theorem negative_ok : accepts rule negative (104947905772, 156728328192) (24904629983, 37192366944) (1, 0)=true := by decide +kernel

private theorem direct_ok : accepts rule direct (226540, 294912) (113266, 147456) (53759, 69984)=true := by decide +kernel

private theorem target_ok : accepts rule target (226540, 294912) (1019393, 1327104) (322543, 419904)=true := by decide +kernel

private theorem neighborM_ok : accepts rule neighborM (226540, 294912) (26879, 34992) (17919, 23328)=true := by decide +kernel

private theorem neighborH_ok : accepts rule neighborH (226540, 294912) (80639, 104976) (53759, 69984)=true := by decide +kernel

/-- Every parameter on the original weak fifth-exponent row with native
valuation from five through seven is settled, including both ternary charges. -/
private theorem mid {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (deep:32∣q) (cap:¬256∣q) (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    P (4*u)↔P (9*(4*u)-1) := by
  have qm:=(lower hp hb odd adm shape coord ((by decide : 4∣32).trans deep) below).1
  apply (original hp hb odd adm shape coord below).mpr
  let k:=u/4608
  let j:=k/16
  let g:=2674+9216*k
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have kj:k=12+16*j := by dsimp only [j];clear * -qk deep;omega
  have floor:4*u≤rank base (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  have pr:=prices hb
  have pay:=fun n pos fee => initial_interval (P:=P) (V:=rank base) (B:=4*u) (n:=n) hp pr below pos fee
  by_cases positiveT:g%4782969=1
  · obtain ⟨t,kt⟩:=positiveIndex (x:=g) rfl (by clear * -kj;omega) positiveT
    have cost : value (1769698540, 156728328192) t≤rank base (4*u) := by
      change 1769698540+156728328192*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have hit:=sound hp pr below pay positive _ _ _ t cost positive_ok
    rw [show value (419957759, 37192366944) t=v by dsimp only [value];clear * -qk kt coord;omega] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit
  by_cases negativeT:g%4782969=4782952
  · obtain ⟨t,kt⟩:=negativeIndex (x:=g) rfl (by clear * -kj;omega) negativeT
    have cost : value (104947905772, 156728328192) t≤rank base (4*u) := by
      change 104947905772+156728328192*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have hit:=sound hp pr below pay negative _ _ _ t cost negative_ok
    rw [show value (24904629983, 37192366944) t=v by dsimp only [value];clear * -qk kt coord;omega] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit
  have cost : value (226540, 294912) j≤rank base (4*u) := by
    change 226540+294912*j≤_
    exact (show _=4*u by clear * -uk kj;omega).le.trans floor
  have eq_g:value (113266, 147456) j=g := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_qg:value (1019393, 1327104) j=9*g-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_v:value (53759, 69984) j=v := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_target:value (322543, 419904) j=18*q-17 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_mid:value (26879, 34992) j=3*(q/2)-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_hi:value (80639, 104976) j=9*(q/2)-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_qm:value (17919, 23328) j=q-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have directHit:=sound hp pr below pay direct _ _ _ j cost direct_ok
  rw [eq_g,eq_v] at directHit
  have targetHit:=sound hp pr below pay target _ _ _ j cost target_ok
  rw [eq_qg,eq_target] at targetHit
  have neighborMHit:=sound hp pr below pay neighborM _ _ _ j cost neighborM_ok
  rw [eq_mid,eq_qm] at neighborMHit
  have neighborHHit:=sound hp pr below pay neighborH _ _ _ j cost neighborH_ok
  rw [eq_hi,eq_v] at neighborHHit

  have price:=current hb (n:=g) (Or.inl (by dsimp only [g];clear * -k;omega))
    (by dsimp only [g];clear * -k;omega) positiveT negativeT
  have bought:=below g (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega)
    (price.trans_lt ((show g<4*u by dsimp only [g];clear * -uk;omega).trans_le floor))
  have nb:=TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=q/2) (by clear * -qk;omega)
  rcases nb with l|r
  · have half:=l.trans (neighborMHit.trans qm)
    have shelf:=firstShelf hp hb (q:=q) (by clear * -qk;omega) (by clear * -qk;omega)
      (by clear * -uk qk;omega) deep cap half below
    exact directHit.symm.trans (bought.trans (targetHit.trans shelf))
  · exact neighborHHit.symm.trans (r.trans (neighborMHit.trans qm))

private theorem short {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (low:¬32∣q) (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    P (4*u)↔P (9*(4*u)-1) := by
  let k:=u/4608
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have vk:v=1271+4374*k := by clear * -uk shape;omega
  have floor:4*u≤rank base (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  obtain ⟨a,s,j,p,t,ok⟩:=TriplingDescentWords.covers_tree shortBook 0 1 k shortChecked
  simp only [zero_add,one_mul] at t
  have qq:q=424+1458*(a+s*j):=qk.trans (by rw [t])
  simp only [shortTest,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((hm|hl|hm|hh)|iv)|hit
  · have hh:=getPhase hm qq
    exact False.elim (low (Nat.dvd_of_mod_eq_zero hh))
  · have rem:=getPhase hl qq
    apply agreement_of_phase hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=2) (w:=q/4) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · have rem:=getPhase hm qq
    apply agreement_of_phase hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=3) (w:=q/8) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · have rem:=getPhase hh qq
    apply agreement_of_phase hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=4) (w:=q/16) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · apply (original hp hb odd adm shape coord below).mpr
    have br:value (5356+18432*a,18432*s) j=4*u:=by dsimp only [value];rw [uk,t];ring
    have vr:value (1271+4374*a,4374*s) j=v:=by dsimp only [value];rw [vk,t];ring
    have out:=sound hp (prices hb) below (fun n pos fee=>initial_interval hp (prices hb) below pos fee)
      (.interval p []) _ _ (1,0) j (br ▸ floor) iv
    rw [vr] at out
    simpa only [value,zero_mul,Nat.add_zero] using out
  · apply (original hp hb odd adm shape coord below).mpr
    have br:value (5356+18432*a,18432*s) j=4*u:=by dsimp only [value];rw [uk,t];ring
    have vr:value (1271+4374*a,4374*s) j=v:=by dsimp only [value];rw [vk,t];ring
    have out:=sound hp (prices hb) below (fun n pos fee=>initial_interval hp (prices hb) below pos fee)
      (.join p []) _ _ (141+486*a,486*s) j (br ▸ floor) hit
    rw [vr] at out
    have hr:value (141+486*a,486*s) j=((v+1)/3-1)/3:=by
      dsimp only [value];rw [show 141+486*a+(486*s)*j=141+486*k by rw [t];ring];clear * -vk;omega
    rw [hr] at out
    exact out.trans (site hp hb odd adm shape coord below).1
/-- All physical cofactors at depth two and exponent five agree at clock eight. -/
theorem agreement {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  let q:=(v+1)/3
  have coord:3*q=v+1:=by dsimp only [q];clear * -shape;omega
  by_cases deep:256∣q
  · exact TriplingClockSevenRetainedEightFifth.Deep.agreement hp hb odd adm shape coord deep below
  by_cases high:32∣q
  · exact mid hp hb odd adm shape coord high deep below
  · exact short hp hb odd adm shape coord high below

#print axioms agreement
end CollatzConjecture.TriplingClockSevenRetainedEightFifth
