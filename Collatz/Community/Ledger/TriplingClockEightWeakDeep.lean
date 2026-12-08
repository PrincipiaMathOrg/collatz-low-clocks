import Collatz.Community.Ledger.TriplingClockEightWeakPriceFacts
import Collatz.Community.Ledger.TriplingClockEightMiddleSigned
import Collatz.Community.Ledger.TriplingClockTenHalfParent
namespace CollatzConjecture.TriplingClockEightWeakDeep
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockEightWeakPriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private even_price from Collatz.Community.Ledger.TriplingClockTenHalfParent
open private low_high from Collatz.Community.Ledger.TriplingClockTenEvenReceiver
open private regular_price from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

private def poleLower : Route := .interval (decode "OOOOOOOOIIIIIIIDDIDDDIDDIDDIIRHHOHHHOOOOOHHOHOHOHOH") (decode "")
private theorem poleLower_ok : accepts rule poleLower (234901173484, 417942208512) (18581049855, 33059881728) (1, 0)=true := by decide +kernel

private def poleUpper : Route := .interval (decode "OOOOOOOOIIIIIIIIIDIDIIDIDDIDDDIIDIDIDDIIRHHOHHHHOOOOOOOOOOHOHHOOHHOHHHOHO") (decode "")
private theorem poleUpper_ok : accepts rule poleUpper (234901173484, 417942208512) (55743149567, 99179645184) (1, 0)=true := by decide +kernel

private def eLower : Route := .interval (decode "HHHOOHOOHOHOHOH") (decode "")
private theorem eLower_ok : accepts rule eLower (226540, 2359296) (84952, 884736) (1, 0)=true := by decide +kernel

private def eUpper : Route := .join (decode "OOOHHHHHH") (decode "OO")
private theorem eUpper_ok : accepts rule eUpper (226540, 2359296) (764567, 7962624) (17919, 186624)=true := by decide +kernel

private def aLower : Route := .join (decode "OOOOHOHHHH") (decode "OO")
private theorem aLower_ok : accepts rule aLower (226540, 2359296) (169903, 1769472) (17919, 186624)=true := by decide +kernel

private def aUpper : Route := .join (decode "GHOOHHOOHHOH") (decode "OOH")
private theorem aUpper_ok : accepts rule aUpper (226540, 2359296) (169903, 1769472) (161275, 1679616)=true := by decide +kernel

private def gLower : Route := .join (decode "HOOHHHO") (decode "")
private theorem gLower_ok : accepts rule gLower (226540, 2359296) (254854, 2654208) (53759, 559872)=true := by decide +kernel

private def gUpper : Route := .join (decode "OHHHHOH") (decode "")
private theorem gUpper_ok : accepts rule gUpper (226540, 2359296) (2293685, 23887872) (161275, 1679616)=true := by decide +kernel

private def bLower : Route := .join (decode "HHOOHOOHHH") (decode "")
private theorem bLower_ok : accepts rule bLower (226540, 2359296) (226540, 2359296) (17920, 186624)=true := by decide +kernel

private def bUpper : Route := .join (decode "OOHOHHHHHH") (decode "")
private theorem bUpper_ok : accepts rule bUpper (226540, 2359296) (2038859, 21233664) (53759, 559872)=true := by decide +kernel

private theorem pole_crt {e k j : ℕ} (ek:e=2008+6912*k) (off:e%4782969=4782952) (kj:k=12+128*j) :
    k=12744204+22674816*(k/22674816) := by omega

/-- On the full deep ray G is admitted and its upper arm is funded.
The parent comparison is equivalent to the comparison at G at the original rank. -/
theorem reduction {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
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
  have floor:4*u≤rank base (4*u):= (extendedTriplingWeight_ge _).trans ((hb.1 _).trans (bounds hb _).1)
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
    simpa only [rank_eq_of_off base (by clear * -ek;omega : E%2359296≠226540),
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

/-- The free native phase settles all deep cofactors with crest residue three. -/
theorem agreement_of_phase {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v q h w : ℕ} (odd : Odd v)
    (adm : (4*u)%9=1) (shape : 243*u=1+256*v) (coord : 3*q=v+1) (deep : 256∣q)
    (fac:q=2^h*w) (ow:Odd w) (phase:(3^h*w)%4=3)
    (below : TriplingAgreementBelowWith (rank base) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  obtain ⟨qm,_,paid,low,_,_,_,eq,_⟩:=reduction hp hb odd adm shape coord deep below
  have link:=(low_high hp fac ow phase).1
  rw [show 3*q-1=v by clear * -coord fac;omega] at link
  exact eq.mpr (low.trans (link.trans (qm.trans paid.symm)))

/-- The only outstanding deep comparison is at G on the native residue-one
phase away from the repaired ternary charge. The budget remains that of 4u. -/
theorem deep_iff {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v q : ℕ} (odd : Odd v)
    (adm : (4*u)%9=1) (shape : 243*u=1+256*v) (coord : 3*q=v+1) (deep : 256∣q)
    (below : TriplingAgreementBelowWith (rank base) P (4*u)) :
    let G:=(128*q-74)/9
    let E:=(128*q-56)/27
    (P (4*u)↔P (9*(4*u)-1)) ↔
      (E%4782969≠4782952 → ∀ h w, q=2^h*w → Odd w → (3^h*w)%4=1 → (P G↔P (9*G-1))) := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,_,compare,pole⟩:=reduction hp hb odd adm shape coord deep below
  constructor
  · exact fun h _ _ _ _ _ _ => compare.mp h
  · intro solve
    by_cases off:((128*q-56)/27)%4782969=4782952
    · exact pole off
    obtain ⟨h,w,fac,ow⟩:=adaptive_exists_odd_part q (by clear * -coord;omega)
    by_cases ph:(3^h*w)%4=3
    · exact agreement_of_phase hp hb odd adm shape coord deep fac ow ph below
    have zodd : Odd (3^h*w):=((by decide:Odd (3:ℕ)).pow).mul ow
    exact compare.mpr (solve off h w fac ow (by have := Nat.odd_iff.mp zodd;omega))

/-- This candidate rank closes every deep weak profile. Retention of other clocks is separate. -/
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
    simpa only [rank_eq_of_off base (by clear * -gk;omega : G%2359296≠226540),
      TriplingClockNineZeroPriceBank.rank_eq_of_off base (by clear * -gk;omega : G%9216≠19),
      TriplingClockNineWeakPriceBank.rank,TriplingClockTenPolePriceBank.rank,
      TriplingClockTwelvePriceBank.raiseRank,
      ite_eq_right (by clear * -gk;omega : G%20266198323167232≠5912132844161260),
      ite_eq_right (by clear * -gk;omega : G%9795520512≠5385623059)] using pr0
  have room:=marked base (n:=4*u) (by clear * -uk qk deep;omega)
  apply compare.mpr
  exact below G (by clear * -gk;omega) gadm
    (gprice.trans_lt ((show G<2*(4*u) by clear * -gk uk;omega).trans_le room))
#print axioms agreement
end CollatzConjecture.TriplingClockEightWeakDeep
