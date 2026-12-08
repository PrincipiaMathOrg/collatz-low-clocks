import Collatz.Community.Ledger.TriplingClockEightTransportFifthDeep


/-! Full clock-eight agreement at depth two and exponent five under the
rank that doubles the deep physical progression. Every purchase uses the
original parent in the new rank. -/
namespace CollatzConjecture.TriplingClockEightTransportFifth
open TriplingAffineRoute TriplingAffinePairRoute TriplingAffinePriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private low_high from Collatz.Community.Ledger.TriplingClockTenEvenReceiver
open private weak triple_odd from Collatz.Community.Ledger.TriplingClockEightFundedBase
open private raw positiveIndex negativeIndex eMinusIndex positive negative direct target neighborM neighborH
  ePriceLo ePriceUp eExceptLow eExceptHigh phaseCell getPhase shortBook from Collatz.Community.Ledger.TriplingClockEightSeventeenShelves
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

private theorem site {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P:ℕ→Prop}  (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (below:TriplingAgreementBelowWith (ctx.V) P (4*u)) :
    (P (((v+1)/3-1)/3)↔P 1) ∧ (P q↔P 1) := by
  let k:=u/4608
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have ak:((v+1)/3-1)/3=141+486*k := by clear * -coord qk;omega
  have floor:4*u≤ctx.V (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  have pass:accepts ctx.rule weak (5356,18432) (141,486) (1,0)=true:=ctx.cert.checkShallow10
  have a0:=sound hp (ctx.price) below (fun n pos fee=>ctx.pay hp below pos fee)
    weak _ _ _ k ((show value (5356,18432) k=4*u by dsimp only [value];clear * -uk;omega).le.trans floor) pass
  have a:P (141+486*k)↔P 1:=by simpa only [value,zero_mul,Nat.add_zero] using a0
  exact ⟨ak ▸ a,(triple_odd hp (show q=3*(141+486*k)+1 by clear * -qk;omega)
    (Nat.odd_iff.mpr (by clear * -k;omega))).trans a⟩

private theorem current {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base)  (hb:TriplingRaisedWeightCompatible base) {n:ℕ}
    (dy:n%16=2∨n%16=8) (bin:n%1099511627776≠1099511627768)
    (tr:n%4782969≠1) (tm:n%4782969≠4782952) : ctx.V n≤n := by
  rw [ctx.direct n (by clear * -dy;omega), TriplingClockEightOnePriceBank.off base (by clear * -dy;omega), TriplingClockEightThirdPriceBank.off base (by clear * -dy;omega), TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -dy;omega)]
  exact raw hb dy bin tr tm

private theorem ePriceLo_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule ePriceLo (5356, 36864) (2008, 13824) (111, 768)=true := by
  exact ctx.cert.checkShallow0

private theorem ePriceUp_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule ePriceUp (5356, 36864) (18071, 124416) (423, 2916)=true := by
  exact ctx.cert.checkShallow1

private theorem eExceptLow_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule eExceptLow (6339028204, 6530347008) (501427035, 516560652) (1, 0)=true := by
  exact ctx.cert.checkShallow2

private theorem eExceptHigh_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule eExceptHigh (6339028204, 6530347008) (1504281107, 1549681956) (1, 0)=true := by
  exact ctx.cert.checkShallow3

private theorem original {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P:ℕ→Prop}  (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (below:TriplingAgreementBelowWith (ctx.V) P (4*u)) :
    ((P (4*u)↔P (9*(4*u)-1)) ↔ (P v↔P 1)) := by
  have pq:=(site ctx hp hb odd adm shape coord below).2
  have pos:0<u:=by clear * -shape;omega
  have upper:=triplingUpperHalving_upperLabel (h:=2) (d:=5) (g:=8) hp pos (by decide) (by decide) shape
  have lower:=(labels hp (shortcutFork_halvings 2 u)).trans (TriplingClockEightPairReduction.middle_labels hp (Or.inr rfl) shape coord)
  change P (4*u)↔P q at lower
  change P (9*(4*u)-1)↔P v at upper
  exact (iff_congr (lower.trans pq) upper).trans Iff.comm

/-- Throughout 4∣q the lower native grade is funded at the physical parent.
The exceptional ternary charge also funds v directly. -/
private theorem lower {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P:ℕ→Prop}  (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1) (four:4∣q)
    (below:TriplingAgreementBelowWith (ctx.V) P (4*u)) :
    (P (q-1)↔P 1) ∧ (((128*q-56)/27)%4782969=4782952 → (P v↔P 1)) := by
  let k:=u/4608
  let j:=k/2
  let e:=2008+6912*k
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have kj:k=2*j := by dsimp only [j];clear * -qk four;omega
  have floor:4*u≤ctx.V (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  have pr:=ctx.price
  have pay:=fun n pos fee => ctx.pay (P:=P)  (B:=4*u) (n:=n) hp below pos fee
  rw [show (128*q-56)/27=e by dsimp only [e];clear * -qk;omega]
  by_cases off:e%4782969=4782952
  · obtain ⟨t,kt⟩:=eMinusIndex (x:=e) rfl (by clear * -kj;omega) off
    have pc:value (6339028204, 6530347008) t≤ctx.V (4*u) := by
      change 6339028204+6530347008*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have eExceptLowHit:=sound hp pr below pay eExceptLow _ _ _ t pc (eExceptLow_ok ctx)
    rw [show value (501427035, 516560652) t=q-1 by dsimp only [value];clear * -qk kt coord;omega] at eExceptLowHit
    have eExceptHighHit:=sound hp pr below pay eExceptHigh _ _ _ t pc (eExceptHigh_ok ctx)
    rw [show value (1504281107, 1549681956) t=v by dsimp only [value];clear * -qk kt coord;omega] at eExceptHighHit
    exact ⟨by simpa only [value,zero_mul,Nat.add_zero] using eExceptLowHit,fun _ => by
      simpa only [value,zero_mul,Nat.add_zero] using eExceptHighHit⟩
  refine ⟨?_,fun contra => False.elim (off contra)⟩
  have cost:value (5356, 36864) j≤ctx.V (4*u) := by
    change 5356+36864*j≤_
    exact (show _=4*u by clear * -uk kj;omega).le.trans floor
  have ePriceLoHit:=sound hp pr below pay ePriceLo _ _ _ j cost (ePriceLo_ok ctx)
  rw [show value (2008, 13824) j=e by dsimp only [value,e];clear * -kj;omega,
    show value (111, 768) j=111+384*k by dsimp only [value];clear * -qk kj;omega] at ePriceLoHit
  have ePriceUpHit:=sound hp pr below pay ePriceUp _ _ _ j cost (ePriceUp_ok ctx)
  rw [show value (18071, 124416) j=9*e-1 by dsimp only [value,e];clear * -kj;omega,
    show value (423, 2916) j=q-1 by dsimp only [value];clear * -qk kj;omega] at ePriceUpHit
  have price:=current ctx hb (n:=e) (Or.inr (by dsimp only [e];clear * -k;omega)) (by dsimp only [e];clear * -k;omega)
    (by dsimp only [e];clear * -k;omega) off
  have gate:=below e (by dsimp only [e];clear * -k;omega) (by dsimp only [e];clear * -k;omega)
    (price.trans_lt ((show e<4*u by dsimp only [e];clear * -uk;omega).trans_le floor))
  have small:=pay (111+384*k) (by clear * -k;omega) ((show 38*(111+384*k)<4*u by clear * -uk;omega).trans_le floor)
  exact ePriceUpHit.symm.trans (gate.symm.trans (ePriceLoHit.trans small))

/-- The native residue-three phase settles this whole row already from height two. -/
private theorem agreement_of_phase {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P:ℕ→Prop}  (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q h w:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1) (four:4∣q)
    (fac:q=2^h*w) (ow:Odd w) (sign:(3^h*w)%4=3)
    (below:TriplingAgreementBelowWith (ctx.V) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  apply (original ctx hp hb odd adm shape coord below).mpr
  have fn:=(low_high hp fac ow sign).1
  rw [show 3*q-1=v by clear * -coord;omega] at fn
  exact fn.trans (lower ctx hp hb odd adm shape coord four below).1
/-- A single negative-eight comparison pays the negative-seventeen site
at native heights five, six and seven. -/
private theorem firstShelf {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P:ℕ→Prop}  (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {q B:ℕ} (qpos:0<q) (tr:q%27=19)
    (wallet:81*B+340=1024*q) (deep:32∣q) (cap:¬256∣q)
    (half:P (q/2-1)↔P 1) (below:TriplingAgreementBelowWith (ctx.V) P B) : P (18*q-17)↔P 1 := by
  let F:=9*q-8
  let j:=q/32-1
  have qj:q=32+32*j:=by dsimp only [j];clear * -qpos deep;omega
  have p:=current ctx hb (n:=F) (Or.inr (by dsimp only [F];clear * -qj;omega))
    (by dsimp only [F];clear * -qpos cap;omega)
    (by dsimp only [F];clear * -tr;omega) (by dsimp only [F];clear * -tr;omega)
  have floor:B≤ctx.V B:=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  have gate:=below F (by dsimp only [F];clear * -qj;omega) (by dsimp only [F];clear * -qj;omega)
    (p.trans_lt ((show F<B by dsimp only [F];clear * -wallet qj;omega).trans_le floor))
  have low:accepts ctx.rule (.join (decode "HHH") (decode "OO")) (1,0) (280,288) (15,16)=true:=by rfl
  have high:accepts ctx.rule (.join (decode "OOOHH") (decode "OOOOHO")) (1,0) (2519,2592) (559,576)=true:=by rfl
  have small:value (1,0) j≤ctx.V B:=by change 1+0*j≤_;exact (show 1+0*j≤B by clear * -wallet qj;omega).trans floor
  have pay:=fun n pos fee=>ctx.pay (P:=P)  (B:=B) (n:=n) hp below pos fee
  have lh:=sound hp (ctx.price) below pay _ _ _ _ j small low
  have uh:=sound hp (ctx.price) below pay _ _ _ _ j small high
  rw [show value (280,288) j=F by dsimp only [value,F];clear * -qj;omega,
    show value (15,16) j=q/2-1 by dsimp only [value];clear * -qj;omega] at lh
  rw [show value (2519,2592) j=9*F-1 by dsimp only [value,F];clear * -qj;omega,
    show value (559,576) j=18*q-17 by dsimp only [value];clear * -qj;omega] at uh
  exact uh.symm.trans (gate.symm.trans (lh.trans half))

private theorem positive_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule positive (1769698540, 156728328192) (419957759, 37192366944) (1, 0)=true := by
  exact ctx.cert.checkShallow4

private theorem negative_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule negative (104947905772, 156728328192) (24904629983, 37192366944) (1, 0)=true := by
  exact ctx.cert.checkShallow5

private theorem direct_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule direct (226540, 294912) (113266, 147456) (53759, 69984)=true := by
  exact ctx.cert.checkShallow6

private theorem target_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule target (226540, 294912) (1019393, 1327104) (322543, 419904)=true := by
  exact ctx.cert.checkShallow7

private theorem neighborM_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule neighborM (226540, 294912) (26879, 34992) (17919, 23328)=true := by
  exact ctx.cert.checkShallow8

private theorem neighborH_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule neighborH (226540, 294912) (80639, 104976) (53759, 69984)=true := by
  exact ctx.cert.checkShallow9

/-- Every parameter on the original weak fifth-exponent row with native
valuation from five through seven is settled, including both ternary charges. -/
private theorem mid {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P:ℕ→Prop}  (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (deep:32∣q) (cap:¬256∣q) (below:TriplingAgreementBelowWith (ctx.V) P (4*u)) :
    P (4*u)↔P (9*(4*u)-1) := by
  have qm:=(lower ctx hp hb odd adm shape coord ((by decide : 4∣32).trans deep) below).1
  apply (original ctx hp hb odd adm shape coord below).mpr
  let k:=u/4608
  let j:=k/16
  let g:=2674+9216*k
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have kj:k=12+16*j := by dsimp only [j];clear * -qk deep;omega
  have floor:4*u≤ctx.V (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  have pr:=ctx.price
  have pay:=fun n pos fee => ctx.pay (P:=P)  (B:=4*u) (n:=n) hp below pos fee
  by_cases positiveT:g%4782969=1
  · obtain ⟨t,kt⟩:=positiveIndex (x:=g) rfl (by clear * -kj;omega) positiveT
    have cost : value (1769698540, 156728328192) t≤ctx.V (4*u) := by
      change 1769698540+156728328192*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have hit:=sound hp pr below pay positive _ _ _ t cost (positive_ok ctx)
    rw [show value (419957759, 37192366944) t=v by dsimp only [value];clear * -qk kt coord;omega] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit
  by_cases negativeT:g%4782969=4782952
  · obtain ⟨t,kt⟩:=negativeIndex (x:=g) rfl (by clear * -kj;omega) negativeT
    have cost : value (104947905772, 156728328192) t≤ctx.V (4*u) := by
      change 104947905772+156728328192*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have hit:=sound hp pr below pay negative _ _ _ t cost (negative_ok ctx)
    rw [show value (24904629983, 37192366944) t=v by dsimp only [value];clear * -qk kt coord;omega] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit
  have cost : value (226540, 294912) j≤ctx.V (4*u) := by
    change 226540+294912*j≤_
    exact (show _=4*u by clear * -uk kj;omega).le.trans floor
  have eq_g:value (113266, 147456) j=g := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_qg:value (1019393, 1327104) j=9*g-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_v:value (53759, 69984) j=v := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_target:value (322543, 419904) j=18*q-17 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_mid:value (26879, 34992) j=3*(q/2)-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_hi:value (80639, 104976) j=9*(q/2)-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_qm:value (17919, 23328) j=q-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have directHit:=sound hp pr below pay direct _ _ _ j cost (direct_ok ctx)
  rw [eq_g,eq_v] at directHit
  have targetHit:=sound hp pr below pay target _ _ _ j cost (target_ok ctx)
  rw [eq_qg,eq_target] at targetHit
  have neighborMHit:=sound hp pr below pay neighborM _ _ _ j cost (neighborM_ok ctx)
  rw [eq_mid,eq_qm] at neighborMHit
  have neighborHHit:=sound hp pr below pay neighborH _ _ _ j cost (neighborH_ok ctx)
  rw [eq_hi,eq_v] at neighborHHit

  have price:=current ctx hb (n:=g) (Or.inl (by dsimp only [g];clear * -k;omega))
    (by dsimp only [g];clear * -k;omega) positiveT negativeT
  have bought:=below g (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega)
    (price.trans_lt ((show g<4*u by dsimp only [g];clear * -uk;omega).trans_le floor))
  have nb:=TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=q/2) (by clear * -qk;omega)
  rcases nb with l|r
  · have half:=l.trans (neighborMHit.trans qm)
    have shelf:=firstShelf ctx hp hb (q:=q) (by clear * -qk;omega) (by clear * -qk;omega)
      (by clear * -uk qk;omega) deep cap half below
    exact directHit.symm.trans (bought.trans (targetHit.trans shelf))
  · exact neighborHHit.symm.trans (r.trans (neighborMHit.trans qm))

private theorem short {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P:ℕ→Prop}  (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (low:¬32∣q) (below:TriplingAgreementBelowWith (ctx.V) P (4*u)) :
    P (4*u)↔P (9*(4*u)-1) := by
  let k:=u/4608
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have vk:v=1271+4374*k := by clear * -uk shape;omega
  have floor:4*u≤ctx.V (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  obtain ⟨a,s,j,p,t,ok⟩:=TriplingDescentWords.covers_tree shortBook 0 1 k ctx.cert.FifthShortChecked
  simp only [zero_add,one_mul] at t
  have qq:q=424+1458*(a+s*j):=qk.trans (by rw [t])
  simp only [shortTest,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((hm|hl|hm|hh)|iv)|hit
  · have hh:=getPhase hm qq
    exact False.elim (low (Nat.dvd_of_mod_eq_zero hh))
  · have rem:=getPhase hl qq
    apply agreement_of_phase ctx hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=2) (w:=q/4) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · have rem:=getPhase hm qq
    apply agreement_of_phase ctx hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=3) (w:=q/8) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · have rem:=getPhase hh qq
    apply agreement_of_phase ctx hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=4) (w:=q/16) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · apply (original ctx hp hb odd adm shape coord below).mpr
    have br:value (5356+18432*a,18432*s) j=4*u:=by dsimp only [value];rw [uk,t];ring
    have vr:value (1271+4374*a,4374*s) j=v:=by dsimp only [value];rw [vk,t];ring
    have out:=sound hp (ctx.price) below (fun n pos fee=>ctx.pay hp below pos fee)
      (.interval p []) _ _ (1,0) j (br ▸ floor) iv
    rw [vr] at out
    simpa only [value,zero_mul,Nat.add_zero] using out
  · apply (original ctx hp hb odd adm shape coord below).mpr
    have br:value (5356+18432*a,18432*s) j=4*u:=by dsimp only [value];rw [uk,t];ring
    have vr:value (1271+4374*a,4374*s) j=v:=by dsimp only [value];rw [vk,t];ring
    have out:=sound hp (ctx.price) below (fun n pos fee=>ctx.pay hp below pos fee)
      (.join p []) _ _ (141+486*a,486*s) j (br ▸ floor) hit
    rw [vr] at out
    have hr:value (141+486*a,486*s) j=((v+1)/3-1)/3:=by
      dsimp only [value];rw [show 141+486*a+(486*s)*j=141+486*k by rw [t];ring];clear * -vk;omega
    rw [hr] at out
    exact out.trans (site ctx hp hb odd adm shape coord below).1
/-- All physical cofactors at depth two and exponent five agree at clock eight. -/
theorem agreement {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P:ℕ→Prop}  (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v)
    (below:TriplingAgreementBelowWith (ctx.V) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  let q:=(v+1)/3
  have coord:3*q=v+1:=by dsimp only [q];clear * -shape;omega
  by_cases deep:256∣q
  · exact TriplingClockEightTransportFifth.Deep.agreement ctx hp hb odd adm shape coord deep below
  by_cases high:32∣q
  · exact mid ctx hp hb odd adm shape coord high deep below
  · exact short ctx hp hb odd adm shape coord high below

#print axioms agreement
end CollatzConjecture.TriplingClockEightTransportFifth
