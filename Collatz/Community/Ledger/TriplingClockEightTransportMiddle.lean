import Collatz.Community.Ledger.TriplingClockEightTransportContract
import Collatz.Community.Ledger.TriplingClockEightWeakPriceFacts
import Collatz.Community.Ledger.TriplingClockEightDepthOneFourth
import Collatz.Community.Ledger.TriplingClockEightDepthTwoFourth
import Collatz.Community.Ledger.TriplingClockEightDepthThreeFifth
/-! Retention of the three complete middle clock-eight profiles at the augmented
rank. Every reflected route is repriced against its displayed parent. -/
namespace CollatzConjecture.TriplingClockEightTransportMiddle
open TriplingAffineRoute TriplingAffinePairRoute TriplingAffinePriceBank
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
namespace One
open private wallet form interval low high book6 book8 book9 book10 book7 book40 book5 book42 book43 book46 book47 book49 book52 book84 book85 book51 book86 book87 book50 book88 book48 book45 book89 book90 book44 book41 book4 book91 book3 book92 book2 book96 book118 book95 book150 book172 book149 book94 book196 book218 book195 book240 book194 book93 book1 book269 book270 book292 book268 book305 book267 book306 book266 book307 book265 book336 book264 book0 from Collatz.Community.Ledger.TriplingClockEightDepthOneFourth
open private target coordinatesA from Collatz.Community.Ledger.TriplingClockEightMiddleSandwich
open private triple_odd from Collatz.Community.Ledger.TriplingClockEightFundedBase
theorem receiver {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (_hb : TriplingRaisedWeightCompatible base) {parent : ℕ} (k : ℕ)
    (room : 5986+9216*k≤ctx.V parent)
    (below : TriplingAgreementBelowWith (ctx.V) P parent) : P (947+1458*k)↔P 1 := by
  obtain ⟨a,s,j,p,rep,ok⟩:=TriplingDescentWords.covers_tree book0 0 1 k ctx.cert.MiddleOneOk0
  simp only [one_mul,zero_add] at rep
  have val : value (wallet a s) j=5986+9216*k := by rw [rep];dsimp [value,wallet];ring
  have fval (grade : ℕ) (pos : 0<grade) : value (form grade a s) j=grade*(316+486*k)-1 := by
    have lower := Nat.mul_pos pos (show 0<316+486*a by omega)
    rw [rep];dsimp only [value,form]
    simp only [Nat.mul_add,Nat.mul_assoc] at *
    omega
  have pay := fun n pos cost => ctx.pay (P:=P)  hp below (n:=n) pos cost
  have wallet' : value (wallet a s) j≤ctx.V parent := val ▸ room
  have get (grade : ℕ) (pos : 0<grade) (w : List ℕ)
      (pass : accepts ctx.rule (interval w) (wallet a s) (form grade a s) (1,0)=true) :
      P (grade*(316+486*k)-1)↔P 1 := by
    have h:=sound hp (ctx.price) below pay _ _ _ _ j wallet' pass
    rw [fval grade pos] at h
    simpa only [value,zero_mul,Nat.add_zero] using h
  have vform : 3*(316+486*k)-1=947+1458*k := by omega
  rw [←vform]
  cases p with
  | nil =>
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp ok
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (show 0<316+486*k by omega) with lo|hi
    · exact lo.symm.trans (by simpa only [one_mul] using get 1 (by decide) low l)
    · exact hi.symm.trans (get 9 (by decide) high r)
  | cons c w =>
    cases c with
    | zero => exact get 3 (by decide) w ok
    | succ c =>
      have hit:=sound hp (ctx.price) below pay target (wallet a s) (105+162*a,162*s) (form 3 a s) j wallet' ok
      have aval : value (105+162*a,162*s) j=105+162*k := by rw [rep];dsimp only [value];ring
      rw [aval,fval 3 (by decide)] at hit
      exact hit.symm.trans (pay _ (by omega) ((show 38*(105+162*k)<5986+9216*k by omega).trans_le room))

/-- Both physical cofactors are funded at the original parent. -/
theorem cofactors {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (2*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (ctx.V) P (2*u)) : (P u↔P 1) ∧ (P v↔P 1) := by
  let k:=u/4608
  have uk : u=2993+4608*k := coordinatesA adm (Nat.odd_iff.mp odd) shape
  have vk : v=947+1458*k := by clear * -uk shape;omega
  have low:=TriplingClockEightPairReduction.middle_labels (D:=4) hp (Or.inl rfl) shape
    (show 3*(316+486*k)=v+1 by omega)
  have foot := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  have funded : P (316+486*k)↔P 1 := by
    have edge := triple_odd hp (q:=316+486*k) (a:=105+162*k) (by omega)
      (Nat.odd_iff.mpr (by omega))
    exact edge.trans (ctx.pay hp below (by omega)
      ((show 38*(105+162*k)<2*u by clear * -uk;omega).trans_le foot))
  exact ⟨low.trans funded, by rw [vk];exact receiver ctx hp hb k ((show 5986+9216*k=2*u by omega) ▸ foot) below⟩

/-- The full parent comparison in the depth-one, fourth-exponent profile of clock eight. -/
theorem agreement {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (2*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (ctx.V) P (2*u)) : P (2*u)↔P (9*(2*u)-1) := by
  obtain ⟨pu,pv⟩:=cofactors ctx hp hb odd adm shape below
  have up:=triplingUpperHalving_upperLabel hp (h:=1) (d:=4) (v:=v)
    (show 0<u by omega) (by decide : 2≤8) (Or.inr rfl) shape
  have lo:=labels hp (shortcutFork_halvings 1 u)
  exact lo.trans (pu.trans (pv.symm.trans up.symm))

#print axioms receiver
#print axioms cofactors
#print axioms agreement
end One
namespace Two
open private fund charged_index path1_0 from Collatz.Community.Ledger.TriplingClockEightDepthTwoFourth
open private coordinatesB from Collatz.Community.Ledger.TriplingClockEightMiddleSandwich
open private safe from Collatz.Community.Ledger.TriplingClockEightThirdSigned
private theorem path1_0_ok {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) : accepts ctx.rule path1_0 (7876,18432) (207,486) (1,0)=true := by
  exact ctx.cert.checkM20

theorem receiver {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {parent : ℕ} (k : ℕ)
    (room : 7876+18432*k≤ctx.V parent)
    (below : TriplingAgreementBelowWith (ctx.V) P parent) :
    P (623+1458*k)↔P 1 := by
  let B := 7876+18432*k
  let q := 208+486*k
  let g := 739+1728*k
  have floor : B≤ctx.V parent := room
  have pay := fun n pos cost => ctx.pay (P:=P)  (B:=parent) (n:=n) hp below pos cost
  have funded : P q↔P 1 := by
    have h := labels hp (shortcutFork_halvings 1 (104+243*k))
    rw [show 2^1*(104+243*k)=q by dsimp only [q];omega] at h
    exact h.trans (pay _ (by omega) ((show 38*(104+243*k)<B by dsimp only [B];omega).trans_le floor))
  by_cases bad : g%4782969=4782952
  · obtain ⟨t,kt⟩:=charged_index bad
    have wallet : value (1020366532,3265173504) t≤ctx.V parent := by
      apply le_trans _ floor;dsimp only [value,B];omega
    have r:=sound hp (ctx.price) below pay (fund "IDDDIIIIDDDIIDDIIIRH")
      (1020366532,3265173504) (80712587,258280326) (1,0) t wallet (by exact ctx.cert.checkM21)
    have lhs : value (80712587,258280326) t=623+1458*k := by dsimp only [value];omega
    rw [lhs] at r
    simpa only [value,zero_mul,Nat.add_zero] using r
  · have belowq : P (q-1)↔P 1 := by
      have r:=sound hp (ctx.price) below pay path1_0 (7876,18432) (207,486) (1,0) k floor (path1_0_ok ctx)
      have lhs : value (207,486) k=q-1 := by dsimp only [value,q];omega
      rw [lhs] at r;simpa only [value,zero_mul,Nat.add_zero] using r
    have six : ctx.V g≤6*g := by
      rw [ctx.direct _ (by dsimp only [g];omega), TriplingClockEightOnePriceBank.off base (by dsimp only [g];omega : g%9216≠550), TriplingClockEightThirdPriceBank.off base (by dsimp only [g];clear * -k;omega : g%4608≠2323),
        TriplingClockEightWeakPriceBank.rank_eq_of_off base (by dsimp only [g];omega : g%2359296≠226540)]
      exact safe hb (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega) bad
        (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega)
        (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega)
    have edge := below g (by dsimp [g];omega) (by dsimp [g];omega)
      (six.trans_lt ((show 6*g<B by dsimp only [g,B];omega).trans_le floor))
    have lhs := sound hp (ctx.price) below pay (.join (decode "OOHHH") []) (7876,18432) (739,1728) (208,486) k floor (by rfl)
    have rhs := sound hp (ctx.price) below pay (.join (decode "HOHHO") []) (7876,18432) (6650,15552) (1871,4374) k floor (by rfl)
    have gq : P g↔P q := lhs
    have e1 : value (6650,15552) k=9*g-1 := by dsimp only [value,g];omega
    have e2 : value (1871,4374) k=9*q-1 := by dsimp only [value,q];omega
    rw [e1,e2] at rhs
    have top : P (9*q-1)↔P 1 := rhs.symm.trans (edge.symm.trans (gq.trans funded))
    have mid : P (3*q-1)↔P 1 := by
      rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (show 0<q by dsimp only [q];omega) with h|h
      · exact h.symm.trans belowq
      · exact h.symm.trans top
    rwa [show 3*q-1=623+1458*k by dsimp only [q];omega] at mid

/-- Both cofactors meet the reference label at the original parent's budget. -/
theorem cofactors {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (4*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (ctx.V) P (4*u)) :
    (P u↔P 1) ∧ (P v↔P 1) := by
  let k:=u/4608
  have hv:=Nat.odd_iff.mp odd
  have uk : u=1969+4608*k := coordinatesB adm hv shape
  have vk : v=623+1458*k := by clear * -shape uk;omega
  have qv : 3*(208+486*k)=v+1 := by clear * -vk;omega
  have floor := (extendedTriplingWeight_ge (4*u)).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  have fq : P (208+486*k)↔P 1 := by
    have link := labels hp (shortcutFork_halvings 1 (104+243*k))
    rw [show 2^1*(104+243*k)=208+486*k by omega] at link
    exact link.trans (ctx.pay hp below (by omega)
      ((show 38*(104+243*k)<4*u by clear * -uk;omega).trans_le floor))
  have pu := TriplingClockEightPairReduction.middle_labels (D:=4) hp (Or.inl rfl) shape qv
  have bb : 4*u=7876+18432*k := by omega
  rw [bb] at below
  exact ⟨pu.trans fq,(show P v↔P 1 by rw [vk]; exact receiver ctx hp hb k ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))) below)⟩

/-- All odd upper cofactors in this depth-two clock-eight profile satisfy the parent comparison. -/
theorem agreement {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (4*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (ctx.V) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  obtain ⟨pu,pv⟩:=cofactors ctx hp hb odd adm shape below
  have up := triplingUpperHalving_upperLabel hp (h:=2) (d:=4) (v:=v)
    (show 0<u by omega) (by decide : 2≤8) (Or.inl rfl) shape
  have lo := labels hp (shortcutFork_halvings 2 u)
  exact lo.trans (pu.trans (pv.symm.trans up.symm))

#print axioms receiver
#print axioms cofactors
#print axioms agreement
end Two
namespace Three
open private book from Collatz.Community.Ledger.TriplingClockEightDepthThreeFifth
open private coordinates from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
theorem receiver {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (_hb : TriplingRaisedWeightCompatible base) {parent : ℕ} (k : ℕ)
    (room : 6616+36864*k≤ctx.V parent)
    (below : TriplingAgreementBelowWith (ctx.V) P parent) :
    P (785+4374*k)↔P 1 := by
  obtain ⟨a,s,j,p,t,ok⟩:=TriplingDescentWords.covers_tree book 0 1 k ctx.cert.MiddleThreeChecked
  simp only [zero_add,one_mul] at t
  have bvalue : value (6616+36864*a,36864*s) j=6616+36864*k := by
    rw [t];dsimp only [value];ring
  have vvalue : value (785+4374*a,4374*s) j=785+4374*k := by
    rw [t];dsimp only [value];ring
  have hit:=sound hp (ctx.price) below
    (fun n pos cost => ctx.pay hp below pos cost)
    (.interval p []) _ _ _ j (bvalue ▸ room) ok
  rw [vvalue] at hit
  simpa only [value,zero_mul,Nat.add_zero] using hit

/-- Both cofactors are funded for the entire physical depth-three, exponent-five row. -/
theorem cofactors {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (8*u)%9=1) (shape : 243*u=1+256*v)
    (below : TriplingAgreementBelowWith (ctx.V) P (8*u)) :
    (P u↔P 1) ∧ (P v↔P 1) := by
  have vm := Nat.odd_iff.mp odd
  have um : 243*u ≡ 243*315 [MOD 512] := by change (243*u)%512=(243*315)%512;omega
  have ur : u%512=315 := um.cancel_left_of_coprime (by decide)
  have nine : 8*u ≡ 8*8 [MOD 9] := by change (8*u)%9=(8*8)%9;omega
  have un : u%9=8 := nine.cancel_left_of_coprime (by decide)
  obtain ⟨k,uk⟩:=coordinates (q:=u) (M:=512) (N:=9) (r:=827) (by decide) (by decide) ur un
  change u=827+4608*k at uk
  have vk : v=785+4374*k := by clear * -shape uk;omega
  have bk : 8*u=6616+36864*k := by omega
  have floor := (extendedTriplingWeight_ge (8*u)).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (ctx.floor _)))))))
  have funded : P (262+1458*k)↔P 1 := by
    have h:=labels hp (shortcutFork_halvings 1 (131+729*k))
    rw [show 2^1*(131+729*k)=262+1458*k by omega] at h
    exact h.trans (ctx.pay hp below (by omega)
      ((show 38*(131+729*k)<8*u by clear * -uk;omega).trans_le floor))
  have low := TriplingClockEightPairReduction.middle_labels (D:=5) hp (Or.inr rfl) shape
    (show 3*(262+1458*k)=v+1 by omega)
  exact ⟨low.trans funded,by rw [vk];exact receiver ctx hp hb k (bk ▸ floor) below⟩

/-- The full parent comparison, with no residual cofactor or price guard. -/
theorem agreement {base : ℕ → ℕ} (ctx : TriplingClockEightTransport.Wallet base) {P : ℕ→Prop}  (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (8*u)%9=1) (shape : 243*u=1+256*v)
    (below : TriplingAgreementBelowWith (ctx.V) P (8*u)) :
    P (8*u)↔P (9*(8*u)-1) := by
  obtain ⟨pu,pv⟩:=cofactors ctx hp hb odd adm shape below
  have up := triplingUpperHalving_upperLabel hp (h:=3) (d:=5) (v:=v)
    (show 0<u by omega) (by decide : 2≤8) (Or.inl rfl) shape
  have lo := labels hp (shortcutFork_halvings 3 u)
  exact lo.trans (pu.trans (pv.symm.trans up.symm))

#print axioms receiver
#print axioms cofactors
#print axioms agreement
end Three
end CollatzConjecture.TriplingClockEightTransportMiddle
