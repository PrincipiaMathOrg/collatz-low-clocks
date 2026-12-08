import Collatz.Community.Ledger.TriplingClockEightThirdIntervalBank
import Collatz.Community.Ledger.TriplingClockEightWeakPriceFacts
import Collatz.Community.Ledger.TriplingClockEightDepthOneFourth
import Collatz.Community.Ledger.TriplingClockEightDepthTwoFourth
import Collatz.Community.Ledger.TriplingClockEightDepthThreeFifth
/-! Retention of the three complete middle clock-eight profiles at the augmented
rank. Every reflected route is repriced against its displayed parent. -/
namespace CollatzConjecture.TriplingClockEightThirdMiddle
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockEightThirdPriceBank TriplingClockEightThirdIntervalBank
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
namespace One
open private wallet form interval low high book6 book8 book9 book10 book7 book40 book5 book42 book43 book46 book47 book49 book52 book84 book85 book51 book86 book87 book50 book88 book48 book45 book89 book90 book44 book41 book4 book91 book3 book92 book2 book96 book118 book95 book150 book172 book149 book94 book196 book218 book195 book240 book194 book93 book1 book269 book270 book292 book268 book305 book267 book306 book266 book307 book265 book336 book264 book0 from Collatz.Community.Ledger.TriplingClockEightDepthOneFourth
open private target coordinatesA from Collatz.Community.Ledger.TriplingClockEightMiddleSandwich
open private triple_odd from Collatz.Community.Ledger.TriplingClockEightFundedBase
private def test (a s _ : ℕ) : List ℕ → Bool
  | [] => accepts rule (interval low) (wallet a s) (form 1 a s) (1,0) &&
      accepts rule (interval high) (wallet a s) (form 9 a s) (1,0)
  | 0 :: w => accepts rule (interval w) (wallet a s) (form 3 a s) (1,0)
  | _ :: _ => accepts rule target (wallet a s) (105+162*a,162*s) (form 3 a s)
private theorem ok6 : TriplingDescentWords.accepts test 0 book6 0 96=true := by decide +kernel
private theorem ok8 : TriplingDescentWords.accepts test 0 book8 32 288=true := by decide +kernel
private theorem ok9 : TriplingDescentWords.accepts test 0 book9 128 288=true := by decide +kernel
private theorem ok10 : TriplingDescentWords.accepts test 0 book10 224 288=true := by decide +kernel
private theorem ok7 : TriplingDescentWords.accepts test 0 book7 32 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok8,ok9⟩,ok10⟩
private theorem ok40 : TriplingDescentWords.accepts test 0 book40 64 96=true := by decide +kernel
private theorem ok5 : TriplingDescentWords.accepts test 0 book5 0 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok6,ok7⟩,ok40⟩
private theorem ok42 : TriplingDescentWords.accepts test 0 book42 16 96=true := by decide +kernel
private theorem ok43 : TriplingDescentWords.accepts test 0 book43 48 96=true := by decide +kernel
private theorem ok46 : TriplingDescentWords.accepts test 0 book46 80 864=true := by decide +kernel
private theorem ok47 : TriplingDescentWords.accepts test 0 book47 368 864=true := by decide +kernel
private theorem ok49 : TriplingDescentWords.accepts test 0 book49 656 2592=true := by decide +kernel
private theorem ok52 : TriplingDescentWords.accepts test 0 book52 1520 23328=true := by decide +kernel
private theorem ok84 : TriplingDescentWords.accepts test 0 book84 9296 23328=true := by decide +kernel
private theorem ok85 : TriplingDescentWords.accepts test 0 book85 17072 23328=true := by decide +kernel
private theorem ok51 : TriplingDescentWords.accepts test 0 book51 1520 7776=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok52,ok84⟩,ok85⟩
private theorem ok86 : TriplingDescentWords.accepts test 0 book86 4112 7776=true := by decide +kernel
private theorem ok87 : TriplingDescentWords.accepts test 0 book87 6704 7776=true := by decide +kernel
private theorem ok50 : TriplingDescentWords.accepts test 0 book50 1520 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok51,ok86⟩,ok87⟩
private theorem ok88 : TriplingDescentWords.accepts test 0 book88 2384 2592=true := by decide +kernel
private theorem ok48 : TriplingDescentWords.accepts test 0 book48 656 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok49,ok50⟩,ok88⟩
private theorem ok45 : TriplingDescentWords.accepts test 0 book45 80 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok46,ok47⟩,ok48⟩
private theorem ok89 : TriplingDescentWords.accepts test 0 book89 176 288=true := by decide +kernel
private theorem ok90 : TriplingDescentWords.accepts test 0 book90 272 288=true := by decide +kernel
private theorem ok44 : TriplingDescentWords.accepts test 0 book44 80 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok45,ok89⟩,ok90⟩
private theorem ok41 : TriplingDescentWords.accepts test 0 book41 16 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok42,ok43⟩,ok44⟩
private theorem ok4 : TriplingDescentWords.accepts test 0 book4 0 16=true := Bool.and_eq_true_iff.mpr ⟨ok5,ok41⟩
private theorem ok91 : TriplingDescentWords.accepts test 0 book91 8 16=true := by decide +kernel
private theorem ok3 : TriplingDescentWords.accepts test 0 book3 0 8=true := Bool.and_eq_true_iff.mpr ⟨ok4,ok91⟩
private theorem ok92 : TriplingDescentWords.accepts test 0 book92 4 8=true := by decide +kernel
private theorem ok2 : TriplingDescentWords.accepts test 0 book2 0 4=true := Bool.and_eq_true_iff.mpr ⟨ok3,ok92⟩
private theorem ok96 : TriplingDescentWords.accepts test 0 book96 2 32=true := by decide +kernel
private theorem ok118 : TriplingDescentWords.accepts test 0 book118 18 32=true := by decide +kernel
private theorem ok95 : TriplingDescentWords.accepts test 0 book95 2 16=true := Bool.and_eq_true_iff.mpr ⟨ok96,ok118⟩
private theorem ok150 : TriplingDescentWords.accepts test 0 book150 10 32=true := by decide +kernel
private theorem ok172 : TriplingDescentWords.accepts test 0 book172 26 32=true := by decide +kernel
private theorem ok149 : TriplingDescentWords.accepts test 0 book149 10 16=true := Bool.and_eq_true_iff.mpr ⟨ok150,ok172⟩
private theorem ok94 : TriplingDescentWords.accepts test 0 book94 2 8=true := Bool.and_eq_true_iff.mpr ⟨ok95,ok149⟩
private theorem ok196 : TriplingDescentWords.accepts test 0 book196 6 32=true := by decide +kernel
private theorem ok218 : TriplingDescentWords.accepts test 0 book218 22 32=true := by decide +kernel
private theorem ok195 : TriplingDescentWords.accepts test 0 book195 6 16=true := Bool.and_eq_true_iff.mpr ⟨ok196,ok218⟩
private theorem ok240 : TriplingDescentWords.accepts test 0 book240 14 16=true := by decide +kernel
private theorem ok194 : TriplingDescentWords.accepts test 0 book194 6 8=true := Bool.and_eq_true_iff.mpr ⟨ok195,ok240⟩
private theorem ok93 : TriplingDescentWords.accepts test 0 book93 2 4=true := Bool.and_eq_true_iff.mpr ⟨ok94,ok194⟩
private theorem ok1 : TriplingDescentWords.accepts test 0 book1 0 2=true := Bool.and_eq_true_iff.mpr ⟨ok2,ok93⟩
private theorem ok269 : TriplingDescentWords.accepts test 0 book269 1 96=true := by decide +kernel
private theorem ok270 : TriplingDescentWords.accepts test 0 book270 33 96=true := by decide +kernel
private theorem ok292 : TriplingDescentWords.accepts test 0 book292 65 96=true := by decide +kernel
private theorem ok268 : TriplingDescentWords.accepts test 0 book268 1 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok269,ok270⟩,ok292⟩
private theorem ok305 : TriplingDescentWords.accepts test 0 book305 17 32=true := by decide +kernel
private theorem ok267 : TriplingDescentWords.accepts test 0 book267 1 16=true := Bool.and_eq_true_iff.mpr ⟨ok268,ok305⟩
private theorem ok306 : TriplingDescentWords.accepts test 0 book306 9 16=true := by decide +kernel
private theorem ok266 : TriplingDescentWords.accepts test 0 book266 1 8=true := Bool.and_eq_true_iff.mpr ⟨ok267,ok306⟩
private theorem ok307 : TriplingDescentWords.accepts test 0 book307 5 8=true := by decide +kernel
private theorem ok265 : TriplingDescentWords.accepts test 0 book265 1 4=true := Bool.and_eq_true_iff.mpr ⟨ok266,ok307⟩
private theorem ok336 : TriplingDescentWords.accepts test 0 book336 3 4=true := by decide +kernel
private theorem ok264 : TriplingDescentWords.accepts test 0 book264 1 2=true := Bool.and_eq_true_iff.mpr ⟨ok265,ok336⟩
private theorem ok0 : TriplingDescentWords.accepts test 0 book0 0 1=true := Bool.and_eq_true_iff.mpr ⟨ok1,ok264⟩
theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {parent : ℕ} (k : ℕ)
    (room : 5986+9216*k≤rank base parent)
    (below : TriplingAgreementBelowWith (rank base) P parent) : P (947+1458*k)↔P 1 := by
  obtain ⟨a,s,j,p,rep,ok⟩:=TriplingDescentWords.covers_tree book0 0 1 k ok0
  simp only [one_mul,zero_add] at rep
  have val : value (wallet a s) j=5986+9216*k := by rw [rep];dsimp [value,wallet];ring
  have fval (grade : ℕ) (pos : 0<grade) : value (form grade a s) j=grade*(316+486*k)-1 := by
    have lower := Nat.mul_pos pos (show 0<316+486*a by omega)
    rw [rep];dsimp only [value,form]
    simp only [Nat.mul_add,Nat.mul_assoc] at *
    omega
  have pay := fun n pos cost => initial_interval (P:=P) (V:=rank base) hp (prices hb) below (n:=n) pos cost
  have wallet' : value (wallet a s) j≤rank base parent := val ▸ room
  have get (grade : ℕ) (pos : 0<grade) (w : List ℕ)
      (pass : accepts rule (interval w) (wallet a s) (form grade a s) (1,0)=true) :
      P (grade*(316+486*k)-1)↔P 1 := by
    have h:=sound hp (prices hb) below pay _ _ _ _ j wallet' pass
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
      have hit:=sound hp (prices hb) below pay target (wallet a s) (105+162*a,162*s) (form 3 a s) j wallet' ok
      have aval : value (105+162*a,162*s) j=105+162*k := by rw [rep];dsimp only [value];ring
      rw [aval,fval 3 (by decide)] at hit
      exact hit.symm.trans (pay _ (by omega) ((show 38*(105+162*k)<5986+9216*k by omega).trans_le room))

/-- Both physical cofactors are funded at the original parent. -/
theorem cofactors {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (2*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (2*u)) : (P u↔P 1) ∧ (P v↔P 1) := by
  let k:=u/4608
  have uk : u=2993+4608*k := coordinatesA adm (Nat.odd_iff.mp odd) shape
  have vk : v=947+1458*k := by clear * -uk shape;omega
  have low:=TriplingClockEightPairReduction.middle_labels (D:=4) hp (Or.inl rfl) shape
    (show 3*(316+486*k)=v+1 by omega)
  have foot := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (TriplingClockEightThirdPriceBank.extends_rank base _)))
  have funded : P (316+486*k)↔P 1 := by
    have edge := triple_odd hp (q:=316+486*k) (a:=105+162*k) (by omega)
      (Nat.odd_iff.mpr (by omega))
    exact edge.trans (initial_interval hp (prices hb) below (by omega)
      ((show 38*(105+162*k)<2*u by clear * -uk;omega).trans_le foot))
  exact ⟨low.trans funded, by rw [vk];exact receiver hp hb k ((show 5986+9216*k=2*u by omega) ▸ foot) below⟩

/-- The full parent comparison in the depth-one, fourth-exponent profile of clock eight. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (2*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (2*u)) : P (2*u)↔P (9*(2*u)-1) := by
  obtain ⟨pu,pv⟩:=cofactors hp hb odd adm shape below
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
private theorem path1_0_ok : accepts rule path1_0 (7876,18432) (207,486) (1,0)=true := by decide +kernel
theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {parent : ℕ} (k : ℕ)
    (room : 7876+18432*k≤rank base parent)
    (below : TriplingAgreementBelowWith (rank base) P parent) :
    P (623+1458*k)↔P 1 := by
  let B := 7876+18432*k
  let q := 208+486*k
  let g := 739+1728*k
  have floor : B≤rank base parent := room
  have pay := fun n pos cost => initial_interval (P:=P) (V:=rank base) (B:=parent) (n:=n) hp (prices hb) below pos cost
  have funded : P q↔P 1 := by
    have h := labels hp (shortcutFork_halvings 1 (104+243*k))
    rw [show 2^1*(104+243*k)=q by dsimp only [q];omega] at h
    exact h.trans (pay _ (by omega) ((show 38*(104+243*k)<B by dsimp only [B];omega).trans_le floor))
  by_cases bad : g%4782969=4782952
  · obtain ⟨t,kt⟩:=charged_index bad
    have wallet : value (1020366532,3265173504) t≤rank base parent := by
      apply le_trans _ floor;dsimp only [value,B];omega
    have r:=sound hp (prices hb) below pay (fund "IDDDIIIIDDDIIDDIIIRH")
      (1020366532,3265173504) (80712587,258280326) (1,0) t wallet (by decide +kernel)
    have lhs : value (80712587,258280326) t=623+1458*k := by dsimp only [value];omega
    rw [lhs] at r
    simpa only [value,zero_mul,Nat.add_zero] using r
  · have belowq : P (q-1)↔P 1 := by
      have r:=sound hp (prices hb) below pay path1_0 (7876,18432) (207,486) (1,0) k floor path1_0_ok
      have lhs : value (207,486) k=q-1 := by dsimp only [value,q];omega
      rw [lhs] at r;simpa only [value,zero_mul,Nat.add_zero] using r
    have six : rank base g≤6*g := by
      rw [TriplingClockEightThirdPriceBank.off base (by dsimp only [g];clear * -k;omega : g%4608≠2323),
        TriplingClockEightWeakPriceBank.rank_eq_of_off base (by dsimp only [g];omega : g%2359296≠226540)]
      exact safe hb (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega) bad
        (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega)
        (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega)
    have edge := below g (by dsimp [g];omega) (by dsimp [g];omega)
      (six.trans_lt ((show 6*g<B by dsimp only [g,B];omega).trans_le floor))
    have lhs := sound hp (prices hb) below pay (.join (decode "OOHHH") []) (7876,18432) (739,1728) (208,486) k floor (by decide +kernel)
    have rhs := sound hp (prices hb) below pay (.join (decode "HOHHO") []) (7876,18432) (6650,15552) (1871,4374) k floor (by decide +kernel)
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
theorem cofactors {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (4*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (4*u)) :
    (P u↔P 1) ∧ (P v↔P 1) := by
  let k:=u/4608
  have hv:=Nat.odd_iff.mp odd
  have uk : u=1969+4608*k := coordinatesB adm hv shape
  have vk : v=623+1458*k := by clear * -shape uk;omega
  have qv : 3*(208+486*k)=v+1 := by clear * -vk;omega
  have floor := (extendedTriplingWeight_ge (4*u)).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (TriplingClockEightThirdPriceBank.extends_rank base _)))
  have fq : P (208+486*k)↔P 1 := by
    have link := labels hp (shortcutFork_halvings 1 (104+243*k))
    rw [show 2^1*(104+243*k)=208+486*k by omega] at link
    exact link.trans (initial_interval hp (prices hb) below (by omega)
      ((show 38*(104+243*k)<4*u by clear * -uk;omega).trans_le floor))
  have pu := TriplingClockEightPairReduction.middle_labels (D:=4) hp (Or.inl rfl) shape qv
  have bb : 4*u=7876+18432*k := by omega
  rw [bb] at below
  exact ⟨pu.trans fq,(show P v↔P 1 by rw [vk]; exact receiver hp hb k ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (TriplingClockEightThirdPriceBank.extends_rank base _)))) below)⟩

/-- All odd upper cofactors in this depth-two clock-eight profile satisfy the parent comparison. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (4*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  obtain ⟨pu,pv⟩:=cofactors hp hb odd adm shape below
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
private def test (a s _ : ℕ) (p : List ℕ) : Bool :=
  accepts rule (.interval p []) (6616+36864*a,36864*s) (785+4374*a,4374*s) (1,0)
private theorem checked : TriplingDescentWords.accepts test 0 book 0 1=true := by decide +kernel

theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {parent : ℕ} (k : ℕ)
    (room : 6616+36864*k≤rank base parent)
    (below : TriplingAgreementBelowWith (rank base) P parent) :
    P (785+4374*k)↔P 1 := by
  obtain ⟨a,s,j,p,t,ok⟩:=TriplingDescentWords.covers_tree book 0 1 k checked
  simp only [zero_add,one_mul] at t
  have bvalue : value (6616+36864*a,36864*s) j=6616+36864*k := by
    rw [t];dsimp only [value];ring
  have vvalue : value (785+4374*a,4374*s) j=785+4374*k := by
    rw [t];dsimp only [value];ring
  have hit:=sound hp (prices hb) below
    (fun n pos cost => initial_interval hp (prices hb) below pos cost)
    (.interval p []) _ _ _ j (bvalue ▸ room) ok
  rw [vvalue] at hit
  simpa only [value,zero_mul,Nat.add_zero] using hit

/-- Both cofactors are funded for the entire physical depth-three, exponent-five row. -/
theorem cofactors {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (8*u)%9=1) (shape : 243*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (8*u)) :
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
  have floor := (extendedTriplingWeight_ge (8*u)).trans ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (TriplingClockEightThirdPriceBank.extends_rank base _)))
  have funded : P (262+1458*k)↔P 1 := by
    have h:=labels hp (shortcutFork_halvings 1 (131+729*k))
    rw [show 2^1*(131+729*k)=262+1458*k by omega] at h
    exact h.trans (initial_interval hp (prices hb) below (by omega)
      ((show 38*(131+729*k)<8*u by clear * -uk;omega).trans_le floor))
  have low := TriplingClockEightPairReduction.middle_labels (D:=5) hp (Or.inr rfl) shape
    (show 3*(262+1458*k)=v+1 by omega)
  exact ⟨low.trans funded,by rw [vk];exact receiver hp hb k (bk ▸ floor) below⟩

/-- The full parent comparison, with no residual cofactor or price guard. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (8*u)%9=1) (shape : 243*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (8*u)) :
    P (8*u)↔P (9*(8*u)-1) := by
  obtain ⟨pu,pv⟩:=cofactors hp hb odd adm shape below
  have up := triplingUpperHalving_upperLabel hp (h:=3) (d:=5) (v:=v)
    (show 0<u by omega) (by decide : 2≤8) (Or.inl rfl) shape
  have lo := labels hp (shortcutFork_halvings 3 u)
  exact lo.trans (pu.trans (pv.symm.trans up.symm))

#print axioms receiver
#print axioms cofactors
#print axioms agreement
end Three
end CollatzConjecture.TriplingClockEightThirdMiddle
