import Collatz.Community.Ledger.TriplingDyadicRankHighClocks
import Collatz.Community.Ledger.TriplingDyadicRankInterval
import Collatz.Community.Ledger.TriplingClockTenEvenProfiles
import Collatz.Community.Ledger.TriplingClockEightThirdSigned
import Collatz.Community.Ledger.TriplingClockEightMiddleSandwich

/-! The fourth exponent at depth two has a funded upper cofactor. The previous
interval words on q−1 are priced at the original physical parent. -/
namespace CollatzConjecture.TriplingClockEightDepthTwoFourth
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockNineZeroPriceBank
open private coordinates from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private coordinatesB from Collatz.Community.Ledger.TriplingClockEightMiddleSandwich
open private safe from Collatz.Community.Ledger.TriplingClockEightThirdSigned
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

private def fund (w : String) : Route := .interval (decode w) []
private def path32_0 : Route := (fund "OOOOHHI")
private theorem path32_0_ok : accepts rule path32_0 (7876,589824) (207,15552) (1,0)=true := by decide +kernel
private def path64_16 : Route := (.split (.split (.split (fund "OOOOHOHOHH") (fund "OOOOHOHOHODDIDDIDROOHHH")) (.split (.split (fund "OOOOHOHGIDDIDIDDIRHORH") (fund "OODDDGOOOHHHHOROOHODDIRHI")) (fund "OOOOHOHGIDDIDIDDIRHORH"))) (fund "OOOOHOHH"))
private theorem path64_16_ok : accepts rule path64_16 (302788,1179648) (7983,31104) (1,0)=true := by decide +kernel
private def path64_48 : Route := (.split (.split (.split (fund "OOOOHOOOHHIDDDDDIDIDDIRHORH") (fund "OOOOHODDIIIIDDIDGOHOOOHHHHORHOHH")) (fund "OOOOHODDIIIIIGHOOHOHOOHODDIRHODDDDIDIDDIRHORH")) (.split (fund "OOOOHOOHHI") (.split (.split (fund "ODGOHHIDIIGHOHOOHODDIRHOOHHOHHI") (.split (fund "OOOOHODDIIIIIGHOOHOHOOOOHODDIIIRHH") (fund "OOOOHOOHODDIIDGOHHIDIIGHOHOHHOHHIDDDIIIDIIIIRH"))) (fund "ODGOHHIDIIGHOHOOHOHHHHII"))))
private theorem path64_48_ok : accepts rule path64_48 (892612,1179648) (23535,31104) (1,0)=true := by decide +kernel
private def path32_16 : Route := .split path64_16 path64_48
private theorem path32_16_ok : accepts rule path32_16 (302788,589824) (7983,15552) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path64_16_ok,path64_48_ok⟩
private def path16_0 : Route := .split path32_0 path32_16
private theorem path16_0_ok : accepts rule path16_0 (7876,294912) (207,7776) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path32_0_ok,path32_16_ok⟩
private def path32_8 : Route := (fund "ODDIDIDDGOOHHHHHOHHHHI")
private theorem path32_8_ok : accepts rule path32_8 (155332,589824) (4095,15552) (1,0)=true := by decide +kernel
private def path64_24 : Route := (fund "OOOOOHHIDIII")
private theorem path64_24_ok : accepts rule path64_24 (450244,1179648) (11871,31104) (1,0)=true := by decide +kernel
private def path128_56 : Route := (.split (fund "OOOOOHOHHI") (.split (.split (fund "OOOOOHOHOHODDIDDIDIDDDDIIRHHOHOHOHHI") (fund "OOOOOHOHOHHI")) (.split (.split (fund "OOODDDGOOOHHHHOROOHODDIRHODDDDIDIIIIIRH") (fund "ODGOHHIDIIGHOHGHOOOHHHHHHIDDDDIRHOR")) (fund "ODGOHHOHHOOOHHIDIR"))))
private theorem path128_56_ok : accepts rule path128_56 (1040068,2359296) (27423,62208) (1,0)=true := by decide +kernel
private def path256_120 : Route := (fund "ODGOHHOHHOHHI")
private theorem path256_120_ok : accepts rule path256_120 (2219716,4718592) (58527,124416) (1,0)=true := by decide +kernel
private def path512_248 : Route := (.split (fund "ODGOHHOHHOHOHHI") (fund "ODGOHHIDIIGHOHOOOHHIDIDGOHOHHOHHIDIDIDDDIIIRHHHI"))
private theorem path512_248_ok : accepts rule path512_248 (4579012,9437184) (120735,248832) (1,0)=true := by decide +kernel
private def path512_504 : Route := (.split (.split (fund "ODGOHHOHHIDDGOOHOHHHHIDGOHHIDIIDIDDDIIIRHHHI") (.split (fund "OOOOOHOOHODDIIDGOHHHHHHIDGOHHIDIIDDDIIIDIDDIRHORH") (fund "ODGOHHOHHOHOOHHH"))) (.split (.split (fund "ODGOHHOHHOHODDIIDGOHHHHHHHH") (fund "OOOOOHOOHOHHH")) (.split (.split (fund "ODGOHHIDIIGHOHOOOHHIDIDGOHOHHOOOOHHIDIIIIDIDDDIIIRHHHI") (fund "OOOOOHOOHOHOHHI")) (fund "OOOOOHOOHODDIIDGOHHHHOHODDIIDDIIDROOOOHODDIIIRHHH"))))
private theorem path512_504_ok : accepts rule path512_504 (9297604,9437184) (245151,248832) (1,0)=true := by decide +kernel
private def path256_248 : Route := .split path512_248 path512_504
private theorem path256_248_ok : accepts rule path256_248 (4579012,4718592) (120735,124416) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path512_248_ok,path512_504_ok⟩
private def path128_120 : Route := .split path256_120 path256_248
private theorem path128_120_ok : accepts rule path128_120 (2219716,2359296) (58527,62208) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path256_120_ok,path256_248_ok⟩
private def path64_56 : Route := .split path128_56 path128_120
private theorem path64_56_ok : accepts rule path64_56 (1040068,1179648) (27423,31104) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path128_56_ok,path128_120_ok⟩
private def path32_24 : Route := .split path64_24 path64_56
private theorem path32_24_ok : accepts rule path32_24 (450244,589824) (11871,15552) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path64_24_ok,path64_56_ok⟩
private def path16_8 : Route := .split path32_8 path32_24
private theorem path16_8_ok : accepts rule path16_8 (155332,294912) (4095,7776) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path32_8_ok,path32_24_ok⟩
private def path8_0 : Route := .split path16_0 path16_8
private theorem path8_0_ok : accepts rule path8_0 (7876,147456) (207,3888) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path16_0_ok,path16_8_ok⟩
private def path8_4 : Route := (.split (.split (fund "ODGOHHHOODDDDIDIDIRHOHOOHHHHI") (.split (fund "OOOHOHODDDDDDDDIIRHHOHOHHH") (fund "OOOHOHH"))) (fund "OOOHH"))
private theorem path8_4_ok : accepts rule path8_4 (81604,147456) (2151,3888) (1,0)=true := by decide +kernel
private def path4_0 : Route := .split path8_0 path8_4
private theorem path4_0_ok : accepts rule path4_0 (7876,73728) (207,1944) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path8_0_ok,path8_4_ok⟩
private def path32_2 : Route := (.split (.split (.split (fund "OOHOOOOHODDIIIDDDDIDIRHOHOHHH") (fund "OOHOOOOHHI")) (.split (.split (fund "OOHOOOOOHHIDIII") (fund "OOHOOOOOHODDIIIIDDDDIDIRHOHOHHH")) (.split (.split (fund "OOHOOOOOOHHIDIIII") (fund "OOHOOOOOOHODDIIIIIDDDDIDIRHOHOHHH")) (fund "ODGOHOHOOOOHODDIIIIDDIDROOHHHHHH")))) (fund "ODDIDIDDGOOHHHHHOOOOHHIDIRH"))
private theorem path32_2_ok : accepts rule path32_2 (44740,589824) (1179,15552) (1,0)=true := by decide +kernel
private def path32_18 : Route := (.split (fund "OOHOOHODDIDDDDIDIRHOHOHHH") (fund "OOHOOHH"))
private theorem path32_18_ok : accepts rule path32_18 (339652,589824) (8955,15552) (1,0)=true := by decide +kernel
private def path16_2 : Route := .split path32_2 path32_18
private theorem path16_2_ok : accepts rule path16_2 (44740,294912) (1179,7776) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path32_2_ok,path32_18_ok⟩
private def path16_10 : Route := (fund "OOHOH")
private theorem path16_10_ok : accepts rule path16_10 (192196,294912) (5067,7776) (1,0)=true := by decide +kernel
private def path8_2 : Route := .split path16_2 path16_10
private theorem path8_2_ok : accepts rule path8_2 (44740,147456) (1179,3888) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path16_2_ok,path16_10_ok⟩
private def path8_6 : Route := (fund "OOHH")
private theorem path8_6_ok : accepts rule path8_6 (118468,147456) (3123,3888) (1,0)=true := by decide +kernel
private def path4_2 : Route := .split path8_2 path8_6
private theorem path4_2_ok : accepts rule path4_2 (44740,73728) (1179,1944) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path8_2_ok,path8_6_ok⟩
private def path2_0 : Route := .split path4_0 path4_2
private theorem path2_0_ok : accepts rule path2_0 (7876,36864) (207,972) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path4_0_ok,path4_2_ok⟩
private def path2_1 : Route := (fund "OH")
private theorem path2_1_ok : accepts rule path2_1 (26308,36864) (693,972) (1,0)=true := by decide +kernel
private def path1_0 : Route := .split path2_0 path2_1
private theorem path1_0_ok : accepts rule path1_0 (7876,18432) (207,486) (1,0)=true := Bool.and_eq_true_iff.mpr ⟨path2_0_ok,path2_1_ok⟩

private theorem charged_index {k : ℕ} (h : (739+1728*k)%4782969=4782952) :
    ∃ t, k=55358+177147*t := by
  obtain ⟨t,ht⟩:=coordinates (q:=739+1728*k) (M:=64) (N:=4782969) (r:=95659363)
    (by decide) (by decide) (show (739+1728*k)%64=35 by omega) h
  exact ⟨t,by clear * -ht;omega⟩

/-- The entire upper-cofactor progression is funded at any original parent with
the displayed budget; no induction hypothesis at an auxiliary parent is needed. -/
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
    have six : rank base g≤6*g := safe hb (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega) bad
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
  have fq := (TriplingClockEightFundedBase.sites (d:=2) (D:=4) hp hb odd adm (Or.inl rfl)
    (Or.inl rfl) shape below).2.1
  rw [show (v+1)/3=208+486*k by omega] at fq
  have pu := TriplingClockEightPairReduction.middle_labels (D:=4) hp (Or.inl rfl) shape qv
  have bb : 4*u=7876+18432*k := by omega
  rw [bb] at below
  exact ⟨pu.trans fq,(show P v↔P 1 by rw [vk]; exact receiver hp hb k ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans (bounds hb _).1)) below)⟩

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
end CollatzConjecture.TriplingClockEightDepthTwoFourth
