import Collatz.Community.Ledger.SignedCycleSeventhWholeTransfer

namespace CollatzConjecture.SignedCycleSeventhBookCover
open Function
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (value)
open Row314FootRank (b243_112 Foot)
open Row314MiddleFootprints (Allowed SixDonor)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314ShieldFloor (joint Kept')
open Row314StratifiedPrice (Floor)
open private cGate aGate cMem aMem along upper_chart kept fiveLive named_off from Collatz.Community.Ledger.SignedCycleSeventhWholeTransfer
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1300

abbrev caller (j : ℕ) := 248306482+169869312*j
abbrev helper (j : ℕ) := 165537586+113246208*j
abbrev source (j : ℕ) := 1636786+1119744*j

private theorem cFoot (j : ℕ) : Foot (caller j) := by
  refine ⟨_,.of243_112,cGate,cMem,?_⟩
  change caller j%169869312=248306482%169869312
  exact Nat.add_mul_mod_self_left _ _ _

private theorem aFoot (j : ℕ) : Foot (helper j) := by
  refine ⟨_,.of243_112,aGate,aMem,?_⟩
  change helper j%113246208=165537586%113246208
  exact Nat.add_mul_mod_self_left _ _ _

theorem both_donors (j : ℕ) : SixDonor (caller j) ∧ SixDonor (helper j) := by
  have phase : (source j-946)/4608%81=31 := by unfold source; omega
  have earlier : Row314ChooseSix.Earlier CheapSix (source j) :=
    .inr (SignedCycleSeventhWholeTransfer.noSelected phase)
  exact ⟨⟨source j,earlier,⟨⟨1636786,1119744⟩,b243_112,.b243_112,cGate,cMem,j,rfl,rfl⟩⟩,
    ⟨source j,earlier,⟨⟨1636786,1119744⟩,b243_112,.b243_112,aGate,aMem,j,rfl,rfl⟩⟩⟩

private theorem caller_charged (j L : ℕ) : joint L (caller j)=2^65*caller j := by
  have five : caller j%2304=2098 := by unfold caller; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (caller j) := by
    unfold Row314OwnThreeFourFive.Raised caller
    omega
  have off : ¬(2^22:ℕ)∣3*caller j-278 := by
    rintro ⟨k,eq⟩
    unfold caller at eq
    norm_num at eq
    omega
  have noFloor : ¬Floor LowDonors (caller j) := SignedCycleSeventhNoFloor.not_floor (by
    unfold caller SignedCycleSeventhNoFloor.modulus SignedCycleSeventhNoFloor.residue
    omega)
  have bare : Row314MiddleRaise.Promoted (fun _ => True) (caller j) :=
    ⟨five,nr,.inl (cFoot j),noFloor,trivial⟩
  rw [show joint L (caller j)=Row314ShieldFloor.price' Allowed (caller j)*caller j from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),
    Row314ShieldFloor.off (kept (cFoot j) (both_donors j).1).2,Row314MiddleRaise.old_middle bare] <;> rfl

private theorem helper_bounded (j L : ℕ) : joint L (helper j)≤2^65*helper j := by
  have five : helper j%2304=2098 := by unfold helper; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (helper j) := by
    unfold Row314OwnThreeFourFive.Raised helper
    omega
  have off : ¬(2^22:ℕ)∣3*helper j-278 := by
    rintro ⟨k,eq⟩
    unfold helper at eq
    norm_num at eq
    omega
  have active := kept (aFoot j) (both_donors j).2
  rw [show joint L (helper j)=Row314ShieldFloor.price' Allowed (helper j)*helper j from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),Row314ShieldFloor.off active.2,
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : helper j%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : helper j%576≠82)]
  exact Nat.mul_le_mul_right _ (Row314StratifiedPrice.at_middle grade five nr active.1 (.inl (aFoot j)))

/-- The actual current-rank comparison holds at every index at which the
listed pair has both ordinary contacts, with no prior Floor condition. -/
theorem paid_of_contacts (j L : ℕ)
    (left : Row314SmallerTransfers.Meets (caller j) (helper j))
    (right : Row314SmallerTransfers.Meets (9*caller j-1) (9*helper j-1)) :
    ∃ h, caller j=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  let v := (caller j-2098)/2304
  have form : caller j=82+288*(7+8*v) := by unfold v caller; omega
  have phase : v%4096=1275 := by unfold v caller; omega
  have off := named_off phase
  have protectedC := kept (cFoot j) (both_donors j).1
  have pos : 0<helper j := by unfold helper; omega
  have unit : helper j%9=1 := by unfold helper; omega
  have size : helper j<caller j := by unfold helper caller; omega
  refine ⟨7+8*v,form,⟨Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩,?_⟩
  · change Kept' (82+288*(7+8*v))
    rwa [←form]
  rw [form] at left right
  refine Or.inr (Or.inr (Or.inl ⟨helper j,pos,unit,?_,left,right⟩))
  change _<joint L (82+288*(7+8*v))
  rw [←form,caller_charged]
  exact (helper_bounded j L).trans_lt (Nat.mul_lt_mul_of_pos_left size (by decide))

structure Cell where
  start : ℕ
  step : ℕ
  clock : ℕ

private def correct (c : Cell) : Prop :=
  2^c.clock∣169869312*c.step ∧ 2^(c.clock+1)∣113246208*c.step ∧
  2^28∣9*169869312*c.step ∧ 2^29∣9*113246208*c.step ∧
  shortcutStep^[c.clock] (caller c.start)=shortcutStep^[c.clock+1] (helper c.start) ∧
  shortcutSlope c.clock (caller c.start)*((169869312*c.step)/2^c.clock)=
    shortcutSlope (c.clock+1) (helper c.start)*((113246208*c.step)/2^(c.clock+1)) ∧
  shortcutStep^[28] (9*caller c.start-1)=shortcutStep^[29] (9*helper c.start-1) ∧
  shortcutSlope 28 (9*caller c.start-1)*((9*169869312*c.step)/2^28)=
    shortcutSlope 29 (9*helper c.start-1)*((9*113246208*c.step)/2^29)

private instance (c : Cell) : Decidable (correct c) := by unfold correct; infer_instance

private theorem paid_of_cell (c : Cell) (verified : correct c) (z L : ℕ) :
    ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h := by
  obtain ⟨lc,la,uc,ua,left,ls,right,rs⟩ := verified
  have cc : caller (c.start+c.step*z)=caller c.start+(169869312*c.step)*z := by unfold caller; ring
  have aa : helper (c.start+c.step*z)=helper c.start+(113246208*c.step)*z := by unfold helper; ring
  apply paid_of_contacts
  · refine ⟨c.clock,c.clock+1,?_⟩
    rw [cc,aa,along _ _ _ _ lc,along _ _ _ _ la,left,ls]
  have cPos : 0<caller c.start := by unfold caller; omega
  have aPos : 0<helper c.start := by unfold helper; omega
  have cu : 9*caller (c.start+c.step*z)-1=
      (9*caller c.start-1)+(9*169869312*c.step)*z := by
    rw [cc]
    simpa only [Nat.mul_assoc] using upper_chart (caller c.start) (169869312*c.step) z cPos
  have au : 9*helper (c.start+c.step*z)-1=
      (9*helper c.start-1)+(9*113246208*c.step)*z := by
    rw [aa]
    simpa only [Nat.mul_assoc] using upper_chart (helper c.start) (113246208*c.step) z aPos
  refine ⟨28,29,?_⟩
  rw [cu,au,along _ _ _ _ uc,along _ _ _ _ ua,right,rs]

private def page0 : List Cell := [
  ⟨724,4096,33⟩,
  ⟨7892,8192,34⟩,
  ⟨1464,16384,35⟩,
  ⟨1748,16384,35⟩,
  ⟨9428,16384,35⟩,
  ⟨3028,32768,36⟩,
  ⟨29908,32768,36⟩,
  ⟨14036,32768,36⟩,
  ⟨5560,32768,36⟩,
  ⟨25784,32768,36⟩,
  ⟨62904,65536,37⟩,
  ⟨45396,65536,37⟩,
  ⟨64724,65536,37⟩,
  ⟨27604,65536,37⟩,
  ⟨48596,65536,37⟩,
  ⟨23992,65536,37⟩,
  ⟨58296,65536,37⟩,
  ⟨41812,65536,37⟩,
  ⟨54484,65536,37⟩,
  ⟨54996,65536,37⟩,
  ⟨17592,65536,37⟩,
  ⟨43988,131072,38⟩,
  ⟨24788,131072,38⟩,
  ⟨127444,131072,38⟩,
  ⟨107448,131072,38⟩,
  ⟨73144,131072,38⟩,
  ⟨57784,131072,38⟩,
  ⟨47032,131072,38⟩,
  ⟨13752,131072,38⟩,
  ⟨29880,131072,38⟩]

private theorem checked0 : page0.all (fun c => decide (correct c)) = true := by decide +kernel

private def page1 : List Cell := [
  ⟨99512,131072,38⟩,
  ⟨58196,131072,38⟩,
  ⟨7124,131072,38⟩,
  ⟨81748,131072,38⟩,
  ⟨29012,131072,38⟩,
  ⟨124244,131072,38⟩,
  ⟨56916,131072,38⟩,
  ⟨113876,131072,38⟩,
  ⟨10836,131072,38⟩,
  ⟨5332,131072,38⟩,
  ⟨38612,131072,38⟩,
  ⟨32212,131072,38⟩,
  ⟨195668,262144,39⟩,
  ⟨15572,262144,39⟩,
  ⟨20152,262144,39⟩,
  ⟨253396,262144,39⟩,
  ⟨64980,262144,39⟩,
  ⟨89684,262144,39⟩,
  ⟨180052,262144,39⟩,
  ⟨140216,262144,39⟩,
  ⟨105912,262144,39⟩,
  ⟨156088,262144,39⟩,
  ⟨952,262144,39⟩,
  ⟨134072,262144,39⟩,
  ⟨228792,262144,39⟩,
  ⟨219320,262144,39⟩,
  ⟨25428,262144,39⟩,
  ⟨240824,262144,39⟩,
  ⟨165176,262144,39⟩,
  ⟨193720,262144,39⟩]

private theorem checked1 : page1.all (fun c => decide (correct c)) = true := by decide +kernel

private def page2 : List Cell := [
  ⟨66744,262144,39⟩,
  ⟨234452,262144,39⟩,
  ⟨112056,262144,39⟩,
  ⟨164948,262144,39⟩,
  ⟨103636,262144,39⟩,
  ⟨25940,262144,39⟩,
  ⟨239060,262144,39⟩,
  ⟨11220,262144,39⟩,
  ⟨66388,262144,39⟩,
  ⟨254164,262144,39⟩,
  ⟨170964,262144,39⟩,
  ⟨203988,262144,39⟩,
  ⟨250196,262144,39⟩,
  ⟨61780,262144,39⟩,
  ⟨29140,262144,39⟩,
  ⟨37460,262144,39⟩,
  ⟨109140,262144,39⟩,
  ⟨71380,262144,39⟩,
  ⟨153172,262144,39⟩,
  ⟨260820,262144,39⟩,
  ⟨79800,262144,39⟩,
  ⟨318420,524288,40⟩,
  ⟨76756,524288,40⟩,
  ⟨11704,524288,40⟩,
  ⟨347220,524288,40⟩,
  ⟨130132,524288,40⟩,
  ⟨474324,524288,40⟩,
  ⟨150740,524288,40⟩,
  ⟨96184,524288,40⟩,
  ⟨347832,524288,40⟩]

private theorem checked2 : page2.all (fun c => decide (correct c)) = true := by decide +kernel

private def page3 : List Cell := [
  ⟨442040,524288,40⟩,
  ⟨318932,524288,40⟩,
  ⟨523732,524288,40⟩,
  ⟨200148,524288,40⟩,
  ⟨237140,524288,40⟩,
  ⟨286292,524288,40⟩,
  ⟨306900,524288,40⟩,
  ⟨69460,524288,40⟩,
  ⟨245588,524288,40⟩,
  ⟨98132,524288,40⟩,
  ⟨356308,524288,40⟩,
  ⟨417748,524288,40⟩,
  ⟨221624,524288,40⟩,
  ⟨467384,524288,40⟩,
  ⟨209336,524288,40⟩,
  ⟨195284,524288,40⟩,
  ⟨315732,524288,40⟩,
  ⟨520532,524288,40⟩,
  ⟨176596,524288,40⟩,
  ⟨225748,524288,40⟩,
  ⟨390328,524288,40⟩,
  ⟨328632,524288,40⟩,
  ⟨74680,524288,40⟩,
  ⟨317752,524288,40⟩,
  ⟨471224,524288,40⟩,
  ⟨472248,524288,40⟩,
  ⟨32184,524288,40⟩,
  ⟨343224,524288,40⟩,
  ⟨415928,524288,40⟩,
  ⟨308152,524288,40⟩]

private theorem checked3 : page3.all (fun c => decide (correct c)) = true := by decide +kernel

private def page4 : List Cell := [
  ⟨14264,524288,40⟩,
  ⟨59576,524288,40⟩,
  ⟨302520,524288,40⟩,
  ⟨852,524288,40⟩,
  ⟨90964,524288,40⟩,
  ⟨394424,524288,40⟩,
  ⟨361784,524288,40⟩,
  ⟨168788,524288,40⟩,
  ⟨492628,524288,40⟩,
  ⟨95316,524288,40⟩,
  ⟨177592,524288,40⟩,
  ⟨304596,524288,40⟩,
  ⟨169172,524288,40⟩,
  ⟨168916,524288,40⟩,
  ⟨173396,524288,40⟩,
  ⟨222548,524288,40⟩,
  ⟨513364,524288,40⟩,
  ⟨431572,524288,40⟩,
  ⟨269524,524288,40⟩,
  ⟨196948,524288,40⟩,
  ⟨180308,524288,40⟩,
  ⟨304084,524288,40⟩,
  ⟨367572,524288,40⟩,
  ⟨365140,524288,40⟩,
  ⟨200788,524288,40⟩,
  ⟨434388,524288,40⟩,
  ⟨57556,524288,40⟩,
  ⟨405716,524288,40⟩,
  ⟨5844,524288,40⟩,
  ⟨87636,524288,40⟩]

private theorem checked4 : page4.all (fun c => decide (correct c)) = true := by decide +kernel

private def page5 : List Cell := [
  ⟨289364,524288,40⟩,
  ⟨199608,524288,40⟩,
  ⟨436820,524288,40⟩,
  ⟨293816,524288,40⟩,
  ⟨51924,524288,40⟩,
  ⟨175288,524288,40⟩,
  ⟨498644,1048576,41⟩,
  ⟨711636,1048576,41⟩,
  ⟨81108,1048576,41⟩,
  ⟨89556,1048576,41⟩,
  ⟨286676,1048576,41⟩,
  ⟨864696,1048576,41⟩,
  ⟨856148,1048576,41⟩,
  ⟨127316,1048576,41⟩,
  ⟨963512,1048576,41⟩,
  ⟨234068,1048576,41⟩,
  ⟨1026104,1048576,41⟩,
  ⟨135764,1048576,41⟩,
  ⟨677048,1048576,41⟩,
  ⟨570808,1048576,41⟩,
  ⟨292180,1048576,41⟩,
  ⟨599508,1048576,41⟩,
  ⟨182868,1048576,41⟩,
  ⟨478292,1048576,41⟩,
  ⟨900692,1048576,41⟩,
  ⟨145336,1048576,41⟩,
  ⟨361556,1048576,41⟩,
  ⟨263252,1048576,41⟩,
  ⟨483412,1048576,41⟩,
  ⟨49236,1048576,41⟩]

private theorem checked5 : page5.all (fun c => decide (correct c)) = true := by decide +kernel

private def page6 : List Cell := [
  ⟨190548,1048576,41⟩,
  ⟨903252,1048576,41⟩,
  ⟨1013688,1048576,41⟩,
  ⟨218708,1048576,41⟩,
  ⟨185940,1048576,41⟩,
  ⟨252088,1048576,41⟩,
  ⟨547000,1048576,41⟩,
  ⟨387028,1048576,41⟩,
  ⟨485844,1048576,41⟩,
  ⟨162744,1048576,41⟩,
  ⟨182996,1048576,41⟩,
  ⟨449720,1048576,41⟩,
  ⟨994260,1048576,41⟩,
  ⟨64952,1048576,41⟩,
  ⟨417364,1048576,41⟩,
  ⟨630356,1048576,41⟩,
  ⟨229204,1048576,41⟩,
  ⟨638804,1048576,41⟩,
  ⟨1011668,1048576,41⟩,
  ⟨790740,1048576,41⟩,
  ⟨45524,1048576,41⟩,
  ⟨361400,1048576,41⟩,
  ⟨535736,1048576,41⟩,
  ⟨380600,1048576,41⟩,
  ⟨830648,1048576,41⟩,
  ⟨208568,1048576,41⟩,
  ⟨216760,1048576,41⟩,
  ⟨787640,1048576,41⟩,
  ⟨521400,1048576,41⟩,
  ⟨166072,1048576,41⟩]

private theorem checked6 : page6.all (fun c => decide (correct c)) = true := by decide +kernel

private def page7 : List Cell := [
  ⟨452792,1048576,41⟩,
  ⟨322232,1048576,41⟩,
  ⟨361300,1048576,41⟩,
  ⟨662740,1048576,41⟩,
  ⟨281812,1048576,41⟩,
  ⟨691924,1048576,41⟩,
  ⟨437972,1048576,41⟩,
  ⟨565460,1048576,41⟩,
  ⟨640212,1048576,41⟩,
  ⟨38100,1048576,41⟩,
  ⟨327892,1048576,41⟩,
  ⟨861908,1048576,41⟩,
  ⟨837844,1048576,41⟩,
  ⟨661204,1048576,41⟩,
  ⟨428472,1048576,41⟩,
  ⟨592824,1048576,41⟩,
  ⟨420436,1048576,41⟩,
  ⟨830036,1048576,41⟩,
  ⟨756664,1048576,41⟩,
  ⟨564436,1048576,41⟩,
  ⟨602296,1048576,41⟩,
  ⟨720852,1048576,41⟩,
  ⟨4536,1048576,41⟩,
  ⟨651348,1048576,41⟩,
  ⟨326356,1048576,41⟩,
  ⟨975060,1048576,41⟩,
  ⟨610644,1048576,41⟩,
  ⟨815700,1048576,41⟩,
  ⟨44344,1048576,41⟩,
  ⟨962360,1048576,41⟩]

private theorem checked7 : page7.all (fun c => decide (correct c)) = true := by decide +kernel

private def page8 : List Cell := [
  ⟨468280,1048576,41⟩,
  ⟨492856,1048576,41⟩,
  ⟨984376,1048576,41⟩,
  ⟨448824,1048576,41⟩,
  ⟨341176,1048576,41⟩,
  ⟨562004,1048576,41⟩,
  ⟨637240,1048576,41⟩,
  ⟨1012820,1048576,41⟩,
  ⟨906580,1048576,41⟩,
  ⟨454484,1048576,41⟩,
  ⟨200532,1048576,41⟩,
  ⟨328020,1048576,41⟩,
  ⟨708948,1048576,41⟩,
  ⟨1008468,1048576,41⟩,
  ⟨566612,1048576,41⟩,
  ⟨836948,1048576,41⟩,
  ⟨353620,1048576,41⟩,
  ⟨656212,1048576,41⟩,
  ⟨501588,1048576,41⟩,
  ⟨726968,1048576,41⟩,
  ⟨63060,1048576,41⟩,
  ⟨427988,1048576,41⟩,
  ⟨736440,1048576,41⟩,
  ⟨228436,1048576,41⟩,
  ⟨261204,1048576,41⟩,
  ⟨835256,1048576,41⟩,
  ⟨1006932,1048576,41⟩,
  ⟨1040212,1048576,41⟩,
  ⟨217044,1048576,41⟩,
  ⟨614840,1048576,41⟩]

private theorem checked8 : page8.all (fun c => decide (correct c)) = true := by decide +kernel

private def page9 : List Cell := [
  ⟨536788,1048576,41⟩,
  ⟨479700,1048576,41⟩,
  ⟨949688,1048576,41⟩,
  ⟨957880,1048576,41⟩,
  ⟨667064,1048576,41⟩,
  ⟨782264,1048576,41⟩,
  ⟨197560,1048576,41⟩,
  ⟨205752,1048576,41⟩,
  ⟨74168,1048576,41⟩,
  ⟨33208,1048576,41⟩,
  ⟨746936,1048576,41⟩,
  ⟨698296,1048576,41⟩,
  ⟨267220,1048576,41⟩,
  ⟨299988,1048576,41⟩,
  ⟨300500,1048576,41⟩,
  ⟨981972,1048576,41⟩,
  ⟨654804,1048576,41⟩,
  ⟨187860,1048576,41⟩,
  ⟨855508,1048576,41⟩,
  ⟨942548,1048576,41⟩,
  ⟨697812,1048576,41⟩,
  ⟨230868,1048576,41⟩,
  ⟨173012,1048576,41⟩,
  ⟨607188,1048576,41⟩,
  ⟨881108,1048576,41⟩,
  ⟨584632,1048576,41⟩,
  ⟨31444,1048576,41⟩]

private theorem checked9 : page9.all (fun c => decide (correct c)) = true := by decide +kernel

def cells : List Cell := page0 ++ page1 ++ page2 ++ page3 ++ page4 ++ page5 ++ page6 ++ page7 ++ page8 ++ page9

private theorem cells_checked : cells.all (fun c => decide (correct c)) = true := by
  simp only [cells,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,Bool.and_self]

theorem paid_of_listed (c : Cell) (mem : c∈cells) (z L : ℕ) :
    ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h :=
  paid_of_cell c (of_decide_eq_true (List.all_eq_true.mp cells_checked _ mem)) z L

#print axioms both_donors
#print axioms paid_of_contacts
#print axioms paid_of_listed
end CollatzConjecture.SignedCycleSeventhBookCover
