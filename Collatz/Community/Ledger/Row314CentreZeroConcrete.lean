import Collatz.Community.Ledger.Row314CentreZeroChains
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock

namespace CollatzConjecture.Row314CentreZeroConcrete

open Row314CommonRank (Below Frontier Guard Paid parent)
open Row314CentreZeroChains
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private factor_ge_low from Collatz.Community.Ledger.Row314FlexiblePrice

private noncomputable abbrev Stock := Row314TwoFamilyIndependentFootprints.weight
private noncomputable abbrev fee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade

private theorem interior_ticket {rs : List Row314FootInterior.Receipt}
    (book : Row314JointInterior.PathData rs) (i : ℕ) (hi : i < rs.length) {c : ℕ}
    (hit : c%rs[i].gate.form.slope = rs[i].gate.form.constant%rs[i].gate.form.slope) :
    Row314JointInterior.Donors c :=
  ⟨rs,book,rs[i],List.getElem_mem hi,hit⟩

private theorem low_of_interior {c : ℕ} (h : Row314JointInterior.Donors c) : LowDonors c :=
  Or.inr (Or.inl h)

private theorem stock_receiver {c : ℕ} (L : ℕ) (hit : Row314JointInterior.Donors c)
    (comp : c%2304=2098) (good : ¬ Row314OwnThreeFourFive.Raised c) (live : Live c) :
    Stock L c = c := by
  have one : fee c = 1 := by
    unfold fee
    rw [Row314TwoFamilyPrice.off_six grade (by omega),
      Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade comp good (low_of_interior hit)
  change ThreeRow314Price.weight L fee _ c = c
  rw [ThreeRow314Price.at_open314 live (by omega),one,Nat.one_mul]

private theorem stock_caller {h : ℕ} (L : ℕ) (even : h%2=0) :
    2^30*parent h ≤ Stock L (parent h) := by
  let b := parent h
  have own : b%576=82 := by dsimp [b,parent]; omega
  have lower : 2^30 ≤ fee b := by
    change Row314FootRank.low ≤ fee b
    unfold fee
    rw [Row314TwoFamilyPrice.off_six grade (by omega)]
    by_cases hit : Shield b
    · rw [Row314FlexiblePrice.at_low grade own hit]
    · rw [Row314FlexiblePrice.at_grade grade own hit]
      exact factor_ge_low _
  change 2^30*b ≤ ThreeRow314Price.weight L fee _ b
  rw [ThreeRow314Price.at_open314 (Row314OwnOneTwinVariableClock.own1_live even)
    (by dsimp [b,parent]; omega)]
  exact Nat.mul_le_mul_right b lower

/-- These are the only tariff bounds used by the centre-zero chains. -/
structure Compatible (W : ℕ → ℕ) : Prop where
  caller : ∀ h : ℕ, h%2=0 → 2^30*parent h ≤ W (parent h)
  receiver : ∀ c : ℕ, Row314JointInterior.Donors c → c%2304=2098 →
    ¬ Row314OwnThreeFourFive.Raised c → Live c → W c = c

theorem stock_compatible (L : ℕ) : Compatible (Stock L) :=
  ⟨fun _ => stock_caller L,fun _ => stock_receiver L⟩

private theorem order {W : ℕ → ℕ} (tariff : Compatible W) {h c : ℕ}
    (even : h%2=0) (hit : Row314JointInterior.Donors c) (comp : c%2304=2098)
    (good : ¬ Row314OwnThreeFourFive.Raised c) (live : Live c) (small : c<2^30*parent h) :
    W c < W (parent h) := by
  rw [tariff.receiver c hit comp good live]
  exact small.trans_le (tariff.caller h even)

private theorem ticket_Single_cA (z : ℕ) : Row314JointInterior.Donors (Single.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_100Path 0 (by decide +kernel)
  change (9665136946+10526273478685788458762647627628544*z)%603979776 = 1209420082%603979776
  omega

private theorem ticket_Centre_cA (z : ℕ) : Row314JointInterior.Donors (Centre.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_12772Path 0 (by decide +kernel)
  change (36610806322+4813110872741558508807794982912*z)%1207959552 = 1579979314%1207959552
  omega

private theorem ticket_Centre_cB (z : ℕ) : Row314JointInterior.Donors (Centre.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_2404Path 0 (by decide +kernel)
  change (9733706290+1203277718185389627201948745728*z)%1207959552 = 1277989426%1207959552
  omega

private theorem ticket_Sub1_cA (z : ℕ) : Row314JointInterior.Donors (Sub1.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_12772Path 0 (by decide +kernel)
  change (65601835570+3252518279165454350127313453056*z)%1207959552 = 1579979314%1207959552
  omega

private theorem ticket_Sub1_cB (z : ℕ) : Row314JointInterior.Donors (Sub1.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b13824_11442Path 12 (by decide +kernel)
  change (13663044658+713053462628379038341895553024*z)%4831838208 = 13663044658%4831838208
  omega

private theorem ticket_Sub2_cA (z : ℕ) : Row314JointInterior.Donors (Sub2.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_100Path 0 (by decide +kernel)
  change (59421121885698253196770036018+89131682828547379792736944128*z)%603979776 = 1209420082%603979776
  omega

private theorem ticket_Sub2_cB (z : ℕ) : Row314JointInterior.Donors (Sub2.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_31204Path 0 (by decide +kernel)
  change (1856910058928070412400478514+2785365088392105618523029504*z)%603979776 = 1662404914%603979776
  omega

private theorem ticket_Sub3_cA (z : ℕ) : Row314JointInterior.Donors (Sub3.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_22194Path 0 (by decide +kernel)
  change (5704427701027032306815655348274+12834962327310822690154119954432*z)%301989888 = 463603762%301989888
  omega

private theorem ticket_Sub3_cB (z : ℕ) : Row314JointInterior.Donors (Sub3.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_22194Path 0 (by decide +kernel)
  change (2535301200456458803029873920050+5704427701027032306735164424192*z)%301989888 = 463603762%301989888
  omega

private theorem ticket_Sub4_cA (z : ℕ) : Row314JointInterior.Donors (Sub4.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_12772Path 0 (by decide +kernel)
  change (1084172759721818116774706319922+9757554837496363050381940359168*z)%1207959552 = 1579979314%1207959552
  omega

private theorem ticket_Sub4_cB (z : ℕ) : Row314JointInterior.Donors (Sub4.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b13824_10930Path 5 (by decide +kernel)
  change (633825300114114700784705418034+5704427701027032306735164424192*z)%154618822656 = 431490806578%154618822656
  omega

private theorem ticket_Sub5_cA (z : ℕ) : Row314JointInterior.Donors (Sub5.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b124416_60594Path 0 (by decide +kernel)
  change (4436777100798802905275262596914+5704427701027032306735164424192*z)%603979776 = 1502115634%603979776
  omega

private theorem ticket_Sub5_cB (z : ℕ) : Row314JointInterior.Donors (Sub5.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_100Path 0 (by decide +kernel)
  change (8422944027297727390483100354866+10829499463668506644817538711552*z)%603979776 = 1209420082%603979776
  omega

private theorem ticket_Sub6_cA (z : ℕ) : Row314JointInterior.Donors (Sub6.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b124416_75954Path 1 (by decide +kernel)
  change (158456325028528675207217541682+356526731314189519170947776512*z)%4831838208 = 7781610034%4831838208
  omega

private theorem ticket_Sub6_cB (z : ℕ) : Row314JointInterior.Donors (Sub6.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_6834Path 4 (by decide +kernel)
  change (200546286364231604559138186802+451229144319521110200730779648*z)%154618822656 = 334717707826%154618822656
  omega

private theorem ticket_Sub7_cA (z : ℕ) : Row314JointInterior.Donors (Sub7.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_28338Path 0 (by decide +kernel)
  change (16056907602890905752347172496690+22817710804108129226940657696768*z)%603979776 = 1620665650%603979776
  omega

private theorem ticket_Sub7_cB (z : ℕ) : Row314JointInterior.Donors (Sub7.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b124416_46258Path 0 (by decide +kernel)
  change (20322023684908802592813482395954+28878665236449351052846769897472*z)%1019215872 = 2417379634%1019215872
  omega

private theorem ticket_Sub8_cA (z : ℕ) : Row314JointInterior.Donors (Sub8.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b124416_8370Path 1 (by decide +kernel)
  change (845100400152152934386707290418+22817710804108129226940657696768*z)%38654705664 = 41255262514%38654705664
  omega

private theorem ticket_Sub8_cB (z : ℕ) : Row314JointInterior.Donors (Sub8.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b4608_1202Path 2 (by decide +kernel)
  change (107078791083636357212750553394+2891127359258181644557611958272*z)%3057647616 = 6913073458%3057647616
  omega

private theorem ticket_Sub9_cA (z : ℕ) : Row314JointInterior.Donors (Sub9.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_12772Path 0 (by decide +kernel)
  change (72115234146317050396330980839986+91270843216432516907762630787072*z)%1207959552 = 1579979314%1207959552
  omega

private theorem ticket_Sub9_cB (z : ℕ) : Row314JointInterior.Donors (Sub9.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b124416_46258Path 0 (by decide +kernel)
  change (68453132412324387680891432225074+86635995709348053158540309692416*z)%1019215872 = 2417379634%1019215872
  omega

private theorem ticket_Sub10_cA (z : ℕ) : Row314JointInterior.Donors (Sub10.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_12772Path 0 (by decide +kernel)
  change (5634002667681019562244598174258+45635421608216258453881315393536*z)%1207959552 = 1579979314%1207959552
  omega

private theorem ticket_Sub10_cB (z : ℕ) : Row314JointInterior.Donors (Sub10.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b124416_46258Path 0 (by decide +kernel)
  change (10695801939425685575197892430130+86635995709348053158540309692416*z)%1019215872 = 2417379634%1019215872
  omega

private theorem ticket_Sub11_cA (z : ℕ) : Row314JointInterior.Donors (Sub11.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_22194Path 0 (by decide +kernel)
  change (41691619740839544760407578249266+91270843216432516907762630787072*z)%301989888 = 463603762%301989888
  omega

private theorem ticket_Sub11_cB (z : ℕ) : Row314JointInterior.Donors (Sub11.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_6834Path 4 (by decide +kernel)
  change (14840425190953138735516181259826+32488498391005519934452616134656*z)%154618822656 = 334717707826%154618822656
  omega

private theorem ticket_Sub12_cA (z : ℕ) : Row314JointInterior.Donors (Sub12.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_12772Path 0 (by decide +kernel)
  change (60231819984545450993885418034+135521594965227264588638060544*z)%1207959552 = 1579979314%1207959552
  omega

private theorem ticket_Sub12_cB (z : ℕ) : Row314JointInterior.Donors (Sub12.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_40420Path 0 (by decide +kernel)
  change (19807040628566084418880554802+44565841414273689896368472064*z)%38654705664 = 76329142066%38654705664
  omega

private theorem ticket_Sub13_cA (z : ℕ) : Row314JointInterior.Donors (Sub13.cA z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_12772Path 0 (by decide +kernel)
  change (30115909992272725529743626802+135521594965227264588638060544*z)%1207959552 = 1579979314%1207959552
  omega

private theorem ticket_Sub13_cB (z : ℕ) : Row314JointInterior.Donors (Sub13.cB z) := by
  apply interior_ticket Row314JointInterior.PathData.b41472_31204Path 0 (by decide +kernel)
  change (154742504910672534682618162+696341272098026404630757376*z)%603979776 = 1662404914%603979776
  omega

/-- The union of the fifteen literal centre-zero caller charts. -/
def Covered (h : ℕ) : Prop :=
  (∃ z : ℕ, h = Single.hh z) ∨
  (∃ z : ℕ, h = Centre.hh z) ∨
  (∃ z : ℕ, h = Sub1.hh z) ∨
  (∃ z : ℕ, h = Sub2.hh z) ∨
  (∃ z : ℕ, h = Sub3.hh z) ∨
  (∃ z : ℕ, h = Sub4.hh z) ∨
  (∃ z : ℕ, h = Sub5.hh z) ∨
  (∃ z : ℕ, h = Sub6.hh z) ∨
  (∃ z : ℕ, h = Sub7.hh z) ∨
  (∃ z : ℕ, h = Sub8.hh z) ∨
  (∃ z : ℕ, h = Sub9.hh z) ∨
  (∃ z : ℕ, h = Sub10.hh z) ∨
  (∃ z : ℕ, h = Sub11.hh z) ∨
  (∃ z : ℕ, h = Sub12.hh z) ∨
  (∃ z : ℕ, h = Sub13.hh z)

/-- The fifteen existing geometric chains are funded by any compatible rank. -/
theorem pay_of_compatible {W : ℕ → ℕ} (tariff : Compatible W) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Covered h)
    (below : Below W P (parent h)) : Q P (parent h) := by
  rcases hit with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · obtain ⟨_,_,compA,_,smallA⟩ := Single.helper_facts z
    have even : Single.hh z%2=0 := by
      change (0+302231454903657293676544*z)%2=0
      omega
    have a := order tariff even (ticket_Single_cA z) compA (Single.not_raised z)
      (Single.live_cA z) smallA
    exact Single.pay inv z a below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Centre.helper_facts z
    have even : Centre.hh z%2=0 := by
      change (0+36893488147419103232*z)%2=0
      omega
    have a := order tariff even (ticket_Centre_cA z) compA (Centre.not_raised z).1
      (Centre.live_cA z) smallA
    have b := order tariff even (ticket_Centre_cB z) compB (Centre.not_raised z).2
      (Centre.live_cB z) smallB
    exact Centre.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub1.helper_facts z
    have even : Sub1.hh z%2=0 := by
      change (0+15564440312192434176*z)%2=0
      omega
    have a := order tariff even (ticket_Sub1_cA z) compA (Sub1.not_raised z).1
      (Sub1.live_cA z) smallA
    have b := order tariff even (ticket_Sub1_cB z) compB (Sub1.not_raised z).2
      (Sub1.live_cB z) smallB
    exact Sub1.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub2.helper_facts z
    have even : Sub2.hh z%2=0 := by
      change (10376293541461622784+15564440312192434176*z)%2=0
      omega
    have a := order tariff even (ticket_Sub2_cA z) compA (Sub2.not_raised z).1
      (Sub2.live_cA z) smallA
    have b := order tariff even (ticket_Sub2_cB z) compB (Sub2.not_raised z).2
      (Sub2.live_cB z) smallB
    exact Sub2.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub3.helper_facts z
    have even : Sub3.hh z%2=0 := by
      change (20752587082923245568+46693320936577302528*z)%2=0
      omega
    have a := order tariff even (ticket_Sub3_cA z) compA (Sub3.not_raised z).1
      (Sub3.live_cA z) smallA
    have b := order tariff even (ticket_Sub3_cB z) compB (Sub3.not_raised z).2
      (Sub3.live_cB z) smallB
    exact Sub3.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub4.helper_facts z
    have even : Sub4.hh z%2=0 := by
      change (5188146770730811392+46693320936577302528*z)%2=0
      omega
    have a := order tariff even (ticket_Sub4_cA z) compA (Sub4.not_raised z).1
      (Sub4.live_cA z) smallA
    have b := order tariff even (ticket_Sub4_cB z) compB (Sub4.not_raised z).2
      (Sub4.live_cB z) smallB
    exact Sub4.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub5.helper_facts z
    have even : Sub5.hh z%2=0 := by
      change (36317027395115679744+46693320936577302528*z)%2=0
      omega
    have a := order tariff even (ticket_Sub5_cA z) compA (Sub5.not_raised z).1
      (Sub5.live_cA z) smallA
    have b := order tariff even (ticket_Sub5_cB z) compB (Sub5.not_raised z).2
      (Sub5.live_cB z) smallB
    exact Sub5.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub6.helper_facts z
    have even : Sub6.hh z%2=0 := by
      change (2305843009213693952+5188146770730811392*z)%2=0
      omega
    have a := order tariff even (ticket_Sub6_cA z) compA (Sub6.not_raised z).1
      (Sub6.live_cA z) smallA
    have b := order tariff even (ticket_Sub6_cB z) compB (Sub6.not_raised z).2
      (Sub6.live_cB z) smallB
    exact Sub6.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub7.helper_facts z
    have even : Sub7.hh z%2=0 := by
      change (87622034350120370176+124515522497539473408*z)%2=0
      omega
    have a := order tariff even (ticket_Sub7_cA z) compA (Sub7.not_raised z).1
      (Sub7.live_cA z) smallA
    have b := order tariff even (ticket_Sub7_cB z) compB (Sub7.not_raised z).2
      (Sub7.live_cB z) smallB
    exact Sub7.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub8.helper_facts z
    have even : Sub8.hh z%2=0 := by
      change (4611686018427387904+124515522497539473408*z)%2=0
      omega
    have a := order tariff even (ticket_Sub8_cA z) compA (Sub8.not_raised z).1
      (Sub8.live_cA z) smallA
    have b := order tariff even (ticket_Sub8_cB z) compB (Sub8.not_raised z).2
      (Sub8.live_cB z) smallB
    exact Sub8.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub9.helper_facts z
    have even : Sub9.hh z%2=0 := by
      change (295147905179352825856+373546567492618420224*z)%2=0
      omega
    have a := order tariff even (ticket_Sub9_cA z) compA (Sub9.not_raised z).1
      (Sub9.live_cA z) smallA
    have b := order tariff even (ticket_Sub9_cB z) compB (Sub9.not_raised z).2
      (Sub9.live_cB z) smallB
    exact Sub9.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub10.helper_facts z
    have even : Sub10.hh z%2=0 := by
      change (46116860184273879040+373546567492618420224*z)%2=0
      omega
    have a := order tariff even (ticket_Sub10_cA z) compA (Sub10.not_raised z).1
      (Sub10.live_cA z) smallA
    have b := order tariff even (ticket_Sub10_cB z) compB (Sub10.not_raised z).2
      (Sub10.live_cB z) smallB
    exact Sub10.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub11.helper_facts z
    have even : Sub11.hh z%2=0 := by
      change (170632382681813352448+373546567492618420224*z)%2=0
      omega
    have a := order tariff even (ticket_Sub11_cA z) compA (Sub11.not_raised z).1
      (Sub11.live_cA z) smallA
    have b := order tariff even (ticket_Sub11_cB z) compB (Sub11.not_raised z).2
      (Sub11.live_cB z) smallB
    exact Sub11.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub12.helper_facts z
    have even : Sub12.hh z%2=0 := by
      change (288230376151711744+648518346341351424*z)%2=0
      omega
    have a := order tariff even (ticket_Sub12_cA z) compA (Sub12.not_raised z).1
      (Sub12.live_cA z) smallA
    have b := order tariff even (ticket_Sub12_cB z) compB (Sub12.not_raised z).2
      (Sub12.live_cB z) smallB
    exact Sub12.pay inv z a b below
  · obtain ⟨_,_,compA,_,smallA,_,_,compB,_,smallB⟩ := Sub13.helper_facts z
    have even : Sub13.hh z%2=0 := by
      change (144115188075855872+648518346341351424*z)%2=0
      omega
    have a := order tariff even (ticket_Sub13_cA z) compA (Sub13.not_raised z).1
      (Sub13.live_cA z) smallA
    have b := order tariff even (ticket_Sub13_cB z) compB (Sub13.not_raised z).2
      (Sub13.live_cB z) smallB
    exact Sub13.pay inv z a b below

theorem frontier_iff {W : ℕ → ℕ} (tariff : Compatible W) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Frontier W P ↔
      ∀ h, ¬ Covered h → Guard h → ¬ Paid W h → Below W P (parent h) → Q P (parent h) := by
  constructor
  · intro f h _
    exact f h
  · intro pending h guard unpaid below
    by_cases hit : Covered h
    · exact pay_of_compatible tariff inv hit below
    · exact pending h hit guard unpaid below

theorem stock_frontier_iff (L : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Frontier (Stock L) P ↔
      ∀ h, ¬ Covered h → Guard h → ¬ Paid (Stock L) h →
        Below (Stock L) P (parent h) → Q P (parent h) :=
  frontier_iff (stock_compatible L) inv

#print axioms stock_frontier_iff

end CollatzConjecture.Row314CentreZeroConcrete
