import Collatz.Community.Ledger.TriplingClockEightPairReduction
import Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
import Collatz.Community.Ledger.TriplingClockTenEvenProfiles
import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich

namespace CollatzConjecture.TriplingClockEightThirdSigned
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockNineZeroPriceBank
open private coordinates regular_price from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private raise_le from Collatz.Community.Ledger.TriplingClockTwelvePriceBank
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem six {base : ℕ→ℕ} {c : ℕ} (cheap : base c≤c)
    (no : ¬ TriplingAffinePriceBank.mask c) (n192 : c%512≠192) : rank base c≤6*c := by
  have init : TriplingAffinePriceBank.rank base c≤6*c := by
    rw [TriplingAffinePriceBank.rank,ite_eq_right no]
    split
    · exact max_le (by clear * -cheap;omega) (by omega)
    · clear * -cheap;omega
  have mask : TriplingClockTwelvePriceBank.raiseRank (TriplingAffinePriceBank.rank base) 512 192 152 c≤6*c := by
    simpa only [TriplingClockTwelvePriceBank.raiseRank,ite_eq_right n192] using init
  have t : TriplingClockTwelvePriceBank.rank base c≤6*c := raise_le mask (by decide) _ _
  have e : TriplingClockElevenPriceBank.rank base c≤6*c := raise_le t (by decide) _ _
  have p : TriplingClockTenPolePriceBank.rank base c≤6*c := raise_le e (by decide) _ _
  have w : TriplingClockNineWeakPriceBank.rank base c≤6*c := raise_le p (by decide) _ _
  exact (worst_le base c).trans (raise_le w (by decide) _ _)

private theorem safe {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) {c : ℕ}
    (four : c%4=3) (plus : c%4782969≠1) (minus : c%4782969≠4782952)
    (shallow : c%8192≠2031) (deep : c%262144≠194543)
    (seventeen : c%1099511627776≠1099511627759) (one : c%1099511627776≠1099511627775) :
    rank base c≤6*c := by
  have old : extendedTriplingWeight c=c := by
    simp only [extendedTriplingWeight,ite_eq_right shallow,ite_eq_right (by clear * -four;omega : c%16≠1),
      ite_eq_right plus,ite_eq_right minus,ite_eq_right seventeen,ite_eq_right one,
      ite_eq_right (by clear * -four;omega : c%1099511627776≠1099511627768),
      ite_eq_right (by clear * -four;omega : c%1099511627776≠0),one_mul]
  have cheap := hb.2.2 c old (Or.inl (by clear * -four;omega)) deep
  have no : ¬TriplingAffinePriceBank.mask c := by clear * -four;unfold TriplingAffinePriceBank.mask;omega
  exact six cheap no (by clear * -four;omega)

private theorem gate_raw {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base)
    {g : ℕ} (bin : g%4=2) (tr : g%27=10) (off : g%4782969≠4782952) :
    rank base g≤g := by
  have eq : g=2*(g/2) := by clear * -bin;omega
  have prior := regular_price hb (q:=g/2) (by clear * -tr eq;omega) (by clear * -bin;omega) (by clear * -bin;omega) (eq ▸ off)
  rw [←eq] at prior
  simpa only [rank_eq_of_off base (by clear * -bin;omega : g%9216≠19),
    TriplingClockNineWeakPriceBank.rank,TriplingClockTenPolePriceBank.rank,
    TriplingClockTwelvePriceBank.raiseRank,ite_eq_right (by clear * -bin;omega : g%20266198323167232≠5912132844161260),
    ite_eq_right (by clear * -bin;omega : g%9795520512≠5385623059)] using prior

private theorem relay {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c g m : ℕ}
    (cg : 3*g+2=32*c) (fit : c=255+256*m) (tr : g%27=10)
    (off : g%4782969≠4782952) (fee : g<B)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P 1 := by
  have form : ∃ n,g=10+32*n := ⟨g/32,by clear * -cg fit;omega⟩
  obtain ⟨n,gn⟩:=form
  have first := shortcutIterate_add_pow 5 10 n
  rw [show shortcutStep^[5] 10=1 by decide,show shortcutSlope 5 10=3 by decide] at first
  have cn : 1+3*n=c := by clear * -cg gn;omega
  have fg : shortcutStep^[5] g=c := by
    simpa only [show (2:ℕ)^5=32 by decide,←gn,cn] using first
  have top : 9*g-1=24473+8192*(3*m) := by clear * -cg fit;omega
  have high := shortcutIterate_add_pow 13 24473 (3*m)
  rw [show shortcutStep^[13] 24473=242 by decide,show shortcutSlope 13 24473=81 by decide] at high
  have near := shortcutIterate_add_pow 5 31 m
  rw [show shortcutStep^[5] 31=242 by decide,show shortcutSlope 5 31=243 by decide] at near
  have merged : shortcutStep^[13] (9*g-1)=shortcutStep^[5] (31+32*m) := by
    rw [top,show 8192=2^13 by decide,high,show 32=2^5 by decide,near]
    omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have bought:=below g (by clear * -gn;omega) (by clear * -tr;omega) ((gate_raw hb (by clear * -gn;omega) tr off).trans_lt (fee.trans_le raw))
  have pay := initial_interval hp (prices hb) below (n:=31+32*m) (by omega)
    ((show 38*(31+32*m)<B by clear * -fee cg fit;omega).trans_le raw)
  exact (labels hp fg).symm.trans (bought.trans (((labels hp merged).trans
    (labels hp (show shortcutStep^[5] (31+32*m)=shortcutStep^[5] (31+32*m) from rfl)).symm).trans pay))
private def path0 : Route := .interval (decode "ODDIDGOHOOOHHOHHHOHOHHHHH") (decode "HOOHHOHHHH")
private theorem checked0 : accepts rule path0 (1125899906842387,1266637395197952) (79164837199855,89060441849856) (712483534798694,801543976648704)=true := by decide +kernel
private def path1 : Route := .interval (decode "OOOOHOOOHHHHI") (decode "HOOHHOHHHH")
private theorem checked1 : accepts rule path1 (3407635,9437184) (239599,663552) (2156390,5971968)=true := by decide +kernel
private def path2 : Route := .interval (decode "OOOOHOOOHHHHH") (decode "HOOHHOHHHH")
private theorem checked2 : accepts rule path2 (177995539,301989888) (12515311,21233664) (112637798,191102976)=true := by decide +kernel
private def path3 : Route := .interval (decode "ODDIDDIDIIDDIIDDDIIDIRHOHHHOHOHOH") (decode "HODDIIDDIIDDDIIDIRHOHHHOHOHOHOH")
private theorem checked3 : accepts rule path3 (136048915,272097792) (9565939,19131876) (86093450,172186884)=true := by decide +kernel
private def path4 : Route := .interval (decode "OOOOHOOOHHIDIDGOHOHHORHI") (decode "HOOHHOHHH")
private theorem checked4 : accepts rule path4 (1970324836974118,2533274790395904) (69269232549871,89060441849856) (623423092948838,801543976648704)=true := by decide +kernel
private def path5 : Route := .interval (decode "DIDDGOOHHHOOOOHODDIIIIDDIDROOHHHHHHI") (decode "HOOHODDIIDGOHHHHHOHHHHI")
private theorem checked5 : accepts rule path5 (1094624909430310,2533274790395904) (38482906972159,89060441849856) (346346162749430,801543976648704)=true := by decide +kernel
private def path6 : Route := .interval (decode "OOOOHOOOHHHH") (decode "HOOHHOHHH")
private theorem checked6 : accepts rule path6 (8912422,18874368) (313327,663552) (2819942,5971968)=true := by decide +kernel
private def path7 : Route := .interval (decode "OOOOHOOOHHHH") (decode "HOOHHOHHH")
private theorem checked7 : accepts rule path7 (490208806,603979776) (17233903,21233664) (155105126,191102976)=true := by decide +kernel
private def path8 : Route := .interval (decode "DDDIDDDDIIDDIIIRHHHII") (decode "IDDDDIIRHHOHOHOHH")
private theorem checked8 : accepts rule path8 (69764542502655870739,224381014647131602944) (4905319394717990911,15776790092376440832) (44147874552461918198,141991110831387967488)=true := by decide +kernel
private def path9 : Route := .interval (decode "") (decode "IDGOHOHOHOOHOHHHOHHHHIII")
private theorem checked9 : accepts rule path9 (688049943070483,1266637395197952) (1,0) (435406604599286,801543976648704)=true := by decide +kernel

private theorem row0 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=1*(128*c+43))
    (two : c%1099511627776=1099511627759) (three : c%81=1)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=79164837199855) (M:=1099511627776) (N:=81) (by decide) (by decide) two three
  change c=79164837199855+89060441849856*k at hk
  have eq : value (1125899906842387,1266637395197952) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path0 _ _ _ k (eq ▸ raw) checked0
  rw [show value (79164837199855,89060441849856) k=c by dsimp only [value];clear * -hk;omega,
    show value (712483534798694,801543976648704) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row1 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=1*(128*c+43))
    (two : c%8192=2031) (three : c%81=1)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=239599) (M:=8192) (N:=81) (by decide) (by decide) two three
  change c=239599+663552*k at hk
  have eq : value (3407635,9437184) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path1 _ _ _ k (eq ▸ raw) checked1
  rw [show value (239599,663552) k=c by dsimp only [value];clear * -hk;omega,
    show value (2156390,5971968) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row2 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=1*(128*c+43))
    (two : c%262144=194543) (three : c%81=1)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=12515311) (M:=262144) (N:=81) (by decide) (by decide) two three
  change c=12515311+21233664*k at hk
  have eq : value (177995539,301989888) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path2 _ _ _ k (eq ▸ raw) checked2
  rw [show value (12515311,21233664) k=c by dsimp only [value];clear * -hk;omega,
    show value (112637798,191102976) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row3 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=1*(128*c+43))
    (two : c%4=3) (three : c%4782969=1)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=9565939) (M:=4) (N:=4782969) (by decide) (by decide) two three
  change c=9565939+19131876*k at hk
  have eq : value (136048915,272097792) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path3 _ _ _ k (eq ▸ raw) checked3
  rw [show value (9565939,19131876) k=c by dsimp only [value];clear * -hk;omega,
    show value (86093450,172186884) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row4 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=2*(128*c+43))
    (two : c%1099511627776=1099511627759) (three : c%81=19)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=69269232549871) (M:=1099511627776) (N:=81) (by decide) (by decide) two three
  change c=69269232549871+89060441849856*k at hk
  have eq : value (1970324836974118,2533274790395904) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path4 _ _ _ k (eq ▸ raw) checked4
  rw [show value (69269232549871,89060441849856) k=c by dsimp only [value];clear * -hk;omega,
    show value (623423092948838,801543976648704) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row5 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=2*(128*c+43))
    (two : c%1099511627776=1099511627775) (three : c%81=19)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=38482906972159) (M:=1099511627776) (N:=81) (by decide) (by decide) two three
  change c=38482906972159+89060441849856*k at hk
  have eq : value (1094624909430310,2533274790395904) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path5 _ _ _ k (eq ▸ raw) checked5
  rw [show value (38482906972159,89060441849856) k=c by dsimp only [value];clear * -hk;omega,
    show value (346346162749430,801543976648704) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row6 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=2*(128*c+43))
    (two : c%8192=2031) (three : c%81=19)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=313327) (M:=8192) (N:=81) (by decide) (by decide) two three
  change c=313327+663552*k at hk
  have eq : value (8912422,18874368) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path6 _ _ _ k (eq ▸ raw) checked6
  rw [show value (313327,663552) k=c by dsimp only [value];clear * -hk;omega,
    show value (2819942,5971968) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row7 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=2*(128*c+43))
    (two : c%262144=194543) (three : c%81=19)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=17233903) (M:=262144) (N:=81) (by decide) (by decide) two three
  change c=17233903+21233664*k at hk
  have eq : value (490208806,603979776) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path7 _ _ _ k (eq ▸ raw) checked7
  rw [show value (17233903,21233664) k=c by dsimp only [value];clear * -hk;omega,
    show value (155105126,191102976) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row8 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=1*(128*c+43))
    (two : c%1099511627776=1099511627775) (three : c%14348907=8519662)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=4905319394717990911) (M:=1099511627776) (N:=14348907) (by decide) (by decide) two three
  change c=4905319394717990911+15776790092376440832*k at hk
  have eq : value (69764542502655870739,224381014647131602944) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path8 _ _ _ k (eq ▸ raw) checked8
  rw [show value (4905319394717990911,15776790092376440832) k=c by dsimp only [value];clear * -hk;omega,
    show value (44147874552461918198,141991110831387967488) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got

private theorem row9 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=1*(128*c+43))
    (two : c%1099511627776=1099511627775) (three : c%81=1)
    (below : TriplingAgreementBelowWith (rank base) P B) : P 1 ↔ P (9*c-1) := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=48378511622143) (M:=1099511627776) (N:=81) (by decide) (by decide) two three
  change c=48378511622143+89060441849856*k at hk
  have eq : value (688049943070483,1266637395197952) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path9 _ _ _ k (eq ▸ raw) checked9
  rw [show value (1,0) k=1 by dsimp only [value];clear * -hk;omega,
    show value (435406604599286,801543976648704) k=9*c-1 by dsimp only [value];clear * -hk;omega] at got
  exact got


private def path10 : Route := .interval (decode "DIDDGOOHHHOOOOHODDIIIIDDIDROOHHHHHHI") []
private theorem checked10 : accepts rule path10 (101926,589824) (3583,20736) (1,0)=true := by decide +kernel
private theorem row10 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=2*(128*c+43))
    (two : c%256=255) (three : c%81=19)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P 1 := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=3583) (M:=256) (N:=81) (by decide) (by decide) two three
  change c=3583+20736*k at hk
  have eq : value (101926,589824) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path10 _ _ _ k (eq ▸ raw) checked10
  change P (3583+20736*k) ↔ P (1+0*k) at got
  simpa only [←hk,Nat.zero_mul,Nat.add_zero] using got

private def path11 : Route := .interval (decode "OOOOOOOHHIDIIIIII") []
private theorem checked11 : accepts rule path11 (2166310,2359296) (76159,82944) (1,0)=true := by decide +kernel
private theorem row11 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=2*(128*c+43))
    (two : c%1024=383) (three : c%81=19)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P 1 := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=76159) (M:=1024) (N:=81) (by decide) (by decide) two three
  change c=76159+82944*k at hk
  have eq : value (2166310,2359296) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path11 _ _ _ k (eq ▸ raw) checked11
  change P (76159+82944*k) ↔ P (1+0*k) at got
  simpa only [←hk,Nat.zero_mul,Nat.add_zero] using got

private def path12 : Route := .interval (decode "OOOOHOOOHHIDIDGOHOHHORHI") []
private theorem checked12 : accepts rule path12 (1970324836974118,2533274790395904) (69269232549871,89060441849856) (1,0)=true := by decide +kernel
private theorem row12 {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c : ℕ} (phys : 9*B=2*(128*c+43))
    (two : c%1099511627776=1099511627759) (three : c%81=19)
    (below : TriplingAgreementBelowWith (rank base) P B) : P c ↔ P 1 := by
  obtain ⟨k,hk⟩:=coordinates (q:=c) (r:=69269232549871) (M:=1099511627776) (N:=81) (by decide) (by decide) two three
  change c=69269232549871+89060441849856*k at hk
  have eq : value (1970324836974118,2533274790395904) k=B := by dsimp [value];clear * -hk phys;omega
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have got:=sound hp (prices hb) below (fun _ p cost => initial_interval hp (prices hb) below p cost)
    path12 _ _ _ k (eq ▸ raw) checked12
  change P (69269232549871+89060441849856*k) ↔ P (1+0*k) at got
  simpa only [←hk,Nat.zero_mul,Nat.add_zero] using got

private theorem pole_trit {g c : ℕ} (cg : 3*g+2=32*c)
    (pole : g%4782969=4782952) : c%14348907=8519662 := by
  have gg := Nat.mod_add_div g 4782969
  rw [pole] at gg
  have e : 32*c=14348858+14348907*(g/4782969) := by omega
  have eq : 32*c ≡ 32*8519662 [MOD 14348907] := by
    change (32*c)%14348907=14348858
    rw [e,Nat.add_mul_mod_self_left]
  exact eq.cancel_left_of_coprime (by decide)

private theorem bridge {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B c f : ℕ}
    (phys : 9*B=f*(128*c+43))
    (side : (f=1 ∧ c%81=1) ∨ (f=2 ∧ c%81=19))
    (four : c%4=3) (below : TriplingAgreementBelowWith (rank base) P B) :
    P c ↔ P (9*c-1) := by
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  by_cases shallow : c%8192=2031
  · rcases side with ⟨rfl,tr⟩|⟨rfl,tr⟩
    · exact row1 hp hb phys shallow tr below
    · exact row6 hp hb phys shallow tr below
  by_cases deep : c%262144=194543
  · rcases side with ⟨rfl,tr⟩|⟨rfl,tr⟩
    · exact row2 hp hb phys deep tr below
    · exact row7 hp hb phys deep tr below
  by_cases seventeen : c%1099511627776=1099511627759
  · rcases side with ⟨rfl,tr⟩|⟨rfl,tr⟩
    · exact row0 hp hb phys seventeen tr below
    · exact row4 hp hb phys seventeen tr below
  by_cases plus : c%4782969=1
  · rcases side with ⟨rfl,tr⟩|⟨rfl,tr⟩
    · exact row3 hp hb phys four plus below
    · clear * -tr plus;omega
  by_cases one : c%1099511627776=1099511627775
  · rcases side with ⟨rfl,tr⟩|⟨rfl,tr⟩
    · let g:=(32*c-2)/3
      have cg : 3*g+2=32*c := by dsimp only [g];clear * -tr four;omega
      by_cases pole : g%4782969=4782952
      · exact row8 hp hb phys one (pole_trit cg pole) below
      have whole := relay hp hb cg (m:=c/256) (by clear * -one;omega)
        (by clear * -tr cg;omega) pole (show g<B by clear * -cg phys;omega) below
      exact whole.trans (row9 hp hb phys one tr below)
    · exact row5 hp hb phys one tr below
  have off : c%4782969≠4782952 := by clear * -side;rcases side with h|h <;> omega
  have price := safe hb four plus off shallow deep seventeen one
  apply below _ (by clear * -four;omega) (by clear * -side;rcases side with h|h <;> omega)
  apply price.trans_lt
  apply lt_of_lt_of_le _ raw
  clear * -phys side;rcases side with ⟨rfl,tr⟩|⟨rfl,tr⟩ <;> omega

private theorem five {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {s : ℕ} (pos : 0<s) : P (8*s-5) ↔ P (9*s-5) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have hit := shortcutIterate_add_pow 3 3 t
  rw [show shortcutStep^[3] 3=4 by decide,show shortcutSlope 3 3=9 by decide] at hit
  apply labels hp (i:=3)
  simpa only [show 8*(t+1)-5=3+2^3*t by omega,show 9*(t+1)-5=4+9*t by omega] using hit

/-- The ordinary minus-five cycle identifies the cofactor comparison with
signed doubling after a single purchased comparison at the negative-one site. -/
theorem signed_at_gate {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {q v : ℕ} (coordinate : 3*q=v+1)
    (gate : P (2*q-1) ↔ P (9*(2*q-1)-1)) :
    (P v ↔ P (6*v+1)) ↔ (P (8*q-5) ↔ P (16*q-5)) := by
  have qp : 0<q := by omega
  have l : shortcutStep (2*q-1)=v := by
    have hit := shortcutIterate_add_pow 1 1 (q-1)
    rw [show shortcutStep^[1] 1=2 by decide,show shortcutSlope 1 1=3 by decide] at hit
    simpa only [Function.iterate_one,show 1+2^1*(q-1)=2*q-1 by omega,
      show 2+3*(q-1)=v by omega] using hit
  have r : shortcutStep (9*(2*q-1)-1)=9*q-5 := by
    rw [show 9*(2*q-1)-1=2*(9*q-5) by omega]
    exact shortcutFork_halvings 1 _
  have ll := ((hp _).trans (Iff.of_eq (congrArg P l))).symm.trans
    (gate.trans (((hp _).trans (Iff.of_eq (congrArg P r))).trans (five hp qp).symm))
  have rr : P (6*v+1) ↔ P (16*q-5) := by
    simpa only [show 8*(2*q)=16*q by omega,show 9*(2*q)-5=6*v+1 by omega] using
      (five hp (s:=2*q) (by omega)).symm
  exact iff_congr ll rr

/-- Both physical third-exponent comparisons are exactly signed doubling
at their own parent budgets. -/
theorem comparison {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d u v : ℕ} (depth : d=0 ∨ d=1)
    (odd : Odd v) (adm : (2^d*u)%9=1) (shape : 27*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    let q:=(v+1)/3
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P (8*q-5) ↔ P (16*q-5)) := by
  let q:=(v+1)/3
  let c:=2*q-1
  obtain ⟨n,hn⟩:=odd
  have qv : 3*q=v+1 := by dsimp only [q];clear * -shape;omega
  have data : 9*(2^d*u)=(2^d)*(128*c+43) ∧
      (((2:ℕ)^d=1 ∧ c%81=1) ∨ ((2:ℕ)^d=2 ∧ c%81=19)) := by
    rcases depth with rfl|rfl
    · simp only [pow_zero,one_mul] at adm ⊢
      have form : u=2323+4608*(u/4608) := by clear * -adm shape hn;omega
      have qc : q=82+162*(u/4608) := by clear * -form qv shape;omega
      have cf : c=163+324*(u/4608) := by dsimp only [c];clear * -qc;omega
      constructor
      · clear * -cf form;omega
      · left;exact ⟨trivial,by clear * -cf;rw [cf];omega⟩
    · simp only [pow_one] at adm ⊢
      have form : u=275+4608*(u/4608) := by clear * -adm shape hn;omega
      have qc : q=10+162*(u/4608) := by clear * -form qv shape;omega
      have cf : c=19+324*(u/4608) := by dsimp only [c];clear * -qc;omega
      constructor
      · clear * -cf form;omega
      · right;exact ⟨trivial,by clear * -cf;rw [cf];omega⟩
  have gate:=bridge hp hb data.1 data.2 (by dsimp only [c];clear * -qv hn;omega) below
  have pos : 0<u := by omega
  have phase : 3=d+2 ∨ 3=d+3 := by omega
  have hi:=triplingUpperHalving_upperLabel hp (h:=d) (d:=3) (g:=8) pos (by decide) phase shape
  have low:=(labels hp (shortcutFork_halvings d u)).trans (TriplingClockEightPairReduction.three_labels hp shape)
  exact (iff_congr low hi).trans (Iff.comm.trans (signed_at_gate hp qv gate))

private theorem pay_depth_one {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B q : ℕ} (tr : q%81=10) (even : q%2=0) (phys : 9*B=2*(256*q-85))
    (below : TriplingAgreementBelowWith (rank base) P B) : P (3*q-1) ↔ P 1 := by
  let c:=2*q-1
  have cp : 9*B=2*(128*c+43) := by dsimp only [c];clear * -phys tr;omega
  have ct : c%81=19 := by dsimp only [c];clear * -tr;omega
  have pos : 0<q := by clear * -tr;omega
  have hit := shortcutIterate_add_pow 1 1 (q-1)
  rw [show shortcutStep^[1] 1=2 by decide,show shortcutSlope 1 1=3 by decide] at hit
  have lc : P c ↔ P (3*q-1) := by
    apply labels hp (i:=1)
    simpa only [show 1+2^1*(q-1)=c by dsimp only [c];omega,
      show 2+3*(q-1)=3*q-1 by omega] using hit
  by_cases mask : q%128=0
  · exact lc.symm.trans (row10 hp hb cp (by dsimp only [c];clear * -mask pos;omega) ct below)
  by_cases one : q%512=192
  · exact lc.symm.trans (row11 hp hb cp (by dsimp only [c];clear * -one;omega) ct below)
  by_cases minus : q%1099511627776=1099511627768
  · exact lc.symm.trans (row12 hp hb cp (by dsimp only [c];clear * -minus;omega) ct below)
  have old : extendedTriplingWeight q=q := by
    simp only [extendedTriplingWeight,
      ite_eq_right (by clear * -even;omega : q%8192≠2031),
      ite_eq_right (by clear * -even;omega : q%16≠1),
      ite_eq_right (by clear * -tr;omega : q%4782969≠1),
      ite_eq_right (by clear * -tr;omega : q%4782969≠4782952),
      ite_eq_right (by clear * -even;omega : q%1099511627776≠1099511627759),
      ite_eq_right minus,ite_eq_right (by clear * -even;omega : q%1099511627776≠1099511627775),
      ite_eq_right (by clear * -mask;omega : q%1099511627776≠0),one_mul]
  have cheap := hb.2.2 _ old (Or.inl (by clear * -even;omega)) (by clear * -even;omega)
  have safeq := six cheap (by clear * -mask even;unfold TriplingAffinePriceBank.mask;omega) one
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have pp := initial_interval hp (prices hb) below (n:=q) pos
    ((show 38*q<B by clear * -phys tr;omega).trans_le raw)
  have pq := initial_interval hp (prices hb) below (n:=q-1) (by clear * -tr;omega)
    ((show 38*(q-1)<B by clear * -phys tr;omega).trans_le raw)
  have r := below q pos (by clear * -tr;omega)
    (safeq.trans_lt ((show 6*q<B by clear * -phys tr;omega).trans_le raw))
  rcases TriplingLowerFirstHeightOneSandwich.neighbors hp pos with first|second
  · exact first.symm.trans pq
  · exact second.symm.trans (r.symm.trans pp)

/-- The full depth-one third-exponent row has a funded lower signed label.
Only the upper signed label must still be funded at its original parent. -/
theorem depth_one {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ} (odd : Odd v)
    (adm : (2*u)%9=1) (shape : 27*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (2*u)) :
    let q:=(v+1)/3
    (P (8*q-5) ↔ P 1) ∧
      ((P (2*u) ↔ P (9*(2*u)-1)) ↔ (P (16*q-5) ↔ P 1)) := by
  let q:=(v+1)/3
  let c:=2*q-1
  obtain ⟨n,hn⟩:=odd
  have qv : 3*q=v+1 := by dsimp only [q];clear * -shape;omega
  have form : u=275+4608*(u/4608) := by clear * -adm shape hn;omega
  have qform : q=10+162*(u/4608) := by clear * -form shape qv;omega
  have qt : q%81=10 := by rw [qform];omega
  have fy : 9*(2*u)=2*(256*q-85) := by clear * -shape qv;omega
  have paid:=pay_depth_one hp hb qt (by clear * -qv hn;omega) fy below
  rw [show 3*q-1=v by clear * -qv;omega] at paid
  have cg : P c ↔ P (9*c-1) := bridge hp hb
    (f:=2) (by dsimp only [c];clear * -fy qt;omega)
    (Or.inr ⟨rfl,by dsimp only [c];clear * -qt;omega⟩)
    (by dsimp only [c];clear * -qv hn;omega) below
  have pos : 0<q := by clear * -qt;omega
  have one := shortcutIterate_add_pow 1 1 (q-1)
  rw [show shortcutStep^[1] 1=2 by decide,show shortcutSlope 1 1=3 by decide] at one
  have got : P c ↔ P v := labels hp (i:=1)
    (by simpa only [show 1+2^1*(q-1)=c by dsimp only [c];clear * -pos;omega,
      show 2+3*(q-1)=v by clear * -qv;omega] using one)
  have half : shortcutStep^[1] (9*c-1)=9*q-5 := by
    rw [show 9*c-1=2*(9*q-5) by dsimp only [c];clear * -pos;omega]
    exact shortcutFork_halvings 1 _
  have left := (five hp pos).trans ((labels hp half).symm.trans (cg.symm.trans (got.trans paid)))
  have eq:=comparison hp hb (d:=1) (Or.inr rfl) ⟨n,hn⟩ adm shape below
  exact ⟨left,eq.trans ⟨fun x => x.symm.trans left,fun x => left.trans x.symm⟩⟩

#print axioms signed_at_gate
#print axioms comparison
#print axioms depth_one
end CollatzConjecture.TriplingClockEightThirdSigned
