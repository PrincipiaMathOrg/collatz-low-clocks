import Collatz.Community.Ledger.HeightOneOrdinaryBuyerMeeting
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.HeightOneOrdinaryBuyerExamples
open HeightOneOrdinaryBuyerMeeting (HasMeeting original_labels)
set_option maxRecDepth 12000

structure Control where
  run : ℕ
  first : ℕ
  step : ℕ
  index : ℕ
  sourceIndex : ℕ
  lowerClock : ℕ
  upperClock : ℕ
  common : ℕ

def buyer (e : Control) := 82+576*(e.first+e.step*e.index)

def ok (e : Control) : Bool := decide (
  e.first+e.step*e.index=14923+16384*(321148848+1162261467*e.sourceIndex) ∧
  shortcutStep^[e.lowerClock] (buyer e)=e.common ∧
  shortcutStep^[e.upperClock] (9*buyer e-1)=e.common)

def controls : List Control := [
  ⟨29,770325067,2147483648,1519582704,171368,506,292,1079⟩,
  ⟨30,3991550539,4294967296,2212618185,499048,459,391,26⟩,
  ⟨31,1844066891,8589934592,1978005193,892264,530,498,8⟩,
  ⟨32,6139034187,17179869184,117306496,105832,477,523,911⟩,
  ⟨33,14728968779,34359738368,930349348,1678696,409,466,20⟩,
  ⟨34,31908837963,68719476736,174609307,630120,463,341,20⟩,
  ⟨35,66268576331,137438953472,6189177355,44670312,554,443,11⟩,
  ⟨36,272427006539,274877906944,3966284777,57253224,517,420,8⟩,
  ⟨37,409865960011,549755813888,5760492156,166305128,490,376,20⟩,
  ⟨38,134988053067,1099511627776,846288511,48864616,480,431,8⟩,
  ⟨39,1784255494731,2199023255552,1294840355,149527912,126,126,11726898937006267949879⟩,
  ⟨40,684743866955,4398046511104,356854811,82419048,711,329,488⟩,
  ⟨41,7281813633611,8796093022208,3374646439,1558814056,643,540,101⟩,
  ⟨42,2883767122507,17592186044416,1396757853,1290378600,539,463,20⟩,
  ⟨43,29272046189131,35184372088832,407813559,753507688,457,462,8⟩,
  ⟨44,46864232233547,70368744177664,1656733613,6122216808,584,546,20⟩,
  ⟨45,11679860144715,140737488355328,537801440,3974733160,612,585,20⟩,
  ⟨46,82048604322379,281474976710656,3465119754,51219373416,583,331,314⟩,
  ⟨47,222786092677707,562949953421312,279733043,8269700456,571,403,11⟩,
  ⟨48,504261069388363,1125899906842624,3917216289,231607999848,696,528,344⟩,
  ⟨49,1067211022809675,2251799813685248,13871788181,1640357272936,741,462,182⟩,
  ⟨50,4444910743337547,4503599627370496,834021388,197248261480,662,513,20⟩,
  ⟨51,2193110929652299,9007199254740992,1869837528,884443028840,577,531,20⟩,
  ⟨52,15703909811763787,18014398509481984,1225484130,1159320935784,632,548,866⟩,
  ⟨53,6696710557022795,36028797018963968,903307432,1709076749672,692,513,20⟩,
  ⟨54,60739906085468747,72057594037927936,3066742016,11604681399656,703,489,137⟩,
  ⟨55,96768703104432715,144115188075855872,3567328575,26997844188520,555,528,20⟩,
  ⟨56,24711109066504779,288230376151711744,2655360388,40191983721832,573,454,20⟩,
  ⟨57,168826297142360651,576460752303423488,1037114827,31395890699624,850,349,20⟩,
  ⟨58,1033517425597495883,1152921504606846976,6039299381,365647425543528,672,569,866⟩,
  ⟨59,457056673294072395,2305843009213693952,404561390,48988076744040,557,562,8⟩,
  ⟨60,1609978177900919371,4611686018427387904,1073976795,260094309277032,612,452,20⟩,
  ⟨61,3915821187114613323,9223372036854775808,3152076698,1526731704474984,569,466,44⟩,
  ⟨62,17750879242396777035,18446744073709551616,704342248,682306774343016,772,520,20⟩,
  ⟨63,8527507205542001227,36893488147419103232,1804997958,3497056541449576,733,495,8⟩,
  ⟨64,26974251279251552843,73786976294838206464,611933612,2371156634606952,689,437,11⟩,
  ⟨65,63867739426670656075,147573952589676412928,3502185840,27140954585144680,790,519,20⟩]

set_option maxHeartbeats 5000000 in
theorem checked : controls.all ok = true := by decide +kernel

theorem numbers : controls.map Control.run = (List.range 37).map (29+·) := by decide +kernel

/-- The literal original buyers attached to all 37 signed source exceptions. -/
theorem original {e : Control} (listed : e∈controls) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) : ThreeLowPairRank.Q P (buyer e) := by
  have h := List.all_eq_true.mp checked e listed
  simp only [ok, decide_eq_true_eq] at h
  exact original_labels inv ⟨_,_,h.2.1.trans h.2.2.symm⟩

/-- The physical meeting for signed row 39 extends to this entire binary
    progression, with every higher binary digit and every ternary lift. -/
theorem buyer39 (j : ℕ) {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ThreeLowPairRank.Q P (1640093215482122627918098 + 2^126*j) := by
  let b := 1640093215482122627918098
  let m := 2^126
  let c := 11726898937006267949879
  have lo := Row314AffineWordReplay.sound 126 b m c (3^75) (by decide +kernel) j
  have hi := Row314AffineWordReplay.sound 126 (9*b-1) (9*m) c (3^75) (by decide +kernel) j
  apply original_labels hp
  refine ⟨126,126,?_⟩
  change shortcutStep^[126] (b+m*j) = shortcutStep^[126] (9*(b+m*j)-1)
  have eqn : 9*(b+m*j)-1=9*b-1+(9*m)*j := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    have pb : 1 ≤ 9*b := by decide +kernel
    omega
  rw [eqn]
  exact lo.trans hi.symm


structure SparsePoint where
  buyer : ℕ
  lowerClock : ℕ
  upperClock : ℕ
  common : ℕ

def sparsePoints : List SparsePoint := [
  ⟨16719280739146,346,178,128⟩,
  ⟨28982123685514,210,224,8⟩,
  ⟨20004391787914,128,166,11⟩,
  ⟨27962610134410,151,132,74⟩,
  ⟨96356072009098,156,180,8⟩,
  ⟨21307809967498,159,346,20⟩,
  ⟨16404702145930,241,222,20⟩,
  ⟨27795458731402,139,207,17⟩,
  ⟨38159864955658,258,174,20⟩,
  ⟨17855590992778,200,211,20⟩,
  ⟨18182028955402,169,177,11⟩,
  ⟨25115969323018,206,187,92⟩,
  ⟨15913119349162,241,260,20⟩,
  ⟨16026053975146,170,208,44⟩,
  ⟨16347106974826,138,119,20⟩,
  ⟨20860724998378,174,220,11⟩,
  ⟨17096644850122,111,149,182⟩,
  ⟨26503435633258,239,166,377⟩,
  ⟨43245817131466,142,253,80⟩,
  ⟨16136925704650,155,217,8⟩]

def verified (p : SparsePoint) : Bool := decide (
  shortcutStep^[p.lowerClock] p.buyer=p.common ∧
  shortcutStep^[p.upperClock] (9*p.buyer-1)=p.common)

set_option maxHeartbeats 5000000 in
theorem sparse_checked : sparsePoints.all verified=true := by decide +kernel

/-- Original prices need no donor when the actual sparse buyer rails meet. -/
theorem sparse_original {p : SparsePoint} (listed : p∈sparsePoints) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) : TriplingOneFamilySparseRequests.Q P p.buyer := by
  have h := List.all_eq_true.mp sparse_checked p listed
  simp only [verified,decide_eq_true_eq] at h
  exact original_labels hp ⟨_,_,h.1.trans h.2.symm⟩

#print axioms sparse_original

/-- A raw two-port affine word pays the exact original comparison for every natural lift. -/
theorem dyadic {b m h x delta : ℕ} (pos : 0<b)
    (lower : Row314AffineWordReplay.run h b m=some (x,delta))
    (upper : Row314AffineWordReplay.run h (9*b-1) (9*m)=some (x,delta))
    {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (j : ℕ) :
    P (b+m*j) ↔ P (9*(b+m*j)-1) := by
  apply original_labels inv
  refine ⟨h,h,?_⟩
  have lo := Row314AffineWordReplay.sound _ _ _ _ _ lower j
  have hi := Row314AffineWordReplay.sound _ _ _ _ _ upper j
  have form : 9*(b+m*j)-1=(9*b-1)+(9*m)*j := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [form]
  exact lo.trans hi.symm

/-- This pure binary class contains a checked 167-bit Sparse fourth-residual buyer on row 2016. -/
theorem sparse837114 {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (j : ℕ) :
    TriplingOneFamilySparseRequests.Q P (837114+8388608*j) :=
  dyadic (h:=23) (x:=159104) (delta:=1594323) (by decide)
    (by decide +kernel) (by decide +kernel) inv j

theorem sparse14586 {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (j : ℕ) :
    TriplingOneFamilySparseRequests.Q P (14586+32768*j) :=
  dyadic (h:=15) (x:=974) (delta:=2187) (by decide)
    (by decide +kernel) (by decide +kernel) inv j

theorem three19890 {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (j : ℕ) :
    ThreeLowPairRank.Q P (19890+32768*j) :=
  dyadic (h:=15) (x:=443) (delta:=729) (by decide)
    (by decide +kernel) (by decide +kernel) inv j

#print axioms dyadic
#print axioms sparse837114
#print axioms three19890

#print axioms original
#print axioms buyer39
end CollatzConjecture.HeightOneOrdinaryBuyerExamples
