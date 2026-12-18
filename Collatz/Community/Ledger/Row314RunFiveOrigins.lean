import Collatz.Community.Ledger.Row314CostedPointed

namespace CollatzConjecture.Row314RunFiveOrigins
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private structure Ray where
  index : ℕ
  start : ℕ
  step : ℕ
  claimStart : ℕ
  claimStep : ℕ
  claimFee : ℕ

private structure Ticket where
  index : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  start : ℕ
  step : ℕ
  g : ℕ
  m : ℤ
  constant : ℤ
  inU : ℤ
  inT : ℤ

def sourceRays : List (ℕ × ℕ) := [
  (1318341590138674,2404631929946112),
  (299094311190322,801543976648704),
  (1635000938938162,2404631929946112),
  (1357924008738610,2404631929946112),
  (6384891170930482,7213895789838336),
  (2317797659787058,7213895789838336),
  (1387610822688562,2404631929946112),
  (497006404190002,2404631929946112),
  (675127287889714,2404631929946112),
  (2396962496986930,7213895789838336),
  (170451450740530,801543976648704),
  (259511892590386,2404631929946112),
  (793874543689522,2404631929946112),
  (368363543740210,2404631929946112),
  (1476671264538418,2404631929946112),
  (4801594426933042,7213895789838336),
  (6473951612780338,7213895789838336),
  (5375539496632114,21641687369515008),
  (1575627311038258,7213895789838336),
  (2367275683036978,2404631929946112),
  (299094311190322,2404631929946112),
  (4672951566483250,64925062108545024),
  (1417297636638514,2404631929946112),
  (1862599845887794,2404631929946112),
  (516797613489970,2404631929946112),
  (2377171287686962,2404631929946112),
  (843352566939442,7213895789838336),
  (46531359235915570,64925062108545024),
  (3247984496885554,194775186325635072),
  (68173046605430578,194775186325635072),
  (133098108713975602,194775186325635072),
  (154739796083490610,194775186325635072),
  (24889671866400562,194775186325635072),
  (89814733974945586,194775186325635072),
  (10461880286723890,21641687369515008),
  (17675776076562226,21641687369515008),
  (20080408006508338,21641687369515008),
  (48935991165861682,64925062108545024),
  (5652616426831666,64925062108545024),
  (27294303796346674,64925062108545024),
  (34508199586185010,64925062108545024),
  (56149886955700018,64925062108545024),
  (12866512216670002,64925062108545024),
  (1189698729688882,2404631929946112),
  (384832300985383474,461689330549653504),
  (2100094357487410,2404631929946112),
  (2090198752837426,2404631929946112)
]
private def states : List Ray := [
  ⟨81,588679908,1073741824,331570,2239488,1214⟩,
  ⟨108,801328637,2147483648,87346,373248,56358711168229⟩,
  ⟨138,2920312033,4294967296,398386,559872,2295079170371106710902769⟩,
  ⟨139,2425418682,4294967296,409906,559872,2228226⟩,
  ⟨1385,237587459,268435456,10358578,26873856,4316⟩,
  ⟨1550,86247305,268435456,4828978,26873856,62550007914635⟩,
  ⟨1767,309805371,536870912,1308466,4478976,113337181543240232635654⟩,
  ⟨1768,110964292,536870912,3465010,4478976,570425734⟩,
  ⟨1794,150732508,536870912,2137906,4478976,58255⟩,
  ⟨1795,356772395,1073741824,4985650,6718464,5462⟩,
  ⟨1802,228335383,1073741824,672562,746496,52776680165642⟩,
  ⟨1850,115880010,1073741824,755506,2239488,206159387196⟩,
  ⟨1966,354489304,1073741824,1253170,2239488,1214⟩,
  ⟨2114,657942429,4294967296,131122,559872,7818762094290⟩,
  ⟨2189,659378958,1073741824,644914,2239488,950799755425526906974451384463⟩,
  ⟨2606,714686337,1073741824,506674,6718464,4594003829130692276891437461821189327075⟩,
  ⟨2787,240901477,268435456,9695026,26873856,3876179650780682715860687038374572636727⟩,
  ⟨2874,66676196,268435456,26836786,80621568,32489233279783902428524230632980⟩,
  ⟨2955,58630488,268435456,19316530,26873856,13447975821657028225335⟩,
  ⟨3228,528530557,536870912,2967346,4478976,65589472112584648409⟩,
  ⟨3408,534219091,4294967296,273970,559872,484900700878187251999132891408527865010225041713395264⟩,
  ⟨3772,19320518,268435456,199286578,241864704,2232749544259246854798013805043593410804431⟩,
  ⟨3907,316433407,536870912,1087282,4478976,117742797993819529500716806275323627370307⟩,
  ⟨4239,415853946,536870912,2248498,4478976,127016580086657257730760171347088343853538873⟩,
  ⟨4406,230765966,1073741824,1824562,2239488,11917153645296489241737680795702229491622965944560534878980⟩,
  ⟨4411,1061479805,1073741824,2147122,2239488,2686474995546476547795550191189295962062068588776056760018254030209774859⟩,
  ⟨4429,62763792,536870912,12828466,13436928,63508924747413180587630060503399239973181371⟩,
  ⟨4430,384771803,536870912,115844914,120932352,63508917907668376339258338745623890715411023⟩,
  ⟨4431,8952620,536870912,317398834,362797056,63508917366797027576650291831909089659940056⟩,
  ⟨4432,187909591,536870912,196466482,362797056,63508917558149346541067852717721428526367592⟩,
  ⟨4433,366866562,536870912,75534130,362797056,63508918362222987456799871002447068432685198⟩,
  ⟨4434,426518885,536870912,277088050,362797056,63508917412022503653636170948981988724911023⟩,
  ⟨4435,68604944,536870912,156155698,362797056,63508917687795598541218414657256168823445922⟩,
  ⟨4436,247561915,536870912,35223346,362797056,63508919857192824598763689423329256509432456⟩,
  ⟨4437,259530558,536870912,21786418,40310784,63508921584893786803135292500367282507609812⟩,
  ⟨4438,438487529,536870912,8349490,40310784,63508928873411861111566548512072793250277493⟩,
  ⟨4439,498139852,536870912,30744370,40310784,63508920265293726125196454966705562873721366⟩,
  ⟨4440,404655911,536870912,97929010,120932352,63508918063492759683668641124123832403146254⟩,
  ⟨4441,46741970,536870912,57618226,120932352,63508918768404954432280802221212671724519689⟩,
  ⟨4442,225698941,536870912,17307442,120932352,63508922756940832158104630502620398920206512⟩,
  ⟨4443,285351264,536870912,84492082,120932352,63508918223727853851749182621651268114406477⟩,
  ⟨4444,464308235,536870912,44181298,120932352,63508919289223766113328801385915226161249701⟩,
  ⟨4445,106394294,536870912,3870514,120932352,63508942548658556807843947994073474119644242⟩,
  ⟨4455,132809232,268435456,4276018,8957952,39846700480521291897634209541442071067784683151186080710112574167688983⟩,
  ⟨4687,14319950995,17179869184,18696754,26873856,795399738544314765787516573461991012808018622103819163152⟩,
  ⟨4763,234439117,268435456,479026,8957952,31606546554361311509422387981144323680038066027922⟩,
  ⟨4822,933337777,1073741824,1299250,2239488,583471307026360711026952212206147785375228235348547562361718912709190750106516552761⟩
]
private def tickets : List Ticket := [
  ⟨81,2652562,17915904,17809373526418,79164837199872,588679908,1073741824,73728,313727035,70577813,-71,313727035⟩,
  ⟨108,698770,2985984,17809373526418,79164837199872,801328637,2147483648,36864,2014922929,453288542,-76,2014922929⟩,
  ⟨138,3187090,4478976,17809373526418,79164837199872,2920312033,4294967296,18432,3534952507,795242945,-200,3534952507⟩,
  ⟨139,3279250,4478976,17809373526418,79164837199872,2425418682,4294967296,18432,3534952507,795242941,-200,3534952507⟩,
  ⟨1385,82868626,214990848,17809373526418,79164837199872,237587459,268435456,294912,15097193,3396334,-41,15097193⟩,
  ⟨1550,38631826,214990848,17809373526418,79164837199872,86247305,268435456,294912,15097193,3396343,-41,15097193⟩,
  ⟨1767,10467730,35831808,17809373526418,79164837199872,309805371,536870912,147456,313727035,70577782,-142,313727035⟩,
  ⟨1768,27720082,35831808,17809373526418,79164837199872,110964292,536870912,147456,313727035,70577714,-142,313727035⟩,
  ⟨1794,17103250,35831808,17809373526418,79164837199872,150732508,536870912,147456,313727035,70577756,-142,313727035⟩,
  ⟨1795,39885202,53747712,17809373526418,79164837199872,356772395,1073741824,73728,820403561,184562253,-557,820403561⟩,
  ⟨1802,5380498,5971968,17809373526418,79164837199872,228335383,1073741824,73728,941181105,211733408,-71,941181105⟩,
  ⟨1850,6044050,17915904,17809373526418,79164837199872,115880010,1073741824,73728,313727035,70577800,-71,313727035⟩,
  ⟨1966,10025362,17915904,17809373526418,79164837199872,354489304,1073741824,73728,313727035,70577784,-71,313727035⟩,
  ⟨2114,1048978,4478976,17809373526418,79164837199872,657942429,4294967296,18432,3534952507,795243041,-200,3534952507⟩,
  ⟨2189,5159314,17915904,17809373526418,79164837199872,659378958,1073741824,73728,313727035,70577803,-71,313727035⟩,
  ⟨2606,4053394,53747712,17809373526418,79164837199872,714686337,1073741824,73728,820403561,184562624,-557,820403561⟩,
  ⟨2787,77560210,214990848,17809373526418,79164837199872,240901477,268435456,294912,15097193,3396335,-41,15097193⟩,
  ⟨2874,214694290,644972544,17809373526418,79164837199872,66676196,268435456,294912,94510883,21261451,-770,94510883⟩,
  ⟨2955,154532242,214990848,17809373526418,79164837199872,58630488,268435456,294912,15097193,3396321,-41,15097193⟩,
  ⟨3228,23738770,35831808,17809373526418,79164837199872,528530557,536870912,147456,313727035,70577729,-142,313727035⟩,
  ⟨3408,2191762,4478976,17809373526418,79164837199872,534219091,4294967296,18432,3534952507,795242990,-200,3534952507⟩,
  ⟨3772,1594292626,1934917632,17809373526418,79164837199872,19320518,268435456,294912,120982113,27214390,-2957,120982113⟩,
  ⟨3907,8698258,35831808,17809373526418,79164837199872,316433407,536870912,147456,313727035,70577789,-142,313727035⟩,
  ⟨4239,17987986,35831808,17809373526418,79164837199872,415853946,536870912,147456,313727035,70577752,-142,313727035⟩,
  ⟨4406,14596498,17915904,17809373526418,79164837199872,230765966,1073741824,73728,313727035,70577766,-71,313727035⟩,
  ⟨4411,17176978,17915904,17809373526418,79164837199872,1061479805,1073741824,73728,313727035,70577755,-71,313727035⟩,
  ⟨4429,102627730,107495424,17809373526418,79164837199872,62763792,536870912,147456,283532649,63784755,-385,283532649⟩,
  ⟨4430,926759314,967458816,17809373526418,79164837199872,384771803,536870912,147456,389417569,87601039,-4759,389417569⟩,
  ⟨4431,2539190674,2902376448,17809373526418,79164837199872,8952620,536870912,147456,308762827,69451144,-11320,308762827⟩,
  ⟨4432,1571731858,2902376448,17809373526418,79164837199872,187909591,536870912,147456,308762827,69454917,-11320,308762827⟩,
  ⟨4433,604273042,2902376448,17809373526418,79164837199872,366866562,536870912,147456,308762827,69458690,-11320,308762827⟩,
  ⟨4434,2216704402,2902376448,17809373526418,79164837199872,426518885,536870912,147456,308762827,69452401,-11320,308762827⟩,
  ⟨4435,1249245586,2902376448,17809373526418,79164837199872,68604944,536870912,147456,308762827,69456175,-11320,308762827⟩,
  ⟨4436,281786770,2902376448,17809373526418,79164837199872,247561915,536870912,147456,308762827,69459948,-11320,308762827⟩,
  ⟨4437,174291346,322486272,17809373526418,79164837199872,259530558,536870912,147456,94510883,21261499,-385,94510883⟩,
  ⟨4438,66795922,322486272,17809373526418,79164837199872,438487529,536870912,147456,94510883,21261627,-385,94510883⟩,
  ⟨4439,245954962,322486272,17809373526418,79164837199872,498139852,536870912,147456,94510883,21261413,-385,94510883⟩,
  ⟨4440,783432082,967458816,17809373526418,79164837199872,404655911,536870912,147456,389417569,87601744,-4759,389417569⟩,
  ⟨4441,460945810,967458816,17809373526418,79164837199872,46741970,536870912,147456,389417569,87603331,-4759,389417569⟩,
  ⟨4442,138459538,967458816,17809373526418,79164837199872,225698941,536870912,147456,389417569,87604917,-4759,389417569⟩,
  ⟨4443,675936658,967458816,17809373526418,79164837199872,285351264,536870912,147456,389417569,87602273,-4759,389417569⟩,
  ⟨4444,353450386,967458816,17809373526418,79164837199872,464308235,536870912,147456,389417569,87603859,-4759,389417569⟩,
  ⟨4445,30964114,967458816,17809373526418,79164837199872,106394294,536870912,147456,389417569,87605446,-4759,389417569⟩,
  ⟨4455,34208146,71663616,17809373526418,79164837199872,132809232,268435456,294912,45291579,10189032,-41,45291579⟩,
  ⟨4687,15333675922,22039921152,17809373526418,79164837199872,14319950995,17179869184,4608,2316664521,520721348,-644972,2316664521⟩,
  ⟨4763,3832210,71663616,17809373526418,79164837199872,234439117,268435456,294912,45291579,10189049,-41,45291579⟩,
  ⟨4822,10394002,17915904,17809373526418,79164837199872,933337777,1073741824,73728,313727035,70577782,-71,313727035⟩
]
private def Valid (x : Ticket) : Prop :=
  0<x.g ∧ x.start<x.step ∧
  -(x.g:ℤ)*x.start - (x.g:ℤ)*x.step*x.constant=x.m*((x.a:ℤ)-x.c) ∧
  (x.g:ℤ)-(x.g:ℤ)*x.step*x.inU=x.m*x.b ∧
  -(x.g:ℤ)*x.step*x.inT= -x.m*x.d

private instance (x : Ticket) : Decidable (Valid x) := by unfold Valid; infer_instance

private theorem solve {x : Ticket} (ok : Valid x) {u t : ℕ}
    (eq : x.a+x.b*u=x.c+x.d*t) : ∃ k : ℕ, u=x.start+x.step*k := by
  obtain ⟨positive,norm,h0,hu,ht⟩ := ok
  let k : ℤ := x.constant+x.inU*u+x.inT*t
  have eqInt : (x.a:ℤ)+x.b*(u:ℤ) = (x.c:ℤ)+x.d*(t:ℤ) := by exact_mod_cast eq
  have scaled : (x.g:ℤ)*((u:ℤ)-x.start-x.step*k)=0 := by
    calc
      _ = (-(x.g:ℤ)*x.start - (x.g:ℤ)*x.step*x.constant)
          + ((x.g:ℤ)-(x.g:ℤ)*x.step*x.inU)*u + (-(x.g:ℤ)*x.step*x.inT)*t := by dsimp [k]; ring
      _ = x.m*((x.a+x.b*(u:ℤ))-(x.c+x.d*(t:ℤ))) := by rw [h0,hu,ht]; ring
      _ = 0 := by rw [eqInt]; simp
  have nz : (x.g:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have exactK := (mul_eq_zero.mp scaled).resolve_left nz
  have nk : 0 ≤ k := by
    by_contra! h
    have M := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (show (0:ℤ)≤x.step by positivity)
    rw [mul_neg_one] at M
    have bound : (x.start:ℤ)<x.step := by exact_mod_cast norm
    omega
  refine ⟨k.toNat,?_⟩
  have E : (u:ℤ)=(x.start:ℤ)+x.step*(k.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg nk]
    linarith only [exactK]
  exact_mod_cast E

private def stateOf (x : Ticket) (r : Ray) : Prop :=
  r.index=x.index ∧ r.start=x.start ∧ r.step=x.step
private instance (x : Ticket) (r : Ray) : Decidable (stateOf x r) := by unfold stateOf; infer_instance

private theorem ticketsOK : tickets.all (fun x =>
    decide (Valid x) && states.any (fun r => decide (stateOf x r)))=true := by decide +kernel

private def Good (i u : ℕ) : Prop := ∃ r∈states, r.index=i ∧ ∃ k : ℕ, u=r.start+r.step*k

private def Fits (i a b c d : ℕ) (x : Ticket) : Prop :=
  x.index=i ∧ x.a=a ∧ x.b=b ∧ x.c=c ∧ x.d=d
private instance (i a b c d : ℕ) (x : Ticket) : Decidable (Fits i a b c d x) := by unfold Fits; infer_instance

private def supported (i a b c d : ℕ) : Bool :=
  tickets.any (fun x => decide (Fits i a b c d x))

private theorem support_valid {i a b c d u t : ℕ} (ok : supported i a b c d=true)
    (h : a+b*u=c+d*t) : Good i u := by
  obtain ⟨x,mem,m⟩ := List.any_eq_true.mp ok
  obtain ⟨hi,ha,hb,hc,hd⟩ := of_decide_eq_true m
  obtain ⟨valid,row⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ticketsOK x mem)
  obtain ⟨r,hr,rel⟩ := List.any_eq_true.mp row
  obtain ⟨ri,ra,rd⟩ := of_decide_eq_true rel
  obtain ⟨k,hk⟩ := solve (of_decide_eq_true valid)
    (u:=u) (t:=t) (by simpa only [ha,hb,hc,hd] using h)
  exact ⟨r,hr,ri.trans hi,k,by simpa only [ra,rd] using hk⟩

private def apart (a b c d : ℕ) : Prop := a % Nat.gcd b d ≠ c % Nat.gcd b d
private instance (a b c d : ℕ) : Decidable (apart a b c d) := by
  unfold apart
  infer_instance

private theorem apart_ne {a b c d : ℕ} (h : apart a b c d) (u l : ℕ) :
    a+b*u ≠ c+d*l := by
  intro e
  have hb := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left b d)
  have hd := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right b d)
  apply h
  have hm := congrArg (fun x => x % Nat.gcd b d) e
  simpa [Nat.add_mod,Nat.mul_mod,hb,hd] using hm

private def Matches (header : Header) (i : ℕ) (n : Claim) : Prop :=
  match header i with
  | none => False
  | some d => d.form=n.form ∧ d.fee=n.fee
private instance (header : Header) (i : ℕ) (n : Claim) : Decidable (Matches header i n) := by
  unfold Matches
  split <;> infer_instance

private theorem matched {header : Header} {i : ℕ} {n : Claim} (h : Matches header i n) :
    header i=some n := by
  cases eq : header i with
  | none => simp [Matches,eq] at h
  | some d =>
    have pair : d.form=n.form ∧ d.fee=n.fee := by simpa [Matches,eq] using h
    have dn : d=n := by
      cases d
      cases n
      obtain ⟨rfl,rfl⟩ := pair
      rfl
    exact congrArg some dn



private def refTest (header : Header) (n : Node) (d : Claim) (a b : ℕ) (r : Ray) : Bool :=
  if r.index ∈ n.deps then
    if Matches header r.index d then
      decide (apart a b r.start r.step)
    else true
  else true

private def edgeOK (header : Header) (i : ℕ) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => apart e.gate.form.constant e.gate.form.slope 17809373526418 79164837199872 ∨
      supported i e.gate.form.constant e.gate.form.slope 17809373526418 79164837199872=true
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => states.all (refTest header n d (offset d.form e.gate.form) (stride d.form e.gate.form))=true

private instance (header : Header) (i : ℕ) (n : Node) (e : Edge) : Decidable (edgeOK header i n e) := by
  unfold edgeOK
  split
  · infer_instance
  · split <;> infer_instance

private def ck (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => decide (Matches header i n.claim) &&
      n.edges.all (fun e => decide (edgeOK header i n e)) && ck header (i+1) ns

private def G (header : Header) (start : ℕ) (get : ℕ → Option Node) : Prop :=
  ∀ k n, get k=some n → Matches header (start+k) n.claim ∧
    n.edges.all (fun e => decide (edgeOK header (start+k) n e))=true

private theorem cg {header : Header} {start : ℕ} {nodes : List Node}
    (ok : ck header start nodes=true) : G header start (fun k => nodes[k]?) := by
  intro k n hit
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨same,edges⟩ := Bool.and_eq_true_iff.mp head
    cases k with
    | zero =>
      have nx : x=n := by simpa using hit
      subst n
      exact ⟨by simpa using of_decide_eq_true same, edges⟩
    | succ k =>
      have rest : xs[k]?=some n := by simpa using hit
      have result := ih tail k rest
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

private theorem ag {header : Header} {start a : ℕ} {f g : ℕ → Option Node}
    (hf : G header start f) (hg : G header (start+a) g) :
    G header start (fun k => if k<a then f k else g (k-a)) := by
  intro k n hit
  by_cases lt : k<a
  · exact hf k n (by simpa [lt] using hit)
  · have eq : start+a+(k-a)=start+k := by omega
    have result := hg (k-a) n (by simpa [lt] using hit)
    simpa only [eq] using result



private theorem walk {header : Header} {get : ℕ → Option Node} (ok : G header 0 get)
    {i u c : ℕ} (t : Terminal get header i u c) : ∀ s, c=17809373526418+79164837199872*s → Good i u := by
  induction t with
  | @primitive i u n e hit mem bare =>
    intro s E
    obtain ⟨_,edges⟩ := ok i n hit
    have H : edgeOK header i n e := by
      simpa only [Nat.zero_add] using of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [edgeOK,bare] at H
    rcases H with apart | valid
    · exact False.elim (apart_ne apart u s E)
    · exact support_valid valid E
  | @via i u n e k d j c hit mem ref dep member index below ih =>
    intro s E
    obtain ⟨r,rmem,ri,z,addr⟩ := ih s E
    obtain ⟨_,edges⟩ := ok i n hit
    have H : edgeOK header i n e := by
      simpa only [Nat.zero_add] using of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [edgeOK,ref,dep] at H
    have RS := List.all_eq_true.mp H r rmem
    have memberR : r.index ∈ n.deps := ri.symm ▸ member
    have indexR : header r.index=some d := ri.symm ▸ index
    have matchR : Matches header r.index d := by simp [Matches,indexR]
    simp only [refTest,if_pos memberR,if_pos matchR] at RS
    exact False.elim (apart_ne (of_decide_eq_true RS) u z addr)

open Row314CompFiveData

private theorem q0 : ck header 0 chunk0=true := by decide +kernel
private theorem q1 : ck header 20 chunk1=true := by decide +kernel
private theorem q2 : ck header 38 chunk2=true := by decide +kernel
private theorem q3 : ck header 52 chunk3=true := by decide +kernel
private theorem q4 : ck header 63 chunk4=true := by decide +kernel
private theorem q5 : ck header 78 chunk5=true := by decide +kernel
private theorem q6 : ck header 90 chunk6=true := by decide +kernel
private theorem q7 : ck header 94 chunk7=true := by decide +kernel
private theorem q8 : ck header 99 chunk8=true := by decide +kernel
private theorem q9 : ck header 104 chunk9=true := by decide +kernel
private theorem q10 : ck header 108 chunk10=true := by decide +kernel
private theorem q11 : ck header 113 chunk11=true := by decide +kernel
private theorem q12 : ck header 119 chunk12=true := by decide +kernel
private theorem q13 : ck header 125 chunk13=true := by decide +kernel
private theorem q14 : ck header 131 chunk14=true := by decide +kernel
private theorem q15 : ck header 137 chunk15=true := by decide +kernel
private theorem q16 : ck header 142 chunk16=true := by decide +kernel
private theorem q17 : ck header 147 chunk17=true := by decide +kernel
private theorem q18 : ck header 153 chunk18=true := by decide +kernel
private theorem q19 : ck header 158 chunk19=true := by decide +kernel
private theorem q20 : ck header 163 chunk20=true := by decide +kernel
private theorem q21 : ck header 169 chunk21=true := by decide +kernel
private theorem q22 : ck header 175 chunk22=true := by decide +kernel
private theorem q23 : ck header 183 chunk23=true := by decide +kernel
private theorem q24 : ck header 189 chunk24=true := by decide +kernel
private theorem q25 : ck header 194 chunk25=true := by decide +kernel
private theorem q26 : ck header 199 chunk26=true := by decide +kernel
private theorem q27 : ck header 205 chunk27=true := by decide +kernel
private theorem q28 : ck header 211 chunk28=true := by decide +kernel
private theorem q29 : ck header 216 chunk29=true := by decide +kernel
private theorem q30 : ck header 225 chunk30=true := by decide +kernel
private theorem q31 : ck header 232 chunk31=true := by decide +kernel
private theorem q32 : ck header 240 chunk32=true := by decide +kernel
private theorem q33 : ck header 248 chunk33=true := by decide +kernel
private theorem q34 : ck header 255 chunk34=true := by decide +kernel
private theorem q35 : ck header 261 chunk35=true := by decide +kernel
private theorem q36 : ck header 266 chunk36=true := by decide +kernel
private theorem q37 : ck header 273 chunk37=true := by decide +kernel
private theorem q38 : ck header 283 chunk38=true := by decide +kernel
private theorem q39 : ck header 288 chunk39=true := by decide +kernel
private theorem q40 : ck header 295 chunk40=true := by decide +kernel
private theorem q41 : ck header 312 chunk41=true := by decide +kernel
private theorem q42 : ck header 323 chunk42=true := by decide +kernel
private theorem q43 : ck header 339 chunk43=true := by decide +kernel
private theorem q44 : ck header 353 chunk44=true := by decide +kernel
private theorem q45 : ck header 366 chunk45=true := by decide +kernel
private theorem q46 : ck header 376 chunk46=true := by decide +kernel
private theorem q47 : ck header 383 chunk47=true := by decide +kernel
private theorem q48 : ck header 388 chunk48=true := by decide +kernel
private theorem q49 : ck header 393 chunk49=true := by decide +kernel
private theorem q50 : ck header 402 chunk50=true := by decide +kernel
private theorem q51 : ck header 420 chunk51=true := by decide +kernel
private theorem q52 : ck header 432 chunk52=true := by decide +kernel
private theorem q53 : ck header 438 chunk53=true := by decide +kernel
private theorem q54 : ck header 447 chunk54=true := by decide +kernel
private theorem q55 : ck header 464 chunk55=true := by decide +kernel
private theorem q56 : ck header 480 chunk56=true := by decide +kernel
private theorem q57 : ck header 491 chunk57=true := by decide +kernel
private theorem q58 : ck header 501 chunk58=true := by decide +kernel
private theorem q59 : ck header 516 chunk59=true := by decide +kernel
private theorem q60 : ck header 535 chunk60=true := by decide +kernel
private theorem q61 : ck header 545 chunk61=true := by decide +kernel
private theorem q62 : ck header 557 chunk62=true := by decide +kernel
private theorem q63 : ck header 574 chunk63=true := by decide +kernel
private theorem q64 : ck header 583 chunk64=true := by decide +kernel
private theorem q65 : ck header 591 chunk65=true := by decide +kernel
private theorem q66 : ck header 598 chunk66=true := by decide +kernel
private theorem q67 : ck header 606 chunk67=true := by decide +kernel
private theorem q68 : ck header 618 chunk68=true := by decide +kernel
private theorem q69 : ck header 629 chunk69=true := by decide +kernel
private theorem q70 : ck header 643 chunk70=true := by decide +kernel
private theorem q71 : ck header 658 chunk71=true := by decide +kernel
private theorem q72 : ck header 674 chunk72=true := by decide +kernel
private theorem q73 : ck header 687 chunk73=true := by decide +kernel
private theorem q74 : ck header 698 chunk74=true := by decide +kernel
private theorem q75 : ck header 712 chunk75=true := by decide +kernel
private theorem q76 : ck header 731 chunk76=true := by decide +kernel
private theorem q77 : ck header 740 chunk77=true := by decide +kernel
private theorem q78 : ck header 749 chunk78=true := by decide +kernel
private theorem q79 : ck header 756 chunk79=true := by decide +kernel
private theorem q80 : ck header 766 chunk80=true := by decide +kernel
private theorem q81 : ck header 776 chunk81=true := by decide +kernel
private theorem q82 : ck header 783 chunk82=true := by decide +kernel
private theorem q83 : ck header 790 chunk83=true := by decide +kernel
private theorem q84 : ck header 799 chunk84=true := by decide +kernel
private theorem q85 : ck header 808 chunk85=true := by decide +kernel
private theorem q86 : ck header 817 chunk86=true := by decide +kernel
private theorem q87 : ck header 827 chunk87=true := by decide +kernel
private theorem q88 : ck header 837 chunk88=true := by decide +kernel
private theorem q89 : ck header 846 chunk89=true := by decide +kernel
private theorem q90 : ck header 854 chunk90=true := by decide +kernel
private theorem q91 : ck header 863 chunk91=true := by decide +kernel
private theorem q92 : ck header 869 chunk92=true := by decide +kernel
private theorem q93 : ck header 876 chunk93=true := by decide +kernel
private theorem q94 : ck header 885 chunk94=true := by decide +kernel
private theorem q95 : ck header 897 chunk95=true := by decide +kernel
private theorem q96 : ck header 906 chunk96=true := by decide +kernel
private theorem q97 : ck header 911 chunk97=true := by decide +kernel
private theorem q98 : ck header 917 chunk98=true := by decide +kernel
private theorem q99 : ck header 930 chunk99=true := by decide +kernel
private theorem q100 : ck header 941 chunk100=true := by decide +kernel
private theorem q101 : ck header 954 chunk101=true := by decide +kernel
private theorem q102 : ck header 964 chunk102=true := by decide +kernel
private theorem q103 : ck header 983 chunk103=true := by decide +kernel
private theorem q104 : ck header 999 chunk104=true := by decide +kernel
private theorem q105 : ck header 1018 chunk105=true := by decide +kernel
private theorem q106 : ck header 1031 chunk106=true := by decide +kernel
private theorem q107 : ck header 1038 chunk107=true := by decide +kernel
private theorem q108 : ck header 1048 chunk108=true := by decide +kernel
private theorem q109 : ck header 1061 chunk109=true := by decide +kernel
private theorem q110 : ck header 1068 chunk110=true := by decide +kernel
private theorem q111 : ck header 1080 chunk111=true := by decide +kernel
private theorem q112 : ck header 1090 chunk112=true := by decide +kernel
private theorem q113 : ck header 1105 chunk113=true := by decide +kernel
private theorem q114 : ck header 1114 chunk114=true := by decide +kernel
private theorem q115 : ck header 1126 chunk115=true := by decide +kernel
private theorem q116 : ck header 1137 chunk116=true := by decide +kernel
private theorem q117 : ck header 1145 chunk117=true := by decide +kernel
private theorem q118 : ck header 1155 chunk118=true := by decide +kernel
private theorem q119 : ck header 1161 chunk119=true := by decide +kernel
private theorem q120 : ck header 1169 chunk120=true := by decide +kernel
private theorem q121 : ck header 1179 chunk121=true := by decide +kernel
private theorem q122 : ck header 1195 chunk122=true := by decide +kernel
private theorem q123 : ck header 1207 chunk123=true := by decide +kernel
private theorem q124 : ck header 1216 chunk124=true := by decide +kernel
private theorem q125 : ck header 1230 chunk125=true := by decide +kernel
private theorem q126 : ck header 1239 chunk126=true := by decide +kernel
private theorem q127 : ck header 1254 chunk127=true := by decide +kernel
private theorem q128 : ck header 1271 chunk128=true := by decide +kernel
private theorem q129 : ck header 1286 chunk129=true := by decide +kernel
private theorem q130 : ck header 1299 chunk130=true := by decide +kernel
private theorem q131 : ck header 1312 chunk131=true := by decide +kernel
private theorem q132 : ck header 1328 chunk132=true := by decide +kernel
private theorem q133 : ck header 1340 chunk133=true := by decide +kernel
private theorem q134 : ck header 1352 chunk134=true := by decide +kernel
private theorem q135 : ck header 1365 chunk135=true := by decide +kernel
private theorem q136 : ck header 1382 chunk136=true := by decide +kernel
private theorem q137 : ck header 1398 chunk137=true := by decide +kernel
private theorem q138 : ck header 1411 chunk138=true := by decide +kernel
private theorem q139 : ck header 1420 chunk139=true := by decide +kernel
private theorem q140 : ck header 1430 chunk140=true := by decide +kernel
private theorem q141 : ck header 1444 chunk141=true := by decide +kernel
private theorem q142 : ck header 1453 chunk142=true := by decide +kernel
private theorem q143 : ck header 1462 chunk143=true := by decide +kernel
private theorem q144 : ck header 1479 chunk144=true := by decide +kernel
private theorem q145 : ck header 1491 chunk145=true := by decide +kernel
private theorem q146 : ck header 1505 chunk146=true := by decide +kernel
private theorem q147 : ck header 1516 chunk147=true := by decide +kernel
private theorem q148 : ck header 1530 chunk148=true := by decide +kernel
private theorem q149 : ck header 1544 chunk149=true := by decide +kernel
private theorem q150 : ck header 1557 chunk150=true := by decide +kernel
private theorem q151 : ck header 1570 chunk151=true := by decide +kernel
private theorem q152 : ck header 1585 chunk152=true := by decide +kernel
private theorem q153 : ck header 1602 chunk153=true := by decide +kernel
private theorem q154 : ck header 1617 chunk154=true := by decide +kernel
private theorem q155 : ck header 1632 chunk155=true := by decide +kernel
private theorem q156 : ck header 1652 chunk156=true := by decide +kernel
private theorem q157 : ck header 1672 chunk157=true := by decide +kernel
private theorem q158 : ck header 1681 chunk158=true := by decide +kernel
private theorem q159 : ck header 1691 chunk159=true := by decide +kernel
private theorem q160 : ck header 1704 chunk160=true := by decide +kernel
private theorem q161 : ck header 1716 chunk161=true := by decide +kernel
private theorem q162 : ck header 1727 chunk162=true := by decide +kernel
private theorem q163 : ck header 1735 chunk163=true := by decide +kernel
private theorem q164 : ck header 1742 chunk164=true := by decide +kernel
private theorem q165 : ck header 1753 chunk165=true := by decide +kernel
private theorem q166 : ck header 1762 chunk166=true := by decide +kernel
private theorem q167 : ck header 1770 chunk167=true := by decide +kernel
private theorem q168 : ck header 1776 chunk168=true := by decide +kernel
private theorem q169 : ck header 1783 chunk169=true := by decide +kernel
private theorem q170 : ck header 1790 chunk170=true := by decide +kernel
private theorem q171 : ck header 1798 chunk171=true := by decide +kernel
private theorem q172 : ck header 1805 chunk172=true := by decide +kernel
private theorem q173 : ck header 1812 chunk173=true := by decide +kernel
private theorem q174 : ck header 1820 chunk174=true := by decide +kernel
private theorem q175 : ck header 1826 chunk175=true := by decide +kernel
private theorem q176 : ck header 1833 chunk176=true := by decide +kernel
private theorem q177 : ck header 1839 chunk177=true := by decide +kernel
private theorem q178 : ck header 1848 chunk178=true := by decide +kernel
private theorem q179 : ck header 1856 chunk179=true := by decide +kernel
private theorem q180 : ck header 1874 chunk180=true := by decide +kernel
private theorem q181 : ck header 1892 chunk181=true := by decide +kernel
private theorem q182 : ck header 1909 chunk182=true := by decide +kernel
private theorem q183 : ck header 1929 chunk183=true := by decide +kernel
private theorem q184 : ck header 1940 chunk184=true := by decide +kernel
private theorem q185 : ck header 1957 chunk185=true := by decide +kernel
private theorem q186 : ck header 1970 chunk186=true := by decide +kernel
private theorem q187 : ck header 1984 chunk187=true := by decide +kernel
private theorem q188 : ck header 1990 chunk188=true := by decide +kernel
private theorem q189 : ck header 1994 chunk189=true := by decide +kernel
private theorem q190 : ck header 2007 chunk190=true := by decide +kernel
private theorem q191 : ck header 2013 chunk191=true := by decide +kernel
private theorem q192 : ck header 2017 chunk192=true := by decide +kernel
private theorem q193 : ck header 2021 chunk193=true := by decide +kernel
private theorem q194 : ck header 2028 chunk194=true := by decide +kernel
private theorem q195 : ck header 2044 chunk195=true := by decide +kernel
private theorem q196 : ck header 2052 chunk196=true := by decide +kernel
private theorem q197 : ck header 2057 chunk197=true := by decide +kernel
private theorem q198 : ck header 2064 chunk198=true := by decide +kernel
private theorem q199 : ck header 2071 chunk199=true := by decide +kernel
private theorem q200 : ck header 2078 chunk200=true := by decide +kernel
private theorem q201 : ck header 2087 chunk201=true := by decide +kernel
private theorem q202 : ck header 2097 chunk202=true := by decide +kernel
private theorem q203 : ck header 2102 chunk203=true := by decide +kernel
private theorem q204 : ck header 2107 chunk204=true := by decide +kernel
private theorem q205 : ck header 2111 chunk205=true := by decide +kernel
private theorem q206 : ck header 2116 chunk206=true := by decide +kernel
private theorem q207 : ck header 2121 chunk207=true := by decide +kernel
private theorem q208 : ck header 2126 chunk208=true := by decide +kernel
private theorem q209 : ck header 2132 chunk209=true := by decide +kernel
private theorem q210 : ck header 2137 chunk210=true := by decide +kernel
private theorem q211 : ck header 2142 chunk211=true := by decide +kernel
private theorem q212 : ck header 2146 chunk212=true := by decide +kernel
private theorem q213 : ck header 2150 chunk213=true := by decide +kernel
private theorem q214 : ck header 2155 chunk214=true := by decide +kernel
private theorem q215 : ck header 2160 chunk215=true := by decide +kernel
private theorem q216 : ck header 2166 chunk216=true := by decide +kernel
private theorem q217 : ck header 2172 chunk217=true := by decide +kernel
private theorem q218 : ck header 2177 chunk218=true := by decide +kernel
private theorem q219 : ck header 2184 chunk219=true := by decide +kernel
private theorem q220 : ck header 2189 chunk220=true := by decide +kernel
private theorem q221 : ck header 2193 chunk221=true := by decide +kernel
private theorem q222 : ck header 2198 chunk222=true := by decide +kernel
private theorem q223 : ck header 2202 chunk223=true := by decide +kernel
private theorem q224 : ck header 2207 chunk224=true := by decide +kernel
private theorem q225 : ck header 2212 chunk225=true := by decide +kernel
private theorem q226 : ck header 2217 chunk226=true := by decide +kernel
private theorem q227 : ck header 2224 chunk227=true := by decide +kernel
private theorem q228 : ck header 2233 chunk228=true := by decide +kernel
private theorem q229 : ck header 2243 chunk229=true := by decide +kernel
private theorem q230 : ck header 2249 chunk230=true := by decide +kernel
private theorem q231 : ck header 2255 chunk231=true := by decide +kernel
private theorem q232 : ck header 2261 chunk232=true := by decide +kernel
private theorem q233 : ck header 2266 chunk233=true := by decide +kernel
private theorem q234 : ck header 2271 chunk234=true := by decide +kernel
private theorem q235 : ck header 2276 chunk235=true := by decide +kernel
private theorem q236 : ck header 2281 chunk236=true := by decide +kernel
private theorem q237 : ck header 2286 chunk237=true := by decide +kernel
private theorem q238 : ck header 2293 chunk238=true := by decide +kernel
private theorem q239 : ck header 2301 chunk239=true := by decide +kernel
private theorem q240 : ck header 2307 chunk240=true := by decide +kernel
private theorem q241 : ck header 2317 chunk241=true := by decide +kernel
private theorem q242 : ck header 2329 chunk242=true := by decide +kernel
private theorem q243 : ck header 2338 chunk243=true := by decide +kernel
private theorem q244 : ck header 2347 chunk244=true := by decide +kernel
private theorem q245 : ck header 2353 chunk245=true := by decide +kernel
private theorem q246 : ck header 2360 chunk246=true := by decide +kernel
private theorem q247 : ck header 2370 chunk247=true := by decide +kernel
private theorem q248 : ck header 2375 chunk248=true := by decide +kernel
private theorem q249 : ck header 2381 chunk249=true := by decide +kernel
private theorem q250 : ck header 2386 chunk250=true := by decide +kernel
private theorem q251 : ck header 2392 chunk251=true := by decide +kernel
private theorem q252 : ck header 2402 chunk252=true := by decide +kernel
private theorem q253 : ck header 2409 chunk253=true := by decide +kernel
private theorem q254 : ck header 2420 chunk254=true := by decide +kernel
private theorem q255 : ck header 2429 chunk255=true := by decide +kernel
private theorem q256 : ck header 2435 chunk256=true := by decide +kernel
private theorem q257 : ck header 2449 chunk257=true := by decide +kernel
private theorem q258 : ck header 2454 chunk258=true := by decide +kernel
private theorem q259 : ck header 2463 chunk259=true := by decide +kernel
private theorem q260 : ck header 2469 chunk260=true := by decide +kernel
private theorem q261 : ck header 2474 chunk261=true := by decide +kernel
private theorem q262 : ck header 2481 chunk262=true := by decide +kernel
private theorem q263 : ck header 2487 chunk263=true := by decide +kernel
private theorem q264 : ck header 2498 chunk264=true := by decide +kernel
private theorem q265 : ck header 2506 chunk265=true := by decide +kernel
private theorem q266 : ck header 2518 chunk266=true := by decide +kernel
private theorem q267 : ck header 2523 chunk267=true := by decide +kernel
private theorem q268 : ck header 2529 chunk268=true := by decide +kernel
private theorem q269 : ck header 2537 chunk269=true := by decide +kernel
private theorem q270 : ck header 2542 chunk270=true := by decide +kernel
private theorem q271 : ck header 2548 chunk271=true := by decide +kernel
private theorem q272 : ck header 2553 chunk272=true := by decide +kernel
private theorem q273 : ck header 2560 chunk273=true := by decide +kernel
private theorem q274 : ck header 2565 chunk274=true := by decide +kernel
private theorem q275 : ck header 2571 chunk275=true := by decide +kernel
private theorem q276 : ck header 2578 chunk276=true := by decide +kernel
private theorem q277 : ck header 2586 chunk277=true := by decide +kernel
private theorem q278 : ck header 2593 chunk278=true := by decide +kernel
private theorem q279 : ck header 2599 chunk279=true := by decide +kernel
private theorem q280 : ck header 2606 chunk280=true := by decide +kernel
private theorem q281 : ck header 2613 chunk281=true := by decide +kernel
private theorem q282 : ck header 2619 chunk282=true := by decide +kernel
private theorem q283 : ck header 2626 chunk283=true := by decide +kernel
private theorem q284 : ck header 2632 chunk284=true := by decide +kernel
private theorem q285 : ck header 2638 chunk285=true := by decide +kernel
private theorem q286 : ck header 2642 chunk286=true := by decide +kernel
private theorem q287 : ck header 2648 chunk287=true := by decide +kernel
private theorem q288 : ck header 2657 chunk288=true := by decide +kernel
private theorem q289 : ck header 2665 chunk289=true := by decide +kernel
private theorem q290 : ck header 2672 chunk290=true := by decide +kernel
private theorem q291 : ck header 2679 chunk291=true := by decide +kernel
private theorem q292 : ck header 2688 chunk292=true := by decide +kernel
private theorem q293 : ck header 2697 chunk293=true := by decide +kernel
private theorem q294 : ck header 2709 chunk294=true := by decide +kernel
private theorem q295 : ck header 2719 chunk295=true := by decide +kernel
private theorem q296 : ck header 2727 chunk296=true := by decide +kernel
private theorem q297 : ck header 2733 chunk297=true := by decide +kernel
private theorem q298 : ck header 2739 chunk298=true := by decide +kernel
private theorem q299 : ck header 2745 chunk299=true := by decide +kernel
private theorem q300 : ck header 2751 chunk300=true := by decide +kernel
private theorem q301 : ck header 2757 chunk301=true := by decide +kernel
private theorem q302 : ck header 2766 chunk302=true := by decide +kernel
private theorem q303 : ck header 2772 chunk303=true := by decide +kernel
private theorem q304 : ck header 2777 chunk304=true := by decide +kernel
private theorem q305 : ck header 2783 chunk305=true := by decide +kernel
private theorem q306 : ck header 2788 chunk306=true := by decide +kernel
private theorem q307 : ck header 2793 chunk307=true := by decide +kernel
private theorem q308 : ck header 2798 chunk308=true := by decide +kernel
private theorem q309 : ck header 2805 chunk309=true := by decide +kernel
private theorem q310 : ck header 2812 chunk310=true := by decide +kernel
private theorem q311 : ck header 2818 chunk311=true := by decide +kernel
private theorem q312 : ck header 2825 chunk312=true := by decide +kernel
private theorem q313 : ck header 2830 chunk313=true := by decide +kernel
private theorem q314 : ck header 2834 chunk314=true := by decide +kernel
private theorem q315 : ck header 2839 chunk315=true := by decide +kernel
private theorem q316 : ck header 2847 chunk316=true := by decide +kernel
private theorem q317 : ck header 2856 chunk317=true := by decide +kernel
private theorem q318 : ck header 2868 chunk318=true := by decide +kernel
private theorem q319 : ck header 2876 chunk319=true := by decide +kernel
private theorem q320 : ck header 2886 chunk320=true := by decide +kernel
private theorem q321 : ck header 2897 chunk321=true := by decide +kernel
private theorem q322 : ck header 2905 chunk322=true := by decide +kernel
private theorem q323 : ck header 2912 chunk323=true := by decide +kernel
private theorem q324 : ck header 2920 chunk324=true := by decide +kernel
private theorem q325 : ck header 2927 chunk325=true := by decide +kernel
private theorem q326 : ck header 2934 chunk326=true := by decide +kernel
private theorem q327 : ck header 2944 chunk327=true := by decide +kernel
private theorem q328 : ck header 2952 chunk328=true := by decide +kernel
private theorem q329 : ck header 2961 chunk329=true := by decide +kernel
private theorem q330 : ck header 2969 chunk330=true := by decide +kernel
private theorem q331 : ck header 2978 chunk331=true := by decide +kernel
private theorem q332 : ck header 2985 chunk332=true := by decide +kernel
private theorem q333 : ck header 2992 chunk333=true := by decide +kernel
private theorem q334 : ck header 3000 chunk334=true := by decide +kernel
private theorem q335 : ck header 3008 chunk335=true := by decide +kernel
private theorem q336 : ck header 3015 chunk336=true := by decide +kernel
private theorem q337 : ck header 3022 chunk337=true := by decide +kernel
private theorem q338 : ck header 3030 chunk338=true := by decide +kernel
private theorem q339 : ck header 3037 chunk339=true := by decide +kernel
private theorem q340 : ck header 3043 chunk340=true := by decide +kernel
private theorem q341 : ck header 3048 chunk341=true := by decide +kernel
private theorem q342 : ck header 3055 chunk342=true := by decide +kernel
private theorem q343 : ck header 3063 chunk343=true := by decide +kernel
private theorem q344 : ck header 3075 chunk344=true := by decide +kernel
private theorem q345 : ck header 3085 chunk345=true := by decide +kernel
private theorem q346 : ck header 3093 chunk346=true := by decide +kernel
private theorem q347 : ck header 3103 chunk347=true := by decide +kernel
private theorem q348 : ck header 3114 chunk348=true := by decide +kernel
private theorem q349 : ck header 3124 chunk349=true := by decide +kernel
private theorem q350 : ck header 3133 chunk350=true := by decide +kernel
private theorem q351 : ck header 3149 chunk351=true := by decide +kernel
private theorem q352 : ck header 3155 chunk352=true := by decide +kernel
private theorem q353 : ck header 3162 chunk353=true := by decide +kernel
private theorem q354 : ck header 3171 chunk354=true := by decide +kernel
private theorem q355 : ck header 3178 chunk355=true := by decide +kernel
private theorem q356 : ck header 3185 chunk356=true := by decide +kernel
private theorem q357 : ck header 3193 chunk357=true := by decide +kernel
private theorem q358 : ck header 3201 chunk358=true := by decide +kernel
private theorem q359 : ck header 3209 chunk359=true := by decide +kernel
private theorem q360 : ck header 3218 chunk360=true := by decide +kernel
private theorem q361 : ck header 3225 chunk361=true := by decide +kernel
private theorem q362 : ck header 3229 chunk362=true := by decide +kernel
private theorem q363 : ck header 3234 chunk363=true := by decide +kernel
private theorem q364 : ck header 3239 chunk364=true := by decide +kernel
private theorem q365 : ck header 3242 chunk365=true := by decide +kernel
private theorem q366 : ck header 3247 chunk366=true := by decide +kernel
private theorem q367 : ck header 3251 chunk367=true := by decide +kernel
private theorem q368 : ck header 3259 chunk368=true := by decide +kernel
private theorem q369 : ck header 3264 chunk369=true := by decide +kernel
private theorem q370 : ck header 3269 chunk370=true := by decide +kernel
private theorem q371 : ck header 3275 chunk371=true := by decide +kernel
private theorem q372 : ck header 3280 chunk372=true := by decide +kernel
private theorem q373 : ck header 3286 chunk373=true := by decide +kernel
private theorem q374 : ck header 3291 chunk374=true := by decide +kernel
private theorem q375 : ck header 3295 chunk375=true := by decide +kernel
private theorem q376 : ck header 3304 chunk376=true := by decide +kernel
private theorem q377 : ck header 3314 chunk377=true := by decide +kernel
private theorem q378 : ck header 3324 chunk378=true := by decide +kernel
private theorem q379 : ck header 3336 chunk379=true := by decide +kernel
private theorem q380 : ck header 3347 chunk380=true := by decide +kernel
private theorem q381 : ck header 3357 chunk381=true := by decide +kernel
private theorem q382 : ck header 3367 chunk382=true := by decide +kernel
private theorem q383 : ck header 3373 chunk383=true := by decide +kernel
private theorem q384 : ck header 3380 chunk384=true := by decide +kernel
private theorem q385 : ck header 3388 chunk385=true := by decide +kernel
private theorem q386 : ck header 3395 chunk386=true := by decide +kernel
private theorem q387 : ck header 3400 chunk387=true := by decide +kernel
private theorem q388 : ck header 3405 chunk388=true := by decide +kernel
private theorem q389 : ck header 3410 chunk389=true := by decide +kernel
private theorem q390 : ck header 3414 chunk390=true := by decide +kernel
private theorem q391 : ck header 3419 chunk391=true := by decide +kernel
private theorem q392 : ck header 3425 chunk392=true := by decide +kernel
private theorem q393 : ck header 3430 chunk393=true := by decide +kernel
private theorem q394 : ck header 3436 chunk394=true := by decide +kernel
private theorem q395 : ck header 3440 chunk395=true := by decide +kernel
private theorem q396 : ck header 3444 chunk396=true := by decide +kernel
private theorem q397 : ck header 3448 chunk397=true := by decide +kernel
private theorem q398 : ck header 3452 chunk398=true := by decide +kernel
private theorem q399 : ck header 3456 chunk399=true := by decide +kernel
private theorem q400 : ck header 3461 chunk400=true := by decide +kernel
private theorem q401 : ck header 3466 chunk401=true := by decide +kernel
private theorem q402 : ck header 3471 chunk402=true := by decide +kernel
private theorem q403 : ck header 3477 chunk403=true := by decide +kernel
private theorem q404 : ck header 3483 chunk404=true := by decide +kernel
private theorem q405 : ck header 3488 chunk405=true := by decide +kernel
private theorem q406 : ck header 3493 chunk406=true := by decide +kernel
private theorem q407 : ck header 3497 chunk407=true := by decide +kernel
private theorem q408 : ck header 3501 chunk408=true := by decide +kernel
private theorem q409 : ck header 3505 chunk409=true := by decide +kernel
private theorem q410 : ck header 3509 chunk410=true := by decide +kernel
private theorem q411 : ck header 3515 chunk411=true := by decide +kernel
private theorem q412 : ck header 3520 chunk412=true := by decide +kernel
private theorem q413 : ck header 3525 chunk413=true := by decide +kernel
private theorem q414 : ck header 3533 chunk414=true := by decide +kernel
private theorem q415 : ck header 3541 chunk415=true := by decide +kernel
private theorem q416 : ck header 3547 chunk416=true := by decide +kernel
private theorem q417 : ck header 3553 chunk417=true := by decide +kernel
private theorem q418 : ck header 3560 chunk418=true := by decide +kernel
private theorem q419 : ck header 3565 chunk419=true := by decide +kernel
private theorem q420 : ck header 3570 chunk420=true := by decide +kernel
private theorem q421 : ck header 3577 chunk421=true := by decide +kernel
private theorem q422 : ck header 3582 chunk422=true := by decide +kernel
private theorem q423 : ck header 3587 chunk423=true := by decide +kernel
private theorem q424 : ck header 3592 chunk424=true := by decide +kernel
private theorem q425 : ck header 3598 chunk425=true := by decide +kernel
private theorem q426 : ck header 3604 chunk426=true := by decide +kernel
private theorem q427 : ck header 3611 chunk427=true := by decide +kernel
private theorem q428 : ck header 3620 chunk428=true := by decide +kernel
private theorem q429 : ck header 3627 chunk429=true := by decide +kernel
private theorem q430 : ck header 3635 chunk430=true := by decide +kernel
private theorem q431 : ck header 3646 chunk431=true := by decide +kernel
private theorem q432 : ck header 3652 chunk432=true := by decide +kernel
private theorem q433 : ck header 3659 chunk433=true := by decide +kernel
private theorem q434 : ck header 3665 chunk434=true := by decide +kernel
private theorem q435 : ck header 3672 chunk435=true := by decide +kernel
private theorem q436 : ck header 3678 chunk436=true := by decide +kernel
private theorem q437 : ck header 3687 chunk437=true := by decide +kernel
private theorem q438 : ck header 3694 chunk438=true := by decide +kernel
private theorem q439 : ck header 3700 chunk439=true := by decide +kernel
private theorem q440 : ck header 3707 chunk440=true := by decide +kernel
private theorem q441 : ck header 3714 chunk441=true := by decide +kernel
private theorem q442 : ck header 3722 chunk442=true := by decide +kernel
private theorem q443 : ck header 3728 chunk443=true := by decide +kernel
private theorem q444 : ck header 3736 chunk444=true := by decide +kernel
private theorem q445 : ck header 3743 chunk445=true := by decide +kernel
private theorem q446 : ck header 3752 chunk446=true := by decide +kernel
private theorem q447 : ck header 3757 chunk447=true := by decide +kernel
private theorem q448 : ck header 3763 chunk448=true := by decide +kernel
private theorem q449 : ck header 3771 chunk449=true := by decide +kernel
private theorem q450 : ck header 3781 chunk450=true := by decide +kernel
private theorem q451 : ck header 3786 chunk451=true := by decide +kernel
private theorem q452 : ck header 3791 chunk452=true := by decide +kernel
private theorem q453 : ck header 3798 chunk453=true := by decide +kernel
private theorem q454 : ck header 3804 chunk454=true := by decide +kernel
private theorem q455 : ck header 3812 chunk455=true := by decide +kernel
private theorem q456 : ck header 3820 chunk456=true := by decide +kernel
private theorem q457 : ck header 3827 chunk457=true := by decide +kernel
private theorem q458 : ck header 3833 chunk458=true := by decide +kernel
private theorem q459 : ck header 3838 chunk459=true := by decide +kernel
private theorem q460 : ck header 3844 chunk460=true := by decide +kernel
private theorem q461 : ck header 3849 chunk461=true := by decide +kernel
private theorem q462 : ck header 3854 chunk462=true := by decide +kernel
private theorem q463 : ck header 3862 chunk463=true := by decide +kernel
private theorem q464 : ck header 3867 chunk464=true := by decide +kernel
private theorem q465 : ck header 3873 chunk465=true := by decide +kernel
private theorem q466 : ck header 3880 chunk466=true := by decide +kernel
private theorem q467 : ck header 3885 chunk467=true := by decide +kernel
private theorem q468 : ck header 3891 chunk468=true := by decide +kernel
private theorem q469 : ck header 3898 chunk469=true := by decide +kernel
private theorem q470 : ck header 3904 chunk470=true := by decide +kernel
private theorem q471 : ck header 3909 chunk471=true := by decide +kernel
private theorem q472 : ck header 3915 chunk472=true := by decide +kernel
private theorem q473 : ck header 3921 chunk473=true := by decide +kernel
private theorem q474 : ck header 3927 chunk474=true := by decide +kernel
private theorem q475 : ck header 3932 chunk475=true := by decide +kernel
private theorem q476 : ck header 3939 chunk476=true := by decide +kernel
private theorem q477 : ck header 3947 chunk477=true := by decide +kernel
private theorem q478 : ck header 3952 chunk478=true := by decide +kernel
private theorem q479 : ck header 3960 chunk479=true := by decide +kernel
private theorem q480 : ck header 3967 chunk480=true := by decide +kernel
private theorem q481 : ck header 3973 chunk481=true := by decide +kernel
private theorem q482 : ck header 3979 chunk482=true := by decide +kernel
private theorem q483 : ck header 3987 chunk483=true := by decide +kernel
private theorem q484 : ck header 3994 chunk484=true := by decide +kernel
private theorem q485 : ck header 4002 chunk485=true := by decide +kernel
private theorem q486 : ck header 4009 chunk486=true := by decide +kernel
private theorem q487 : ck header 4014 chunk487=true := by decide +kernel
private theorem q488 : ck header 4022 chunk488=true := by decide +kernel
private theorem q489 : ck header 4028 chunk489=true := by decide +kernel
private theorem q490 : ck header 4035 chunk490=true := by decide +kernel
private theorem q491 : ck header 4043 chunk491=true := by decide +kernel
private theorem q492 : ck header 4053 chunk492=true := by decide +kernel
private theorem q493 : ck header 4060 chunk493=true := by decide +kernel
private theorem q494 : ck header 4068 chunk494=true := by decide +kernel
private theorem q495 : ck header 4078 chunk495=true := by decide +kernel
private theorem q496 : ck header 4085 chunk496=true := by decide +kernel
private theorem q497 : ck header 4091 chunk497=true := by decide +kernel
private theorem q498 : ck header 4098 chunk498=true := by decide +kernel
private theorem q499 : ck header 4105 chunk499=true := by decide +kernel
private theorem q500 : ck header 4111 chunk500=true := by decide +kernel
private theorem q501 : ck header 4116 chunk501=true := by decide +kernel
private theorem q502 : ck header 4124 chunk502=true := by decide +kernel
private theorem q503 : ck header 4130 chunk503=true := by decide +kernel
private theorem q504 : ck header 4137 chunk504=true := by decide +kernel
private theorem q505 : ck header 4143 chunk505=true := by decide +kernel
private theorem q506 : ck header 4152 chunk506=true := by decide +kernel
private theorem q507 : ck header 4159 chunk507=true := by decide +kernel
private theorem q508 : ck header 4167 chunk508=true := by decide +kernel
private theorem q509 : ck header 4176 chunk509=true := by decide +kernel
private theorem q510 : ck header 4185 chunk510=true := by decide +kernel
private theorem q511 : ck header 4191 chunk511=true := by decide +kernel
private theorem q512 : ck header 4197 chunk512=true := by decide +kernel
private theorem q513 : ck header 4202 chunk513=true := by decide +kernel
private theorem q514 : ck header 4209 chunk514=true := by decide +kernel
private theorem q515 : ck header 4217 chunk515=true := by decide +kernel
private theorem q516 : ck header 4223 chunk516=true := by decide +kernel
private theorem q517 : ck header 4229 chunk517=true := by decide +kernel
private theorem q518 : ck header 4233 chunk518=true := by decide +kernel
private theorem q519 : ck header 4237 chunk519=true := by decide +kernel
private theorem q520 : ck header 4240 chunk520=true := by decide +kernel
private theorem q521 : ck header 4245 chunk521=true := by decide +kernel
private theorem q522 : ck header 4250 chunk522=true := by decide +kernel
private theorem q523 : ck header 4256 chunk523=true := by decide +kernel
private theorem q524 : ck header 4261 chunk524=true := by decide +kernel
private theorem q525 : ck header 4265 chunk525=true := by decide +kernel
private theorem q526 : ck header 4269 chunk526=true := by decide +kernel
private theorem q527 : ck header 4274 chunk527=true := by decide +kernel
private theorem q528 : ck header 4280 chunk528=true := by decide +kernel
private theorem q529 : ck header 4286 chunk529=true := by decide +kernel
private theorem q530 : ck header 4295 chunk530=true := by decide +kernel
private theorem q531 : ck header 4302 chunk531=true := by decide +kernel
private theorem q532 : ck header 4311 chunk532=true := by decide +kernel
private theorem q533 : ck header 4319 chunk533=true := by decide +kernel
private theorem q534 : ck header 4328 chunk534=true := by decide +kernel
private theorem q535 : ck header 4335 chunk535=true := by decide +kernel
private theorem q536 : ck header 4341 chunk536=true := by decide +kernel
private theorem q537 : ck header 4346 chunk537=true := by decide +kernel
private theorem q538 : ck header 4352 chunk538=true := by decide +kernel
private theorem q539 : ck header 4358 chunk539=true := by decide +kernel
private theorem q540 : ck header 4362 chunk540=true := by decide +kernel
private theorem q541 : ck header 4367 chunk541=true := by decide +kernel
private theorem q542 : ck header 4372 chunk542=true := by decide +kernel
private theorem q543 : ck header 4377 chunk543=true := by decide +kernel
private theorem q544 : ck header 4381 chunk544=true := by decide +kernel
private theorem q545 : ck header 4385 chunk545=true := by decide +kernel
private theorem q546 : ck header 4390 chunk546=true := by decide +kernel
private theorem q547 : ck header 4394 chunk547=true := by decide +kernel
private theorem q548 : ck header 4399 chunk548=true := by decide +kernel
private theorem q549 : ck header 4404 chunk549=true := by decide +kernel
private theorem q550 : ck header 4409 chunk550=true := by decide +kernel
private theorem q551 : ck header 4415 chunk551=true := by decide +kernel
private theorem q552 : ck header 4422 chunk552=true := by decide +kernel
private theorem q553 : ck header 4430 chunk553=true := by decide +kernel
private theorem q554 : ck header 4435 chunk554=true := by decide +kernel
private theorem q555 : ck header 4440 chunk555=true := by decide +kernel
private theorem q556 : ck header 4445 chunk556=true := by decide +kernel
private theorem q557 : ck header 4451 chunk557=true := by decide +kernel
private theorem q558 : ck header 4459 chunk558=true := by decide +kernel
private theorem q559 : ck header 4470 chunk559=true := by decide +kernel
private theorem q560 : ck header 4477 chunk560=true := by decide +kernel
private theorem q561 : ck header 4482 chunk561=true := by decide +kernel
private theorem q562 : ck header 4489 chunk562=true := by decide +kernel
private theorem q563 : ck header 4498 chunk563=true := by decide +kernel
private theorem q564 : ck header 4505 chunk564=true := by decide +kernel
private theorem q565 : ck header 4511 chunk565=true := by decide +kernel
private theorem q566 : ck header 4517 chunk566=true := by decide +kernel
private theorem q567 : ck header 4523 chunk567=true := by decide +kernel
private theorem q568 : ck header 4528 chunk568=true := by decide +kernel
private theorem q569 : ck header 4533 chunk569=true := by decide +kernel
private theorem q570 : ck header 4539 chunk570=true := by decide +kernel
private theorem q571 : ck header 4548 chunk571=true := by decide +kernel
private theorem q572 : ck header 4554 chunk572=true := by decide +kernel
private theorem q573 : ck header 4561 chunk573=true := by decide +kernel
private theorem q574 : ck header 4567 chunk574=true := by decide +kernel
private theorem q575 : ck header 4574 chunk575=true := by decide +kernel
private theorem q576 : ck header 4580 chunk576=true := by decide +kernel
private theorem q577 : ck header 4586 chunk577=true := by decide +kernel
private theorem q578 : ck header 4593 chunk578=true := by decide +kernel
private theorem q579 : ck header 4599 chunk579=true := by decide +kernel
private theorem q580 : ck header 4604 chunk580=true := by decide +kernel
private theorem q581 : ck header 4611 chunk581=true := by decide +kernel
private theorem q582 : ck header 4616 chunk582=true := by decide +kernel
private theorem q583 : ck header 4623 chunk583=true := by decide +kernel
private theorem q584 : ck header 4629 chunk584=true := by decide +kernel
private theorem q585 : ck header 4637 chunk585=true := by decide +kernel
private theorem q586 : ck header 4645 chunk586=true := by decide +kernel
private theorem q587 : ck header 4652 chunk587=true := by decide +kernel
private theorem q588 : ck header 4660 chunk588=true := by decide +kernel
private theorem q589 : ck header 4666 chunk589=true := by decide +kernel
private theorem q590 : ck header 4674 chunk590=true := by decide +kernel
private theorem q591 : ck header 4680 chunk591=true := by decide +kernel
private theorem q592 : ck header 4688 chunk592=true := by decide +kernel
private theorem q593 : ck header 4695 chunk593=true := by decide +kernel
private theorem q594 : ck header 4701 chunk594=true := by decide +kernel
private theorem q595 : ck header 4708 chunk595=true := by decide +kernel
private theorem q596 : ck header 4715 chunk596=true := by decide +kernel
private theorem q597 : ck header 4723 chunk597=true := by decide +kernel
private theorem q598 : ck header 4732 chunk598=true := by decide +kernel
private theorem q599 : ck header 4740 chunk599=true := by decide +kernel
private theorem q600 : ck header 4748 chunk600=true := by decide +kernel
private theorem q601 : ck header 4755 chunk601=true := by decide +kernel
private theorem q602 : ck header 4761 chunk602=true := by decide +kernel
private theorem q603 : ck header 4764 chunk603=true := by decide +kernel
private theorem q604 : ck header 4768 chunk604=true := by decide +kernel
private theorem q605 : ck header 4773 chunk605=true := by decide +kernel
private theorem q606 : ck header 4777 chunk606=true := by decide +kernel
private theorem q607 : ck header 4781 chunk607=true := by decide +kernel
private theorem q608 : ck header 4788 chunk608=true := by decide +kernel
private theorem q609 : ck header 4794 chunk609=true := by decide +kernel
private theorem q610 : ck header 4804 chunk610=true := by decide +kernel
private theorem q611 : ck header 4811 chunk611=true := by decide +kernel
private theorem q612 : ck header 4816 chunk612=true := by decide +kernel
private theorem q613 : ck header 4821 chunk613=true := by decide +kernel
private theorem q614 : ck header 4826 chunk614=true := by decide +kernel
private theorem q615 : ck header 4832 chunk615=true := by decide +kernel
private theorem q616 : ck header 4838 chunk616=true := by decide +kernel
private theorem q617 : ck header 4843 chunk617=true := by decide +kernel
private theorem q618 : ck header 4848 chunk618=true := by decide +kernel
private theorem q619 : ck header 4854 chunk619=true := by decide +kernel
private theorem q620 : ck header 4860 chunk620=true := by decide +kernel
private theorem p0 : G header 0 Row314CompFiveGraph.part0.get := (ag (a:=119) (ag (a:=90) (ag (a:=52) (ag (a:=20) (cg q0) (ag (a:=18) (cg q1) (cg q2))) (ag (a:=11) (cg q3) (ag (a:=15) (cg q4) (cg q5)))) (ag (a:=14) (ag (a:=4) (cg q6) (ag (a:=5) (cg q7) (cg q8))) (ag (a:=4) (cg q9) (ag (a:=5) (cg q10) (cg q11))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg q12) (ag (a:=6) (cg q13) (cg q14))) (ag (a:=5) (cg q15) (ag (a:=5) (cg q16) (cg q17)))) (ag (a:=16) (ag (a:=5) (cg q18) (ag (a:=5) (cg q19) (cg q20))) (ag (a:=6) (cg q21) (ag (a:=8) (cg q22) (cg q23))))))
private theorem p1 : G header 189 Row314CompFiveGraph.part1.get := (ag (a:=77) (ag (a:=36) (ag (a:=16) (ag (a:=5) (cg q24) (ag (a:=5) (cg q25) (cg q26))) (ag (a:=6) (cg q27) (ag (a:=5) (cg q28) (cg q29)))) (ag (a:=23) (ag (a:=7) (cg q30) (ag (a:=8) (cg q31) (cg q32))) (ag (a:=7) (cg q33) (ag (a:=6) (cg q34) (cg q35))))) (ag (a:=57) (ag (a:=22) (ag (a:=7) (cg q36) (ag (a:=10) (cg q37) (cg q38))) (ag (a:=7) (cg q39) (ag (a:=17) (cg q40) (cg q41)))) (ag (a:=43) (ag (a:=16) (cg q42) (ag (a:=14) (cg q43) (cg q44))) (ag (a:=10) (cg q45) (ag (a:=7) (cg q46) (cg q47))))))
private theorem p2 : G header 388 Row314CompFiveGraph.part2.get := (ag (a:=147) (ag (a:=59) (ag (a:=32) (ag (a:=5) (cg q48) (ag (a:=9) (cg q49) (cg q50))) (ag (a:=12) (cg q51) (ag (a:=6) (cg q52) (cg q53)))) (ag (a:=44) (ag (a:=17) (cg q54) (ag (a:=16) (cg q55) (cg q56))) (ag (a:=10) (cg q57) (ag (a:=15) (cg q58) (cg q59))))) (ag (a:=63) (ag (a:=39) (ag (a:=10) (cg q60) (ag (a:=12) (cg q61) (cg q62))) (ag (a:=9) (cg q63) (ag (a:=8) (cg q64) (cg q65)))) (ag (a:=31) (ag (a:=8) (cg q66) (ag (a:=12) (cg q67) (cg q68))) (ag (a:=14) (cg q69) (ag (a:=15) (cg q70) (cg q71))))))
private theorem p3 : G header 674 Row314CompFiveGraph.part3.get := (ag (a:=125) (ag (a:=75) (ag (a:=38) (ag (a:=13) (cg q72) (ag (a:=11) (cg q73) (cg q74))) (ag (a:=19) (cg q75) (ag (a:=9) (cg q76) (cg q77)))) (ag (a:=27) (ag (a:=7) (cg q78) (ag (a:=10) (cg q79) (cg q80))) (ag (a:=7) (cg q81) (ag (a:=7) (cg q82) (cg q83))))) (ag (a:=55) (ag (a:=28) (ag (a:=9) (cg q84) (ag (a:=9) (cg q85) (cg q86))) (ag (a:=10) (cg q87) (ag (a:=9) (cg q88) (cg q89)))) (ag (a:=22) (ag (a:=9) (cg q90) (ag (a:=6) (cg q91) (cg q92))) (ag (a:=9) (cg q93) (ag (a:=12) (cg q94) (cg q95))))))
private theorem p4 : G header 906 Row314CompFiveGraph.part4.get := (ag (a:=142) (ag (a:=58) (ag (a:=24) (ag (a:=5) (cg q96) (ag (a:=6) (cg q97) (cg q98))) (ag (a:=11) (cg q99) (ag (a:=13) (cg q100) (cg q101)))) (ag (a:=54) (ag (a:=19) (cg q102) (ag (a:=16) (cg q103) (cg q104))) (ag (a:=13) (cg q105) (ag (a:=7) (cg q106) (cg q107))))) (ag (a:=66) (ag (a:=32) (ag (a:=13) (cg q108) (ag (a:=7) (cg q109) (cg q110))) (ag (a:=10) (cg q111) (ag (a:=15) (cg q112) (cg q113)))) (ag (a:=31) (ag (a:=12) (cg q114) (ag (a:=11) (cg q115) (cg q116))) (ag (a:=10) (cg q117) (ag (a:=6) (cg q118) (cg q119))))))
private theorem p5 : G header 1169 Row314CompFiveGraph.part5.get := (ag (a:=159) (ag (a:=70) (ag (a:=38) (ag (a:=10) (cg q120) (ag (a:=16) (cg q121) (cg q122))) (ag (a:=9) (cg q123) (ag (a:=14) (cg q124) (cg q125)))) (ag (a:=47) (ag (a:=15) (cg q126) (ag (a:=17) (cg q127) (cg q128))) (ag (a:=13) (cg q129) (ag (a:=13) (cg q130) (cg q131))))) (ag (a:=83) (ag (a:=37) (ag (a:=12) (cg q132) (ag (a:=12) (cg q133) (cg q134))) (ag (a:=17) (cg q135) (ag (a:=16) (cg q136) (cg q137)))) (ag (a:=33) (ag (a:=9) (cg q138) (ag (a:=10) (cg q139) (cg q140))) (ag (a:=9) (cg q141) (ag (a:=9) (cg q142) (cg q143))))))
private theorem p6 : G header 1479 Row314CompFiveGraph.part6.get := (ag (a:=173) (ag (a:=78) (ag (a:=37) (ag (a:=12) (cg q144) (ag (a:=14) (cg q145) (cg q146))) (ag (a:=14) (cg q147) (ag (a:=14) (cg q148) (cg q149)))) (ag (a:=45) (ag (a:=13) (cg q150) (ag (a:=15) (cg q151) (cg q152))) (ag (a:=15) (cg q153) (ag (a:=15) (cg q154) (cg q155))))) (ag (a:=75) (ag (a:=39) (ag (a:=20) (cg q156) (ag (a:=9) (cg q157) (cg q158))) (ag (a:=13) (cg q159) (ag (a:=12) (cg q160) (cg q161)))) (ag (a:=26) (ag (a:=8) (cg q162) (ag (a:=7) (cg q163) (cg q164))) (ag (a:=9) (cg q165) (ag (a:=8) (cg q166) (cg q167))))))
private theorem p7 : G header 1776 Row314CompFiveGraph.part7.get := (ag (a:=98) (ag (a:=44) (ag (a:=22) (ag (a:=7) (cg q168) (ag (a:=7) (cg q169) (cg q170))) (ag (a:=7) (cg q171) (ag (a:=7) (cg q172) (cg q173)))) (ag (a:=19) (ag (a:=6) (cg q174) (ag (a:=7) (cg q175) (cg q176))) (ag (a:=9) (cg q177) (ag (a:=8) (cg q178) (cg q179))))) (ag (a:=96) (ag (a:=55) (ag (a:=18) (cg q180) (ag (a:=17) (cg q181) (cg q182))) (ag (a:=11) (cg q183) (ag (a:=17) (cg q184) (cg q185)))) (ag (a:=24) (ag (a:=14) (cg q186) (ag (a:=6) (cg q187) (cg q188))) (ag (a:=13) (cg q189) (ag (a:=6) (cg q190) (cg q191))))))
private theorem p8 : G header 2017 Row314CompFiveGraph.part8.get := (ag (a:=90) (ag (a:=47) (ag (a:=27) (ag (a:=4) (cg q192) (ag (a:=7) (cg q193) (cg q194))) (ag (a:=8) (cg q195) (ag (a:=5) (cg q196) (cg q197)))) (ag (a:=23) (ag (a:=7) (cg q198) (ag (a:=7) (cg q199) (cg q200))) (ag (a:=10) (cg q201) (ag (a:=5) (cg q202) (cg q203))))) (ag (a:=30) (ag (a:=14) (ag (a:=4) (cg q204) (ag (a:=5) (cg q205) (cg q206))) (ag (a:=5) (cg q207) (ag (a:=6) (cg q208) (cg q209)))) (ag (a:=13) (ag (a:=5) (cg q210) (ag (a:=4) (cg q211) (cg q212))) (ag (a:=5) (cg q213) (ag (a:=5) (cg q214) (cg q215))))))
private theorem p9 : G header 2166 Row314CompFiveGraph.part9.get := (ag (a:=67) (ag (a:=32) (ag (a:=18) (ag (a:=6) (cg q216) (ag (a:=5) (cg q217) (cg q218))) (ag (a:=5) (cg q219) (ag (a:=4) (cg q220) (cg q221)))) (ag (a:=14) (ag (a:=4) (cg q222) (ag (a:=5) (cg q223) (cg q224))) (ag (a:=5) (cg q225) (ag (a:=7) (cg q226) (cg q227))))) (ag (a:=38) (ag (a:=22) (ag (a:=10) (cg q228) (ag (a:=6) (cg q229) (cg q230))) (ag (a:=6) (cg q231) (ag (a:=5) (cg q232) (cg q233)))) (ag (a:=15) (ag (a:=5) (cg q234) (ag (a:=5) (cg q235) (cg q236))) (ag (a:=7) (cg q237) (ag (a:=8) (cg q238) (cg q239))))))
private theorem p10 : G header 2307 Row314CompFiveGraph.part10.get := (ag (a:=95) (ag (a:=53) (ag (a:=31) (ag (a:=10) (cg q240) (ag (a:=12) (cg q241) (cg q242))) (ag (a:=9) (cg q243) (ag (a:=6) (cg q244) (cg q245)))) (ag (a:=21) (ag (a:=10) (cg q246) (ag (a:=5) (cg q247) (cg q248))) (ag (a:=5) (cg q249) (ag (a:=6) (cg q250) (cg q251))))) (ag (a:=52) (ag (a:=27) (ag (a:=7) (cg q252) (ag (a:=11) (cg q253) (cg q254))) (ag (a:=6) (cg q255) (ag (a:=14) (cg q256) (cg q257)))) (ag (a:=20) (ag (a:=9) (cg q258) (ag (a:=6) (cg q259) (cg q260))) (ag (a:=7) (cg q261) (ag (a:=6) (cg q262) (cg q263))))))
private theorem p11 : G header 2498 Row314CompFiveGraph.part11.get := (ag (a:=80) (ag (a:=44) (ag (a:=25) (ag (a:=8) (cg q264) (ag (a:=12) (cg q265) (cg q266))) (ag (a:=6) (cg q267) (ag (a:=8) (cg q268) (cg q269)))) (ag (a:=18) (ag (a:=6) (cg q270) (ag (a:=5) (cg q271) (cg q272))) (ag (a:=5) (cg q273) (ag (a:=6) (cg q274) (cg q275))))) (ag (a:=41) (ag (a:=21) (ag (a:=8) (cg q276) (ag (a:=7) (cg q277) (cg q278))) (ag (a:=7) (cg q279) (ag (a:=7) (cg q280) (cg q281)))) (ag (a:=19) (ag (a:=7) (cg q282) (ag (a:=6) (cg q283) (cg q284))) (ag (a:=4) (cg q285) (ag (a:=6) (cg q286) (cg q287))))))
private theorem p12 : G header 2657 Row314CompFiveGraph.part12.get := (ag (a:=94) (ag (a:=52) (ag (a:=22) (ag (a:=8) (cg q288) (ag (a:=7) (cg q289) (cg q290))) (ag (a:=9) (cg q291) (ag (a:=9) (cg q292) (cg q293)))) (ag (a:=24) (ag (a:=10) (cg q294) (ag (a:=8) (cg q295) (cg q296))) (ag (a:=6) (cg q297) (ag (a:=6) (cg q298) (cg q299))))) (ag (a:=37) (ag (a:=21) (ag (a:=6) (cg q300) (ag (a:=9) (cg q301) (cg q302))) (ag (a:=5) (cg q303) (ag (a:=6) (cg q304) (cg q305)))) (ag (a:=17) (ag (a:=5) (cg q306) (ag (a:=5) (cg q307) (cg q308))) (ag (a:=7) (cg q309) (ag (a:=6) (cg q310) (cg q311))))))
private theorem p13 : G header 2825 Row314CompFiveGraph.part13.get := (ag (a:=95) (ag (a:=43) (ag (a:=14) (ag (a:=5) (cg q312) (ag (a:=4) (cg q313) (cg q314))) (ag (a:=8) (cg q315) (ag (a:=9) (cg q316) (cg q317)))) (ag (a:=29) (ag (a:=8) (cg q318) (ag (a:=10) (cg q319) (cg q320))) (ag (a:=8) (cg q321) (ag (a:=7) (cg q322) (cg q323))))) (ag (a:=49) (ag (a:=24) (ag (a:=7) (cg q324) (ag (a:=7) (cg q325) (cg q326))) (ag (a:=8) (cg q327) (ag (a:=9) (cg q328) (cg q329)))) (ag (a:=23) (ag (a:=9) (cg q330) (ag (a:=7) (cg q331) (cg q332))) (ag (a:=8) (cg q333) (ag (a:=8) (cg q334) (cg q335))))))
private theorem p14 : G header 3015 Row314CompFiveGraph.part14.get := (ag (a:=99) (ag (a:=40) (ag (a:=22) (ag (a:=7) (cg q336) (ag (a:=8) (cg q337) (cg q338))) (ag (a:=6) (cg q339) (ag (a:=5) (cg q340) (cg q341)))) (ag (a:=30) (ag (a:=8) (cg q342) (ag (a:=12) (cg q343) (cg q344))) (ag (a:=8) (cg q345) (ag (a:=10) (cg q346) (cg q347))))) (ag (a:=57) (ag (a:=35) (ag (a:=10) (cg q348) (ag (a:=9) (cg q349) (cg q350))) (ag (a:=6) (cg q351) (ag (a:=7) (cg q352) (cg q353)))) (ag (a:=22) (ag (a:=7) (cg q354) (ag (a:=7) (cg q355) (cg q356))) (ag (a:=8) (cg q357) (ag (a:=8) (cg q358) (cg q359))))))
private theorem p15 : G header 3218 Row314CompFiveGraph.part15.get := (ag (a:=62) (ag (a:=29) (ag (a:=16) (ag (a:=7) (cg q360) (ag (a:=4) (cg q361) (cg q362))) (ag (a:=5) (cg q363) (ag (a:=3) (cg q364) (cg q365)))) (ag (a:=17) (ag (a:=4) (cg q366) (ag (a:=8) (cg q367) (cg q368))) (ag (a:=5) (cg q369) (ag (a:=6) (cg q370) (cg q371))))) (ag (a:=44) (ag (a:=15) (ag (a:=6) (cg q372) (ag (a:=5) (cg q373) (cg q374))) (ag (a:=9) (cg q375) (ag (a:=10) (cg q376) (cg q377)))) (ag (a:=33) (ag (a:=12) (cg q378) (ag (a:=11) (cg q379) (cg q380))) (ag (a:=10) (cg q381) (ag (a:=6) (cg q382) (cg q383))))))
private theorem p16 : G header 3380 Row314CompFiveGraph.part16.get := (ag (a:=64) (ag (a:=34) (ag (a:=20) (ag (a:=8) (cg q384) (ag (a:=7) (cg q385) (cg q386))) (ag (a:=5) (cg q387) (ag (a:=5) (cg q388) (cg q389)))) (ag (a:=16) (ag (a:=5) (cg q390) (ag (a:=6) (cg q391) (cg q392))) (ag (a:=6) (cg q393) (ag (a:=4) (cg q394) (cg q395))))) (ag (a:=27) (ag (a:=12) (ag (a:=4) (cg q396) (ag (a:=4) (cg q397) (cg q398))) (ag (a:=5) (cg q399) (ag (a:=5) (cg q400) (cg q401)))) (ag (a:=17) (ag (a:=6) (cg q402) (ag (a:=6) (cg q403) (cg q404))) (ag (a:=5) (cg q405) (ag (a:=4) (cg q406) (cg q407))))))
private theorem p17 : G header 3501 Row314CompFiveGraph.part17.get := (ag (a:=69) (ag (a:=32) (ag (a:=14) (ag (a:=4) (cg q408) (ag (a:=4) (cg q409) (cg q410))) (ag (a:=5) (cg q411) (ag (a:=5) (cg q412) (cg q413)))) (ag (a:=20) (ag (a:=8) (cg q414) (ag (a:=6) (cg q415) (cg q416))) (ag (a:=7) (cg q417) (ag (a:=5) (cg q418) (cg q419))))) (ag (a:=34) (ag (a:=17) (ag (a:=7) (cg q420) (ag (a:=5) (cg q421) (cg q422))) (ag (a:=5) (cg q423) (ag (a:=6) (cg q424) (cg q425)))) (ag (a:=23) (ag (a:=7) (cg q426) (ag (a:=9) (cg q427) (cg q428))) (ag (a:=8) (cg q429) (ag (a:=11) (cg q430) (cg q431))))))
private theorem p18 : G header 3652 Row314CompFiveGraph.part18.get := (ag (a:=84) (ag (a:=42) (ag (a:=20) (ag (a:=7) (cg q432) (ag (a:=6) (cg q433) (cg q434))) (ag (a:=6) (cg q435) (ag (a:=9) (cg q436) (cg q437)))) (ag (a:=20) (ag (a:=6) (cg q438) (ag (a:=7) (cg q439) (cg q440))) (ag (a:=8) (cg q441) (ag (a:=6) (cg q442) (cg q443))))) (ag (a:=45) (ag (a:=21) (ag (a:=7) (cg q444) (ag (a:=9) (cg q445) (cg q446))) (ag (a:=6) (cg q447) (ag (a:=8) (cg q448) (cg q449)))) (ag (a:=17) (ag (a:=5) (cg q450) (ag (a:=5) (cg q451) (cg q452))) (ag (a:=6) (cg q453) (ag (a:=8) (cg q454) (cg q455))))))
private theorem p19 : G header 3820 Row314CompFiveGraph.part19.get := (ag (a:=71) (ag (a:=34) (ag (a:=18) (ag (a:=7) (cg q456) (ag (a:=6) (cg q457) (cg q458))) (ag (a:=6) (cg q459) (ag (a:=5) (cg q460) (cg q461)))) (ag (a:=19) (ag (a:=8) (cg q462) (ag (a:=5) (cg q463) (cg q464))) (ag (a:=7) (cg q465) (ag (a:=5) (cg q466) (cg q467))))) (ag (a:=36) (ag (a:=18) (ag (a:=7) (cg q468) (ag (a:=6) (cg q469) (cg q470))) (ag (a:=6) (cg q471) (ag (a:=6) (cg q472) (cg q473)))) (ag (a:=20) (ag (a:=5) (cg q474) (ag (a:=7) (cg q475) (cg q476))) (ag (a:=5) (cg q477) (ag (a:=8) (cg q478) (cg q479))))))
private theorem p20 : G header 3967 Row314CompFiveGraph.part20.get := (ag (a:=86) (ag (a:=42) (ag (a:=20) (ag (a:=6) (cg q480) (ag (a:=6) (cg q481) (cg q482))) (ag (a:=7) (cg q483) (ag (a:=8) (cg q484) (cg q485)))) (ag (a:=19) (ag (a:=5) (cg q486) (ag (a:=8) (cg q487) (cg q488))) (ag (a:=7) (cg q489) (ag (a:=8) (cg q490) (cg q491))))) (ag (a:=45) (ag (a:=25) (ag (a:=7) (cg q492) (ag (a:=8) (cg q493) (cg q494))) (ag (a:=7) (cg q495) (ag (a:=6) (cg q496) (cg q497)))) (ag (a:=18) (ag (a:=7) (cg q498) (ag (a:=6) (cg q499) (cg q500))) (ag (a:=8) (cg q501) (ag (a:=6) (cg q502) (cg q503))))))
private theorem p21 : G header 4137 Row314CompFiveGraph.part21.get := (ag (a:=86) (ag (a:=48) (ag (a:=22) (ag (a:=6) (cg q504) (ag (a:=9) (cg q505) (cg q506))) (ag (a:=8) (cg q507) (ag (a:=9) (cg q508) (cg q509)))) (ag (a:=17) (ag (a:=6) (cg q510) (ag (a:=6) (cg q511) (cg q512))) (ag (a:=7) (cg q513) (ag (a:=8) (cg q514) (cg q515))))) (ag (a:=27) (ag (a:=14) (ag (a:=6) (cg q516) (ag (a:=4) (cg q517) (cg q518))) (ag (a:=3) (cg q519) (ag (a:=5) (cg q520) (cg q521)))) (ag (a:=15) (ag (a:=6) (cg q522) (ag (a:=5) (cg q523) (cg q524))) (ag (a:=4) (cg q525) (ag (a:=5) (cg q526) (cg q527))))))
private theorem p22 : G header 4280 Row314CompFiveGraph.part22.get := (ag (a:=82) (ag (a:=48) (ag (a:=22) (ag (a:=6) (cg q528) (ag (a:=9) (cg q529) (cg q530))) (ag (a:=9) (cg q531) (ag (a:=8) (cg q532) (cg q533)))) (ag (a:=18) (ag (a:=7) (cg q534) (ag (a:=6) (cg q535) (cg q536))) (ag (a:=6) (cg q537) (ag (a:=6) (cg q538) (cg q539))))) (ag (a:=28) (ag (a:=15) (ag (a:=5) (cg q540) (ag (a:=5) (cg q541) (cg q542))) (ag (a:=4) (cg q543) (ag (a:=4) (cg q544) (cg q545)))) (ag (a:=14) (ag (a:=4) (cg q546) (ag (a:=5) (cg q547) (cg q548))) (ag (a:=5) (cg q549) (ag (a:=6) (cg q550) (cg q551))))))
private theorem p23 : G header 4422 Row314CompFiveGraph.part23.get := (ag (a:=83) (ag (a:=37) (ag (a:=18) (ag (a:=8) (cg q552) (ag (a:=5) (cg q553) (cg q554))) (ag (a:=5) (cg q555) (ag (a:=6) (cg q556) (cg q557)))) (ag (a:=23) (ag (a:=11) (cg q558) (ag (a:=7) (cg q559) (cg q560))) (ag (a:=7) (cg q561) (ag (a:=9) (cg q562) (cg q563))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg q564) (ag (a:=6) (cg q565) (cg q566))) (ag (a:=5) (cg q567) (ag (a:=5) (cg q568) (cg q569)))) (ag (a:=22) (ag (a:=9) (cg q570) (ag (a:=6) (cg q571) (cg q572))) (ag (a:=6) (cg q573) (ag (a:=7) (cg q574) (cg q575))))))
private theorem p24 : G header 4580 Row314CompFiveGraph.part24.get := (ag (a:=80) (ag (a:=36) (ag (a:=19) (ag (a:=6) (cg q576) (ag (a:=7) (cg q577) (cg q578))) (ag (a:=5) (cg q579) (ag (a:=7) (cg q580) (cg q581)))) (ag (a:=21) (ag (a:=7) (cg q582) (ag (a:=6) (cg q583) (cg q584))) (ag (a:=8) (cg q585) (ag (a:=7) (cg q586) (cg q587))))) (ag (a:=41) (ag (a:=20) (ag (a:=6) (cg q588) (ag (a:=8) (cg q589) (cg q590))) (ag (a:=8) (cg q591) (ag (a:=7) (cg q592) (cg q593)))) (ag (a:=22) (ag (a:=7) (cg q594) (ag (a:=7) (cg q595) (cg q596))) (ag (a:=9) (cg q597) (ag (a:=8) (cg q598) (cg q599))))))
private theorem p25 : G header 4748 Row314CompFiveGraph.part25.get := (ag (a:=56) (ag (a:=25) (ag (a:=13) (ag (a:=7) (cg q600) (cg q601)) (ag (a:=3) (cg q602) (ag (a:=4) (cg q603) (cg q604)))) (ag (a:=8) (ag (a:=4) (cg q605) (cg q606)) (ag (a:=7) (cg q607) (ag (a:=6) (cg q608) (cg q609))))) (ag (a:=28) (ag (a:=12) (ag (a:=7) (cg q610) (cg q611)) (ag (a:=5) (cg q612) (ag (a:=5) (cg q613) (cg q614)))) (ag (a:=16) (ag (a:=6) (cg q615) (ag (a:=5) (cg q616) (cg q617))) (ag (a:=6) (cg q618) (ag (a:=6) (cg q619) (cg q620))))))
private theorem bookOK : G header 0 Row314CompFiveGraph.book.get := (ag (a:=2825) (ag (a:=1479) (ag (a:=674) (ag (a:=189) p0 (ag (a:=199) p1 p2)) (ag (a:=232) p3 (ag (a:=263) p4 p5))) (ag (a:=687) (ag (a:=297) p6 (ag (a:=241) p7 p8)) (ag (a:=332) (ag (a:=141) p9 p10) (ag (a:=159) p11 p12)))) (ag (a:=995) (ag (a:=555) (ag (a:=190) p13 (ag (a:=203) p14 p15)) (ag (a:=121) p16 (ag (a:=151) p17 p18))) (ag (a:=460) (ag (a:=147) p19 (ag (a:=170) p20 p21)) (ag (a:=300) (ag (a:=142) p22 p23) (ag (a:=168) p24 p25)))))



private def srcStart (r : Ray) := r.claimStart+r.claimStep*r.start
private def srcStep (r : Ray) := r.claimStep*r.step
private def claimOf (r : Ray) : Claim := ⟨⟨r.claimStart,r.claimStep⟩,r.claimFee⟩

private theorem addresses : states.all (fun r => decide (Matches header r.index (claimOf r)) &&
    decide ((srcStart r,srcStep r)∈sourceRays))=true := by decide +kernel

/-- A selected physical source at companion five lies on one of the listed progressions. -/
theorem source_candidates {h w : ℕ} (five : h%8=7)
    (hit : Row314CostedPointed.terminal h (17809373526418+79164837199872*w)) :
    ∃ p∈sourceRays, ∃ k : ℕ, Row314CommonRank.parent h=p.1+p.2*k := by
  obtain ⟨z,picked,used,_⟩ := hit
  obtain ⟨found,chosen,hw,physical,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  have same : z=found := Option.some.inj (picked.symm.trans chosen)
  subst found
  obtain ⟨r,rmem,ri,k,hu⟩ := walk bookOK used w rfl
  obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp addresses r rmem)
  have idx : header z.index=some (claimOf r) := by simpa only [ri] using matched (of_decide_eq_true valid)
  have eq : z.claim=claimOf r := Option.some.inj (hw.symm.trans idx)
  have source : srcStart r+srcStep r*k = 2098+2304*(h/8) := by
    rw [eq,hu] at physical
    simpa only [value,claimOf,srcStart,srcStep,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using physical
  have parentEq : Row314CommonRank.parent h=2098+2304*(h/8) := by unfold Row314CommonRank.parent; omega
  exact ⟨(srcStart r,srcStep r),of_decide_eq_true rest,k,parentEq.trans source.symm⟩

#print axioms source_candidates
end CollatzConjecture.Row314RunFiveOrigins
