/- H2 forest assembly data + checker (standalone, no imports).
   Payload: kelvinleung n-1c7b7ea2eb 69-leaf odd-t h=2 forest,
   sha256 d566f7efb19f78d2ed96b37dccfd792a18ec6eca824d83dcf71baed9a2c6117b,
   audit n-05c983c199.  This file formalizes: the 172 helper affine
   forms with arithmetic certificates (residue 2098 mod 2304,
   Raised-avoidance residue, price coefficients vs 2^30*B, positivity,
   mod 9), the 82 distinct receipt references (census only; the
   catalogue Floor LowDonors discharge is the ledger bridge's job),
   the 69 leaf cylinders with dyadic partition of z-space, a
   computable contact checker, and its soundness to an abstract
   EqvGen path predicate mirroring Row314FundedBasin.Path.
   No callback is discharged by this file alone. -/
namespace H2Forest

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- Affine form `c + s * z`. -/
abbrev Form := Nat × Nat

def eval (f : Form) (z : Nat) : Nat := f.1 + f.2 * z

def fstep (p : Bool) (c s : Nat) : Form :=
  if p then ((3 * c + 1) / 2, 3 * (s / 2)) else (c / 2, s / 2)

theorem step_form {p : Bool} {c s z : Nat} (hs : s % 2 = 0)
    (hp : (c % 2 == 1) = p) :
    T (c + s * z) = (fstep p c s).1 + (fstep p c s).2 * z := by
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have hs2 : 2 * s' / 2 = s' := Nat.mul_div_cancel_left s' (by omega)
  cases p <;> simp only [fstep, Bool.false_eq_true, ite_false, ite_true] <;>
    simp only [hs2, Nat.mul_assoc] <;> simp at hp <;> unfold T <;> split <;> omega

/-- Run an affine form through shortcut steps while the slope is even,
    reading the parity word off the constant.  Fuel bounds the run;
    soundness below is unconditional in the fuel. -/
def runFull : Nat -> Form -> Form
  | 0, f => f
  | n + 1, f => if f.2 % 2 = 0 then runFull n (fstep (f.1 % 2 == 1) f.1 f.2) else f

theorem iter_runFull : ∀ (fuel : Nat) (f : Form) (z : Nat),
    ∃ n, iter n (eval f z) = eval (runFull fuel f) z
  | 0, f, z => ⟨0, rfl⟩
  | fuel + 1, f, z => by
      by_cases hs : f.2 % 2 = 0
      · obtain ⟨n, hn⟩ := iter_runFull fuel (fstep (f.1 % 2 == 1) f.1 f.2) z
        refine ⟨n + 1, ?_⟩
        show iter n (T (eval f z)) = _
        rw [show runFull (fuel + 1) f = runFull fuel (fstep (f.1 % 2 == 1) f.1 f.2) from by
          simp [runFull, hs]]
        rw [← hn]
        congr 1
        exact step_form hs rfl
      · exact ⟨0, by simp [runFull, hs, iter]⟩

/-- Abstract mirror of `Row314FundedBasin.Path old (old B)` edges:
    shortcut step, or comparison `c -> 9c-1` paid by `V c < budget`. -/
def EdgeAbs (V : Nat -> Nat) (budget : Nat) (x y : Nat) : Prop :=
  y = T x ∨ (0 < x ∧ x % 9 = 1 ∧ V x < budget ∧ y = 9 * x - 1)

inductive PathAbs (V : Nat -> Nat) (budget : Nat) : Nat -> Nat -> Prop where
  | rel {x y : Nat} (h : EdgeAbs V budget x y) : PathAbs V budget x y
  | refl (x : Nat) : PathAbs V budget x x
  | symm {x y : Nat} (h : PathAbs V budget x y) : PathAbs V budget y x
  | trans {x y z : Nat} (h1 : PathAbs V budget x y)
      (h2 : PathAbs V budget y z) : PathAbs V budget x z

theorem pathAbs_refl {V : Nat -> Nat} {budget x : Nat} : PathAbs V budget x x :=
  PathAbs.refl x

theorem pathAbs_symm {V : Nat -> Nat} {budget x y : Nat}
    (h : PathAbs V budget x y) : PathAbs V budget y x :=
  PathAbs.symm h

theorem pathAbs_trans {V : Nat -> Nat} {budget x y z : Nat}
    (h1 : PathAbs V budget x y) (h2 : PathAbs V budget y z) :
    PathAbs V budget x z :=
  PathAbs.trans h1 h2

theorem pathAbs_step {V : Nat -> Nat} {budget x : Nat} :
    PathAbs V budget x (T x) :=
  PathAbs.rel (Or.inl rfl)

theorem pathAbs_iter {V : Nat -> Nat} {budget : Nat} :
    ∀ (n : Nat) (x : Nat), PathAbs V budget x (iter n x)
  | 0, x => pathAbs_refl
  | n + 1, x => pathAbs_trans pathAbs_step (pathAbs_iter n (T x))

theorem pathAbs_compare {V : Nat -> Nat} {budget c : Nat}
    (pos : 0 < c) (one : c % 9 = 1) (fit : V c < budget) :
    PathAbs V budget c (9 * c - 1) :=
  PathAbs.rel (Or.inr ⟨pos, one, fit, rfl⟩)

/-- The odd-t h=2 chart parent form. -/
def Bform : Form := (247744033201614610, 692533995824480256)

def B (z : Nat) : Nat := eval Bform z

theorem B_eq (z : Nat) : B z = 247744033201614610 + 692533995824480256 * z := rfl

def sub (f : Form) (r p : Nat) : Form := (f.1 + f.2 * r, f.2 * p)

def up (f : Form) : Form := (9 * f.1 - 1, 9 * f.2)

theorem eval_sub (f : Form) (r p w : Nat) :
    eval (sub f r p) w = eval f (r + p * w) := by
  simp only [eval, sub, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem eval_up {f : Form} (pos : 0 < f.1) (w : Nat) :
    eval (up f) w = 9 * eval f w - 1 := by
  show (9 * f.1 - 1) + (9 * f.2) * w = 9 * (f.1 + f.2 * w) - 1
  rw [Nat.mul_assoc]
  omega

/-- 172 helper affine forms (121 Interior, 50 Called, 1 Direct). -/
def helpers : List Form := [
    (712698072313896313138, 1992248359960631574528),
    (205257044826403816752946, 573767527668661893464064),
    (1202677997029710139954, 3361919107433565782016),
    (1069047108470863466290, 2988372539940947361792),
    (91225353256180250480434, 255007790074960841539584),
    (389667671037625995866674, 1089261790808475313373184),
    (35030535650373258566908210, 97922991388784963151200256),
    (23353690433581756063208242, 65281994259189975434133504),
    (46707380867163523658846770, 130563988518379950868267008),
    (62276507822884696879829554, 174085318024506601157689344),
    (52545803475558971883688498, 146884487083177444726800384),
    (3117341368301008731279922, 8714094326467802506985472),
    (105091606951118779977393202, 293768974166354889453600768),
    (15569126955721300813170994, 43521329506126650289422336),
    (48708458879703665381938, 136157723851059414171648),
    (88671043365007206082449970, 247867571952861937976475648),
    (186829523468657157645176626, 522255954073519803473068032),
    (56112144629418622444621618, 156853697876420445125738496),
    (236456115640017196933877554, 660980191874298501270601728),
    (243267608683144061309746, 680020773533228910772224),
    (136838029884268626088498, 382511685112441262309376),
    (1094704239074149397615410, 3060093480899530098475008),
    (475132048209266231602, 1328165573307087716352),
    (186829523468655509082378034, 522255954073519803473068032),
    (243267608683145183454514, 680020773533228910772224),
    (1385485052578225504162354, 3872930811763467780882432),
    (923656701718814632842034, 2581953874508978520588288),
    (729802826049433682803762, 2040062320599686732316672),
    (31138253911442510492504626, 87042659012253300578844672),
    (46707380867163894702133042, 130563988518379950868267008),
    (3694626806875254216836146, 10327815498035914082353152),
    (19973512419358235706597682, 55833176636675051023761408),
    (53262699784955295217594930, 148888471031133469396697088),
    (19704676303334689355895346, 55081682656191541772550144),
    (39409352606669422868729650, 110163365312383083545100288),
    (46707380867163755699439922, 130563988518379950868267008),
    (52545803475559225233210418, 146884487083177444726800384),
    (32472305919802164941362, 90771815900706276114432),
    (6568225434444889655363890, 18360560885397180590850048),
    (210183213902237525317816882, 587537948332709778907201536),
    (23353690433581947519650098, 65281994259189975434133504),
    (31138253911442583169781554, 87042659012253300578844672),
    (15569126955721251899967538, 43521329506126650289422336),
    (70061071300745633949585970, 195845982777569926302400512),
    (8757633912593204232114994, 24480747847196240787800064),
    (3284112717222451760694322, 9180280442698590295425024),
    (1558670684150504407320370, 4357047163233901253492736),
    (15569126955721173740520754, 43521329506126650289422336),
    (1094704239074145052280626, 3060093480899530098475008),
    (93414761734327069148596018, 261127977036759901736534016),
    (19704676303334616878322226, 55081682656191541772550144),
    (29557014455001915805254706, 82622523984287312658825216),
    (26272901737779497867206450, 73442243541588722363400192),
    (6568225434444978639901234, 18360560885397180590850048),
    (4156455157734713062608946, 11618792435290403342647296),
    (62276507822884693756699954, 174085318024506601157689344),
    (11676845216790884138127922, 32640997129594987717066752),
    (31138253911442357081641522, 87042659012253300578844672),
    (23353690433581763109407026, 65281994259189975434133504),
    (31138253911442348625924658, 87042659012253300578844672),
    (2919211304197720305291058, 8160249282398746929266688),
    (273676059768536276177458, 765023370224882524618752),
    (6568225434444870015125554, 18360560885397180590850048),
    (18704048209805974542013234, 52284565958806815041912832),
    (13136450868889465536303922, 36721121770794361181700096),
    (1039113789433639340262706, 2904698108822600835661824),
    (45612676628088420971314, 127503895037480420769792),
    (91225353256178644472626, 255007790074960841539584),
    (38485695904950565195570, 107581411437874105024512),
    (923656701718813766109490, 2581953874508978520588288),
    (923656701718814671993906, 2581953874508978520588288),
    (59114028910002597538861618, 165245047968574625317650432),
    (121633804341569125319986, 340010386766614455386112),
    (105091606951118745743706418, 293768974166354889453600768),
    (153942783619800545173810, 430325645751496420098048),
    (136838029884267500554546, 382511685112441262309376),
    (17515267825186539851535154, 48961495694392481575600128),
    (729802826049426730241842, 2040062320599686732316672),
    (5838422608395420746957362, 16320498564797493858533376),
    (31138253911442357118650674, 87042659012253300578844672),
    (62276507822883389677963570, 174085318024506601157689344),
    (1459605652098877953920818, 4080124641199373464633344),
    (2919211304197732276766770, 8160249282398746929266688),
    (8757633912593241805555762, 24480747847196240787800064),
    (9852338151667344698412850, 27540841328095770886275072),
    (93414761734327415085468466, 261127977036759901736534016),
    (105091606951115720188119346, 293768974166354889453600768),
    (210183213902236939109781298, 587537948332709778907201536),
    (35030535650371908004008754, 97922991388784963151200256),
    (1946140869465132868866610, 5440166188265831286177792),
    (35030535650372390957579314, 97922991388784963151200256),
    (46707380867163711186652978, 130563988518379950868267008),
    (29557014455002033847833138, 82622523984287312658825216),
    (5838422608395410454401842, 16320498564797493858533376),
    (615771134479203581214514, 1721302583005985680392192),
    (177342086730013729597723186, 495735143905723875952951296),
    (39409352606668395705361714, 110163365312383083545100288),
    (210183213902231456686688050, 587537948332709778907201536),
    (35030535650372781185222962, 97922991388784963151200256),
    (46707380867163716018210098, 130563988518379950868267008),
    (8757633912593197021309234, 24480747847196240787800064),
    (3657259354130536909618, 10223359979859933659136),
    (205257044826403055112754, 573767527668661893464064),
    (22167760841251530008728114, 61966892988215484494118912),
    (1094704239074149643046706, 3060093480899530098475008),
    (1385485052578220664128818, 3872930811763467780882432),
    (224448578517672078421054258, 627414791505681780502953984),
    (29557014455002084416589618, 82622523984287312658825216),
    (3117341368301012189613874, 8714094326467802506985472),
    (99754923785632400037629746, 278851018446969680223535104),
    (93414761734327917362956594, 261127977036759901736534016),
    (93414761734327422319104562, 261127977036759901736534016),
    (249106031291539768249354546, 696341272098026404630757376),
    (249106031291540729008716850, 696341272098026404630757376),
    (93414761734325088239260210, 261127977036759901736534016),
    (3117341368300984104554290, 8714094326467802506985472),
    (60816902170786081016626, 170005193383307227693056),
    (1231542268958418285986866, 3442605166011971360784384),
    (177342086730012241033015858, 495735143905723875952951296),
    (121633804341573663363634, 340010386766614455386112),
    (1642056358611213616202290, 4590140221349295147712512),
    (26272901737779416408876338, 73442243541588722363400192),
    (140122142601490210050148402, 391691965555139852604801024),
    (186829523468653460864633650, 522255954073519803473068032),
    (140122142601490212038562610, 391691965555139852604801024),
    (62276507822884551924683314, 174085318024506601157689344),
    (140122142601489865044306226, 391691965555139852604801024),
    (31138253911442295467509042, 87042659012253300578844672),
    (23353690433581703111168818, 65281994259189975434133504),
    (4926169075833628649717554, 13770420664047885443137536),
    (70061071300745109686945074, 195845982777569926302400512),
    (16625820630938538370795570, 46475169741161613370589184),
    (210183213902235317167755826, 587537948332709778907201536),
    (11083880420625690768512818, 30983446494107742247059456),
    (4378816956296569300438834, 12240373923598120393900032),
    (9852338151667281456603442, 27540841328095770886275072),
    (140122142601490217813771314, 391691965555139852604801024),
    (140122142601490219670124850, 391691965555139852604801024),
    (19704676303334562115428658, 55081682656191541772550144),
    (12469365473203902508719922, 34856377305871210027941888),
    (124553015645769081895907890, 348170636049013202315378688),
    (186829523468653624665476914, 522255954073519803473068032),
    (88671043365005530477006642, 247867571952861937976475648),
    (149632385678446830967099954, 418276527670454520335302656),
    (184939929808871358407986, 516973857746991213182976),
    (14778507227500921440079666, 41311261992143656329412608),
    (15569126955721135280973106, 43521329506126650289422336),
    (70061071300745109695140402, 195845982777569926302400512),
    (23672311015535533805275954, 66172653791614875287420928),
    (140122142601492863743414066, 391691965555139852604801024),
    (121633804341573624580402, 340010386766614455386112),
    (23353690433582146311686962, 65281994259189975434133504),
    (186829523468657171234721586, 522255954073519803473068032),
    (39409352606669123661373234, 110163365312383083545100288),
    (1946140869465141908569138, 5440166188265831286177792),
    (140122142601491119643691058, 391691965555139852604801024),
    (7784563477860658998904114, 21760664753063325144711168),
    (547352119537077585332530, 1530046740449765049237504),
    (124553015645769887490980146, 348170636049013202315378688),
    (62276507822885204818625842, 174085318024506601157689344),
    (62276507822884542856791346, 174085318024506601157689344),
    (78818705213338243528692274, 220326730624766167090200576),
    (52545803475558829134055474, 146884487083177444726800384),
    (210183213902235316618998322, 587537948332709778907201536),
    (93414761734326795086107186, 261127977036759901736534016),
    (46707380867160023859781426, 130563988518379950868267008),
    (210183213902236728970482226, 587537948332709778907201536),
    (973070434732581164666674, 2720083094132915643088896),
    (62276507822885203232464690, 174085318024506601157689344),
    (14778507227501078496299314, 41311261992143656329412608),
    (62276507822884250934017074, 174085318024506601157689344),
    (70061071300744782378788146, 195845982777569926302400512)]

/-- 82 distinct receipt references, `tag:gate[:index[:foot[:index]]]`
    with tag I=Interior, P=Called/Paired, R=Direct.  Census data for
    the bridge's receipt lemmas; no catalogue claim is made here. -/
def receiptRefs : List String := [
    "I:b124416_106674:4",
    "I:b41472_40420:0",
    "I:b41472_12772:0",
    "P:book729_114:0:b81_73:0",
    "P:book729_357:0:b81_73:0",
    "I:b41472_40420:1",
    "P:book729_90:0:b81_28:0",
    "P:book729_656:0:b729_435:0",
    "I:b41472_23140:0",
    "I:b41472_33508:0",
    "I:b41472_28338:2",
    "I:b41472_31204:0",
    "P:book729_357:0:b81_28:0",
    "I:b41472_37042:0",
    "I:b13824_178:5",
    "I:b41472_10468:5",
    "I:b41472_10468:0",
    "I:b41472_28338:0",
    "I:b124416_113842:3",
    "P:book729_220:0:b81_64:0",
    "I:b41472_10468:12",
    "I:b41472_40420:6",
    "I:b4608_2738:1",
    "P:book729_220:3:b81_64:0",
    "P:book729_220:0:b81_28:0",
    "I:b13824_178:2",
    "I:b41472_2404:0",
    "I:b41472_100:0",
    "I:b41472_22194:0",
    "P:book729_413:0:b243_205:18",
    "I:b13824_11442:12",
    "I:b41472_19684:0",
    "P:book729_76:0:b243_157:1",
    "I:b124416_60594:10",
    "P:book729_67:0:b81_64:0",
    "I:b124416_20146:1",
    "I:b124416_77490:1",
    "I:b13824_12978:5",
    "P:book729_170:0:b729_386:9",
    "P:book729_87:0:b81_73:0",
    "I:b41472_35506:4",
    "I:b41472_35506:9",
    "P:book729_170:0:b243_22:0",
    "I:b124416_23730:0",
    "P:book729_220:0:b243_23:0",
    "P:book729_76:0:b81_64:0",
    "P:book729_656:0:b243_27:0",
    "I:b124416_44722:7",
    "P:book729_220:3:b729_507:8",
    "I:b41472_17586:8",
    "I:b124416_6322:19",
    "R:0",
    "P:book729_656:0:b81_28:0",
    "P:book729_212:0:b243_206:0",
    "P:book729_656:0:b243_184:13",
    "I:b41472_29874:0",
    "I:b41472_1714:9",
    "I:b41472_28338:4",
    "P:book729_212:0:b243_22:0",
    "P:book729_170:0:b81_28:0",
    "P:book729_600:0:b81_73:0",
    "I:b124416_113842:2",
    "P:book729_600:0:b81_28:0",
    "I:b124416_31410:10",
    "I:b41472_13490:3",
    "P:book729_413:0:b81_28:0",
    "I:b41472_29874:9",
    "I:b41472_17074:4",
    "I:b4608_1202:2",
    "P:book729_90:0:b729_504:0",
    "I:b41472_26596:5",
    "I:b41472_3762:0",
    "I:b124416_75954:1",
    "I:b124416_20658:11",
    "P:book729_357:0:b243_22:0",
    "I:b124416_33970:3",
    "I:b41472_18610:0",
    "P:book729_90:0:b729_491:12",
    "I:b124416_37554:0",
    "P:book729_67:0:b729_153:15",
    "I:b41472_34660:14",
    "P:book729_220:0:b729_565:0"]

/-- Receipt reference index per helper, in `helpers` order. -/
def helperReceiptIdx : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 2, 9, 2, 10, 11, 9, 2, 12, 13, 4, 14, 2, 15, 16, 3, 17, 2, 18, 19, 2, 13, 20, 21, 22, 2, 3, 23, 24, 2, 25, 26, 27, 13, 28, 2, 29, 30, 31, 32, 1, 31, 2, 33, 34, 9, 35, 36, 2, 2, 37, 2, 13, 9, 28, 38, 39, 40, 41, 42, 13, 43, 44, 8, 45, 43, 21, 11, 46, 13, 47, 37, 48, 13, 28, 28, 4, 49, 50, 51, 52, 26, 19, 53, 2, 54, 55, 8, 17, 31, 43, 45, 56, 57, 8, 2, 58, 45, 59, 60, 60, 13, 11, 8, 61, 19, 2, 62, 63, 30, 22, 8, 47, 17, 28, 49, 39, 2, 64, 45, 65, 66, 45, 28, 26, 67, 13, 68, 30, 69, 70, 71, 72, 3, 3, 26, 73, 74, 17, 2, 63, 13, 43, 49, 4, 75, 24, 28, 45, 76, 77, 45, 45, 9, 28, 78, 2, 79, 9, 13, 80, 16, 81, 17]

set_option maxRecDepth 100000 in
theorem receipt_census :
    helpers.length = 172 ∧ receiptRefs.length = 82 ∧
    helperReceiptIdx.length = 172 ∧
    (helperReceiptIdx.all fun i => decide (i < 82)) = true := by decide +kernel

/-- Arithmetic certificate for one helper form. -/
def helperCert (f : Form) : Bool :=
  (f.1 % 2304 == 2098) && (f.2 % 9437184 == 0) &&
  (f.1 % 9437184 != 6010930) && decide (f.1 < 2 ^ 30 * Bform.1) &&
  decide (f.2 ≤ 2 ^ 30 * Bform.2) && decide (0 < f.1) &&
  (f.1 % 9 == 1) && (f.2 % 9 == 0)

theorem helpers_cert : helpers.all helperCert = true := by decide +kernel

structure HelperOK (f : Form) : Prop where
  res2304 : f.1 % 2304 = 2098
  slope9437184 : f.2 % 9437184 = 0
  notRaisedRes : f.1 % 9437184 ≠ 6010930
  priceConst : f.1 < 2 ^ 30 * Bform.1
  priceSlope : f.2 ≤ 2 ^ 30 * Bform.2
  pos : 0 < f.1
  res9 : f.1 % 9 = 1
  slope9 : f.2 % 9 = 0

theorem helperOK_of_mem {f : Form} (hf : f ∈ helpers) : HelperOK f := by
  have h := List.all_eq_true.mp helpers_cert f hf
  simp only [helperCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem eval_mod_of_dvd {f : Form} {m : Nat} (hm : m ∣ f.2) (z : Nat) :
    eval f z % m = f.1 % m := by
  obtain ⟨q, hq⟩ := hm
  unfold eval
  rw [hq, Nat.mul_assoc]
  exact Nat.add_mul_mod_self_left f.1 m (q * z)

theorem eval_res2304 {f : Form} (ok : HelperOK f) (z : Nat) :
    eval f z % 2304 = 2098 := by
  have hdvd : 2304 ∣ f.2 := by
    have h : 9437184 ∣ f.2 := Nat.dvd_of_mod_eq_zero ok.slope9437184
    obtain ⟨q, hq⟩ := h
    exact ⟨4096 * q, by rw [hq]; omega⟩
  rw [eval_mod_of_dvd hdvd z, ok.res2304]

theorem eval_notRaisedRes {f : Form} (ok : HelperOK f) (z : Nat) :
    eval f z % 9437184 ≠ 6010930 := by
  rw [eval_mod_of_dvd (Nat.dvd_of_mod_eq_zero ok.slope9437184) z]
  exact ok.notRaisedRes

theorem eval_pos {f : Form} (ok : HelperOK f) (z : Nat) : 0 < eval f z := by
  unfold eval
  have h := ok.pos
  omega

theorem eval_res9 {f : Form} (ok : HelperOK f) (z : Nat) :
    eval f z % 9 = 1 := by
  rw [eval_mod_of_dvd (Nat.dvd_of_mod_eq_zero ok.slope9) z, ok.res9]

/-- Price coefficients give `eval f z < 2^30 * B z` on the whole chart. -/
theorem eval_price {f : Form} (ok : HelperOK f) (z : Nat) :
    eval f z < 2 ^ 30 * B z := by
  have h1 : f.2 * z ≤ (2 ^ 30 * Bform.2) * z :=
    Nat.mul_le_mul_right z ok.priceSlope
  have h2 : 2 ^ 30 * B z = 2 ^ 30 * Bform.1 + (2 ^ 30 * Bform.2) * z := by
    unfold B eval
    rw [Nat.mul_add, Nat.mul_assoc]
  have h3 := ok.priceConst
  unfold eval
  omega

/-- 69 leaves `(r, p, signed helper path)`: cylinder `z = r mod p`. -/
def leaves : List (Nat × Nat × List Int) := [
    (0, 8, [1, -76]),
    (4, 64, [1, -121, 131, -142, -134, -70, 101, 104, -167, 103, 85, -22]),
    (36, 512, [1, -121, 132, -134, 85, -22]),
    (292, 512, [1, -121, 132, 146, 154, -133, 78]),
    (164, 256, [1, -53, 58, -89, -73, 98, -72, 87, -81, -70, 101, 104, -167, 103, 85, -22]),
    (100, 256, [1, -121, 131, 139, 141, 155, -137, 85, -22]),
    (228, 256, [1, -22]),
    (20, 64, [1, -121, 131, -148, -134, 44, -76]),
    (52, 128, [1, 85, -22]),
    (116, 256, [3, 170, 40, 30, 44, -76]),
    (244, 512, [1, -8, 130, -95, -76]),
    (500, 512, [2, 6, -19, 85, -22]),
    (12, 64, [1, 126, 146, -133, -134, 44, -76]),
    (44, 256, [1, -121, 132, 146, -140, -139, -134, -70, 106, 103, 86, -31, -22]),
    (172, 256, [1, -129, -140, -139, -134, -70, 106, 103, 86, -31, -22]),
    (108, 1024, [1, -8, 68, 128, 122, 143, -161, -134, -70, 101, 104, -167, -22]),
    (620, 1024, [3, -169, -14, -47, 24, -26, -168, 41, 30, 124, 79, 77, -96, 82, -76]),
    (364, 512, [1, -8, 68, 128, 122, -134, -70, 101, 104, -167, -22]),
    (236, 512, [1, -121, -136, -161, -134, -70, 101, 104, -167, 103, 86, -31, -22]),
    (492, 1024, [1, -53, -35, -27, 100, 104, -167, 103, 86, -31, -22]),
    (1004, 1024, [1, -121, 132, -165, -134, 27, 35, 86, -31, -22]),
    (28, 64, [1, -129, -134, 44, -70, 101, 104, -167, 103, 85, 69, 117, -23]),
    (60, 128, [3, 12, -13, 168, 25, -76]),
    (124, 256, [1, -121, 138, -134, 44, -70, 101, 104, -167, 103, -92, -112, -22]),
    (252, 512, [1, -21]),
    (508, 512, [3, -169, -14, -47, 24, 42, -76]),
    (2, 8, [1, -53, 57, 51, 52, 48, -59, -76]),
    (6, 16, [1, -76]),
    (14, 32, [1, -8, 60, -63, -56, 10, -62, -76]),
    (30, 256, [1, -8, 68, 50, 116, 11, -59, -76]),
    (158, 256, [1, -8, 68, 49, -9, -59, -76]),
    (94, 256, [1, -121, 145, 148, 149, -144, -134, 44, 113, 156, -86, -76]),
    (222, 256, [1, -121, 78]),
    (62, 64, [1, -8, 10, -62, -76]),
    (1, 256, [5, 15, -120, 111, 110, -157, -45, -43, -28, 27, 35, 93, 159, -64, -22]),
    (129, 512, [1, -121, 131, -148, 139, 142, -147, -135, 111, 110, 109, 158, 84, -71, -88, -46, -69, -99, 32, -23]),
    (385, 512, [1, -8, 61, 50, 80, 44, -37, -36, -28, 27, 35, 86, -31, -22]),
    (65, 256, [1, -53, 58, 59, 90, -172, 171, 75, -76]),
    (193, 256, [1, 39, -20]),
    (33, 1024, [5, 150, -15, 18, -120, 81, 89, -76]),
    (545, 1024, [1, -123, -162, -146, 127, -94, -76]),
    (289, 512, [5, 150, 153, -55, 44, -119, 104, -167, 103, -69, -99, 33, -23]),
    (161, 1024, [5, 150, 152, -54, -15, 18, -120, 111, 110, -70, -69, -99, 33, -23]),
    (673, 1024, [5, 150, -15, 18, -120, 111, 110, -70, -69, -99, 33, -23]),
    (417, 512, [1, 70, 100, -105, 103, -69, -99, 33, -23]),
    (97, 128, [1, 39, -20]),
    (17, 64, [1, 39, -20]),
    (49, 128, [5, 17, 16, -15, 18, -120, -76]),
    (113, 128, [1, -99, 33, -23]),
    (9, 1024, [1, -121, -164, -163, -125, 122, -147, -135, -76]),
    (521, 1024, [3, 47, 160, 38, 114, -74, 44, 29, 86, -34, -23]),
    (265, 1024, [1, 127, -94, -76]),
    (777, 1024, [1, 44, -83, 102, -118, 39, -20]),
    (137, 256, [1, -8, -59, 127, -94, -76]),
    (73, 128, [1, -8, 127, -94, -76]),
    (41, 128, [1, -53, 58, 91, 75, -76]),
    (105, 2048, [4, -7, -76]),
    (1129, 2048, [1, -107, -108, 93, 159, -64, -22]),
    (617, 1024, [1, -53, -103, 39, -20]),
    (361, 512, [5, 15, 151, 67, 97, 66, 65, -115, -76]),
    (233, 256, [1, 127, -94, -76]),
    (25, 32, [1, 39, -20]),
    (5, 16, [1, 39, -20]),
    (13, 64, [1, -70, 101, 104, -167, 103, -69, -23]),
    (45, 256, [1, 166, -76]),
    (173, 256, [1, -76]),
    (109, 128, [3, 47, 168, -70, 101, 104, -167, 103, -69, -23]),
    (29, 32, [1, -69, -23]),
    (3, 4, [1, -76])]

def helperAt (j : Int) : Form := helpers.getD (j.natAbs - 1) (0, 0)

set_option maxRecDepth 100000 in
theorem leaves_shape :
    leaves.length = 69 ∧
    (leaves.all fun leaf => decide (leaf.2.1 ∣ 2048 ∧ leaf.1 < leaf.2.1)) = true ∧
    (leaves.all fun leaf => leaf.2.2.all fun j =>
      decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 172)) = true := by decide +kernel

/-- Dyadic partition: every residue mod 2048 lies in a leaf cylinder. -/
theorem cover_check :
    (List.range 2048).all (fun u => leaves.any fun leaf => u % leaf.2.1 == leaf.1)
      = true := by decide +kernel

theorem cover (z : Nat) :
    ∃ r p path, (r, p, path) ∈ leaves ∧ z % p = r ∧ p ∣ 2048 ∧ r < p := by
  have hu : z % 2048 ∈ List.range 2048 :=
    List.mem_range.mpr (Nat.mod_lt z (by decide))
  have h := List.all_eq_true.mp cover_check (z % 2048) hu
  obtain ⟨leaf, hleaf, hmod⟩ := List.any_eq_true.mp h
  obtain ⟨r, p, path⟩ := leaf
  have hshape := List.all_eq_true.mp leaves_shape.2.1 (r, p, path) hleaf
  simp only [decide_eq_true_eq] at hshape
  refine ⟨r, p, path, hleaf, ?_, hshape.1, hshape.2⟩
  have h1 : z % 2048 % p = r := by
    simpa using hmod
  rwa [Nat.mod_mod_of_dvd z hshape.1] at h1

/-- Contact checker for one leaf path.  `cur` is the current endpoint
    form; each hop compares the helper form and its `up` form, run
    through shortcut steps, against `cur`. -/
def chainCheck : Form -> Nat -> Nat -> List Int -> Bool
  | cur, r, p, [] => runFull 128 (up (sub Bform r p)) == cur
  | cur, r, p, j :: js =>
      if j < 0 then
        (runFull 128 (up (sub (helperAt j) r p)) == cur) &&
          chainCheck (runFull 128 (sub (helperAt j) r p)) r p js
      else
        (runFull 128 (sub (helperAt j) r p) == cur) &&
          chainCheck (runFull 128 (up (sub (helperAt j) r p))) r p js

def leafCheck (leaf : Nat × Nat × List Int) : Bool :=
  chainCheck (runFull 128 (sub Bform leaf.1 leaf.2.1)) leaf.1 leaf.2.1 leaf.2.2

theorem chain_sound {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z) :
    ∀ (path : List Int) (cur : Form) (r p w : Nat),
      chainCheck cur r p path = true ->
      (∀ j ∈ path, helperAt j ∈ helpers) ->
      PathAbs V (W (r + p * w)) (eval cur w) (9 * B (r + p * w) - 1)
  | [], cur, r, p, w, hcheck, _ => by
      have hform : runFull 128 (up (sub Bform r p)) = cur := by
        simpa [chainCheck] using hcheck
      obtain ⟨n, hn⟩ := iter_runFull 128 (up (sub Bform r p)) w
      have hpos : 0 < (sub Bform r p).1 := by
        unfold sub Bform; omega
      have hval : eval (up (sub Bform r p)) w = 9 * B (r + p * w) - 1 := by
        rw [eval_up hpos, eval_sub]
        rfl
      have hcur : eval cur w = iter n (9 * B (r + p * w) - 1) := by
        rw [← hform, ← hn, hval]
      rw [hcur]
      exact pathAbs_symm (pathAbs_iter n _)
  | j :: js, cur, r, p, w, hcheck, hmem => by
      have hf : helperAt j ∈ helpers := hmem j (List.Mem.head js)
      have ok := helperOK_of_mem hf
      have hdpos : 0 < (sub (helperAt j) r p).1 := by
        unfold sub
        have h := ok.pos
        omega
      have hdeval : eval (sub (helperAt j) r p) w =
          eval (helperAt j) (r + p * w) := eval_sub _ r p w
      obtain ⟨na, hna⟩ := iter_runFull 128 (sub (helperAt j) r p) w
      obtain ⟨nb, hnb⟩ := iter_runFull 128 (up (sub (helperAt j) r p)) w
      have hupval : eval (up (sub (helperAt j) r p)) w =
          9 * eval (sub (helperAt j) r p) w - 1 := eval_up hdpos w
      have hcompare : PathAbs V (W (r + p * w)) (eval (sub (helperAt j) r p) w)
          (9 * eval (sub (helperAt j) r p) w - 1) :=
        pathAbs_compare (by rw [hdeval]; exact eval_pos ok _)
          (by rw [hdeval]; exact eval_res9 ok _)
          (by rw [hdeval]; exact hadm _ hf _)
      have hrest : ∀ cur' : Form, chainCheck cur' r p js = true ->
          PathAbs V (W (r + p * w)) (eval cur' w) (9 * B (r + p * w) - 1) :=
        fun cur' hc => chain_sound hadm js cur' r p w hc
          (fun j' hj' => hmem j' (List.Mem.tail j hj'))
      by_cases hj : j < 0
      · have hcheck' : (runFull 128 (up (sub (helperAt j) r p)) == cur) &&
            chainCheck (runFull 128 (sub (helperAt j) r p)) r p js = true := by
          simpa [chainCheck, hj] using hcheck
        obtain ⟨hb, hchain⟩ := Bool.and_eq_true_iff.mp hcheck'
        have hbform : runFull 128 (up (sub (helperAt j) r p)) = cur := by simpa using hb
        have hcur : eval cur w = iter nb (9 * eval (sub (helperAt j) r p) w - 1) := by
          rw [← hbform, ← hnb, hupval]
        rw [hcur]
        exact pathAbs_trans (pathAbs_symm (pathAbs_iter nb _))
          (pathAbs_trans (pathAbs_symm hcompare)
            (pathAbs_trans (by rw [← hna]; exact pathAbs_iter na _)
              (hrest _ hchain)))
      · have hcheck' : (runFull 128 (sub (helperAt j) r p) == cur) &&
            chainCheck (runFull 128 (up (sub (helperAt j) r p))) r p js = true := by
          simpa [chainCheck, hj] using hcheck
        obtain ⟨ha, hchain⟩ := Bool.and_eq_true_iff.mp hcheck'
        have haform : runFull 128 (sub (helperAt j) r p) = cur := by simpa using ha
        have hcur : eval cur w = iter na (eval (sub (helperAt j) r p) w) := by
          rw [← haform, ← hna]
        rw [hcur]
        exact pathAbs_trans (pathAbs_symm (pathAbs_iter na _))
          (pathAbs_trans hcompare
            (pathAbs_trans (by rw [← hnb, hupval]; exact pathAbs_iter nb _)
              (hrest _ hchain)))

theorem leaf_sound {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    {r p : Nat} {path : List Int}
    (hcheck : leafCheck (r, p, path) = true)
    (hmem : ∀ j ∈ path, helperAt j ∈ helpers) (w : Nat) :
    PathAbs V (W (r + p * w)) (B (r + p * w)) (9 * B (r + p * w) - 1) := by
  obtain ⟨n, hn⟩ := iter_runFull 128 (sub Bform r p) w
  have hstart : eval (runFull 128 (sub Bform r p)) w = iter n (B (r + p * w)) := by
    rw [← hn, eval_sub]
    rfl
  have hfirst : PathAbs V (W (r + p * w)) (B (r + p * w))
      (eval (runFull 128 (sub Bform r p)) w) := by
    rw [hstart]
    exact pathAbs_iter n _
  exact pathAbs_trans hfirst
    (chain_sound hadm path (runFull 128 (sub Bform r p)) r p w hcheck hmem)

/-- Assembly: checker-valid leaves + helper price admissibility give
    the abstract path on the whole odd-t h=2 chart. -/
theorem path_all {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (hcheck : ∀ leaf ∈ leaves, leafCheck leaf = true) (z : Nat) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨r, p, path, hleaf, hmod, -, hrp⟩ := cover z
  have hshape := List.all_eq_true.mp leaves_shape.2.2 (r, p, path) hleaf
  have hmem : ∀ j ∈ path, helperAt j ∈ helpers := by
    intro j hj
    have hj' := List.all_eq_true.mp hshape j hj
    simp only [decide_eq_true_eq] at hj'
    unfold helperAt
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by
        have hlen : helpers.length = 172 := receipt_census.1
        omega)]
    exact List.getElem_mem _
  have hz : z = r + p * (z / p) := by
    have hdm := Nat.div_add_mod z p
    omega
  rw [hz]
  exact leaf_sound hadm (hcheck (r, p, path) hleaf) hmem (z / p)

#print axioms iter_runFull
#print axioms helpers_cert
#print axioms cover
#print axioms chain_sound
#print axioms path_all

end H2Forest
