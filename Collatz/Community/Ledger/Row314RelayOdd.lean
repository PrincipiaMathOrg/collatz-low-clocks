import Collatz.Community.Ledger.Row314RelayCenters

/-!
The level-eleven jump is needed only at 110 progressions of odd units.
Each link checks two exact affine shortcut computations at the same
free parameter. The path begins and ends at the normalized 532 pair.
-/
namespace CollatzConjecture.Row314RelayOdd
open Row314CriticalTransfer (Inv Valid)
open Row314RelayPositive (B)
open Row314RelayLattice (F)
open Row314RelayTwin (normal ext)
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)

set_option maxRecDepth 90000
set_option maxHeartbeats 112000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {x d : ℕ}

def addresses : List (ℕ × ℕ) :=
  [(133,144),
   (3677173,3981312),
   (772029825685,835884417024),
   (8432624442682027,9130086859014144),
   (138808632801349,150289495621632),
   (15423181420613,16698832846848),
   (936958271302315,1014454095446016),
   (85781091733,92876046336),
   (20082267461,21743271936),
   (1110469061523313,1202315964973056),
   (359791975933553323,389550372651270144),
   (32939939202901,35664401793024),
   (1927897676053,2087354105856),
   (21057783682968235,22799473113563136),
   (164513935023245,178120883699712),
   (2439995548117,2641807540224),
   (26651258040232619,28855583159353344),
   (49409909847637,53496602689536),
   (539687975295789739,584325558976905216),
   (8883752679766085,9618527719784448),
   (2118051691,2293235712),
   (1737067148629,1880739938304),
   (18973405442091691,20542695432781824),
   (312319431145541,338151365148672),
   (1110469088520875,1202315964973056),
   (101666481493,110075314176),
   (1219997922901,1320903770112),
   (13325630645873323,14427791579676672),
   (219351944788037,237494511599616),
   (52297579,56623104),
   (557840453,603979776),
   (33888807595,36691771392),
   (3102613,3359232),
   (726341,786432),
   (40163751793,43486543872),
   (13013055580843,14089640214528),
   (1191380821,1289945088),
   (642620078869,695784701952),
   (7019124914793131,7599824371187712),
   (481965058645,521838526464),
   (5264343680559787,5699868278390784),
   (126344248333052587,136796838681378816),
   (11567161407445,12524124635136),
   (41127685008043,44530220924928),
   (3765352021,4076863488),
   (6537067,7077888),
   (27418446264389,29686813949952),
   (1665670610561707,1803473947459584),
   (152496698965,165112971264),
   (69728533,75497472),
   (761621523115,824633720832),
   (5950168205,6442450944),
   (4902613,5308416),
   (53549607595,57982058496),
   (15422287142029,16698832846848),
   (92533722852011,100192997081088),
   (8471715349,9172942848),
   (5361006805,5804752896),
   (58556490328747,63403380965376),
   (208200854503117,225434243432448),
   (13324854689147563,14427791579676672),
   (1219926881941,1320903770112),
   (1882603213,2038431744),
   (51067,55296),
   (32164856341,34828517376),
   (351326004193963,380420285792256),
   (5783144101957,6262062317568),
   (642571565125,695784701952),
   (39036222581419,42268920643584),
   (3573872917,3869835264),
   (32164856917,34828517376),
   (351326010485419,380420285792256),
   (361446512845,391378894848),
   (20080361869,21743271936),
   (28590984277,30958682112),
   (312289790929579,338151365148672),
   (2631973217381035,2849934139195392),
   (240964344853,260919263232),
   (114363937141,123834728448),
   (1249159164078763,1352605460594688),
   (568506215118547627,615585774066204672),
   (52048298503285,56358560858112),
   (17349432834325,18786186952704),
   (189502071705053867,205195258022068224),
   (1480484935195789,1603087953297408),
   (30843436149419,33397665693696),
   (2823800917,3057647616),
   (22590413845,24461180928),
   (246747560290987,267181325549568),
   (26024156748941,28179280429056),
   (3331092063857323,3606947894919168),
   (304970586901,330225942528),
   (2891572980395,3131031158784),
   (264731413,286654464),
   (627510037,679477248),
   (6854082964139,7421703487488),
   (53547523213,57982058496),
   (8924585101,9663676416),
   (53547510443,57982058496),
   (4902421,5308416),
   (6693469901,7247757312),
   (4337368495765,4696546738176),
   (47375630289742507,51298814505517056),
   (740244223262413,801543976648704),
   (208193687792299,225434243432448),
   (19060701397,20639121408),
   (1115578069,1207959552),
   (12185087388331,13194139533312),
   (1255025323,1358954496),
   (114901,124416)]

def Call (x : ℕ) : Prop :=
  x%2=1 ∧ x%3≠0 ∧ ∃ a∈addresses, ∃ t, x=a.1+a.2*t

def Jump (P : ℕ → Prop) : Prop := ∀ x, Call x → (P x ↔ F P x)

theorem arm (i : Inv P) (H : Jump P) (z : ℕ) (f g y : Form) (h : ℕ)
    (u : f.constant%2=1 ∧ f.constant%3≠0 ∧ f.slope%6=0)
    (hit : (f.constant,f.slope) ∈ addresses)
    (l : Contact f g h 0) (r : Contact (ext f) y h 0) :
    P (value g z) ↔ P (value y z) := by
  have v : Call (value f z) := by
    refine ⟨?_,?_,(f.constant,f.slope),hit,z,rfl⟩
    · unfold value
      rw [Nat.add_mod,Nat.mul_mod,u.1,show f.slope%2=0 by omega]
      simp
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,show f.slope%3=0 by omega]
    simpa using u.2.1
  have e : value (ext f) z=1+177147*value f z := by
    simp only [value,ext,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have b:=contact i r z
  rw [e] at b
  exact (contact i l z).symm.trans ((H _ v).trans b)

private theorem block0 (i : Inv P) (H : Jump P) (t : ℕ) :
    P (25+27*t) ↔ P (13252771+14348907*t) := by
  have p0 := arm i H t ⟨133,144⟩ ⟨25,27⟩ ⟨4417604,4782969⟩ 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨3677173,3981312⟩ ⟨4417604,4782969⟩ ⟨28983808631,31381059609⟩ 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨772029825685,835884417024⟩ ⟨28983808631,31381059609⟩ ⟨570488305262507,617673396283947⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨8432624442682027,9130086859014144⟩ ⟨2347688499023,2541865828329⟩ ⟨570488305262507,617673396283947⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨138808632801349,150289495621632⟩ ⟨9661269545,10460353203⟩ ⟨2347688499023,2541865828329⟩ 36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨15423181420613,16698832846848⟩ ⟨9661269545,10460353203⟩ ⟨63387589466395,68630377364883⟩ 36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨936958271302315,1014454095446016⟩ ⟨63387589466395,68630377364883⟩ ⟨63387589466387,68630377364883⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨85781091733,92876046336⟩ ⟨1073474396,1162261467⟩ ⟨63387589466387,68630377364883⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨20082267461,21743271936⟩ ⟨1073474396,1162261467⟩ ⟨2347688497148,2541865828329⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨1110469061523313,1202315964973056⟩ ⟨2347688497148,2541865828329⟩ ⟨5134394743259122,5559060566555523⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨359791975933553323,389550372651270144⟩ ⟨5134394743259122,5559060566555523⟩ ⟨46209552689332019,50031545098999707⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨32939939202901,35664401793024⟩ ⟨1073474393,1162261467⟩ ⟨46209552689332019,50031545098999707⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨1927897676053,2087354105856⟩ ⟨1073474393,1162261467⟩ ⟨138628658053416914,150094635296999121⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨21057783682968235,22799473113563136⟩ ⟨260854277435,282429536481⟩ ⟨138628658053416914,150094635296999121⟩ 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨164513935023245,178120883699712⟩ ⟨13252771,14348907⟩ ⟨260854277435,282429536481⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.trans (p2.trans (p3.symm.trans (p4.symm.trans (p5.trans (p6.trans (p7.symm.trans (p8.trans (p9.trans (p10.trans (p11.symm.trans (p12.trans (p13.symm.trans p14.symm))))))))))))))

private theorem block15 (i : Inv P) (H : Jump P) (t : ℕ) :
    P (13252771+14348907*t) ↔ P (490844+531441*t) := by
  have p0 := arm i H t ⟨2439995548117,2641807540224⟩ ⟨13252771,14348907⟩ ⟨570488316872375,617673396283947⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨26651258040232619,28855583159353344⟩ ⟨9661269740,10460353203⟩ ⟨570488316872375,617673396283947⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨49409909847637,53496602689536⟩ ⟨9661269740,10460353203⟩ ⟨46209553665042307,50031545098999707⟩ 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨539687975295789739,584325558976905216⟩ ⟨782562848906,847288609443⟩ ⟨46209553665042307,50031545098999707⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨8883752679766085,9618527719784448⟩ ⟨7043065640156,7625597484987⟩ ⟨782562848906,847288609443⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨2118051691,2293235712⟩ ⟨357824807,387420489⟩ ⟨7043065640156,7625597484987⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨1737067148629,1880739938304⟩ ⟨357824807,387420489⟩ ⟨1711464956023364,1853020188851841⟩ 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨18973405442091691,20542695432781824⟩ ⟨21129196987943,22876792454961⟩ ⟨1711464956023364,1853020188851841⟩ 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨312319431145541,338151365148672⟩ ⟨782562851410,847288609443⟩ ⟨21129196987943,22876792454961⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨1110469088520875,1202315964973056⟩ ⟨782562851410,847288609443⟩ ⟨570488318676199,617673396283947⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨101666481493,110075314176⟩ ⟨4417591,4782969⟩ ⟨570488318676199,617673396283947⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨1219997922901,1320903770112⟩ ⟨4417591,4782969⟩ ⟨190162795491083,205891132094649⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨13325630645873323,14427791579676672⟩ ⟨28983812756,31381059609⟩ ⟨190162795491083,205891132094649⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨219351944788037,237494511599616⟩ ⟨86951438269,94143178827⟩ ⟨28983812756,31381059609⟩ 43
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨52297579,56623104⟩ ⟨490844,531441⟩ ⟨86951438269,94143178827⟩ 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.symm.trans (p2.trans (p3.symm.trans (p4.symm.trans (p5.symm.trans (p6.trans (p7.symm.trans (p8.symm.trans (p9.trans (p10.symm.trans (p11.trans (p12.symm.trans (p13.symm.trans p14.symm))))))))))))))

private theorem block30 (i : Inv P) (H : Jump P) (t : ℕ) :
    P (490844+531441*t) ↔ P (490835+531441*t) := by
  have p0 := arm i H t ⟨557840453,603979776⟩ ⟨490844,531441⟩ ⟨1073473802,1162261467⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨33888807595,36691771392⟩ ⟨1073473802,1162261467⟩ ⟨28983792575,31381059609⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨3102613,3359232⟩ ⟨163615,177147⟩ ⟨28983792575,31381059609⟩ 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨726341,786432⟩ ⟨163615,177147⟩ ⟨1073453471,1162261467⟩ 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨40163751793,43486543872⟩ ⟨1073453471,1162261467⟩ ⟨86949730442,94143178827⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨13013055580843,14089640214528⟩ ⟨86949730442,94143178827⟩ ⟨63386353489895,68630377364883⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨1191380821,1289945088⟩ ⟨4417505,4782969⟩ ⟨63386353489895,68630377364883⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨642620078869,695784701952⟩ ⟨4417505,4782969⟩ ⟨1711431677881262,1853020188851841⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨7019124914793131,7599824371187712⟩ ⟨1073453548,1162261467⟩ ⟨1711431677881262,1853020188851841⟩ 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨481965058645,521838526464⟩ ⟨1073453548,1162261467⟩ ⟨7042928708156,7625597484987⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨5264343680559787,5699868278390784⟩ ⟨782547634244,847288609443⟩ ⟨7042928708156,7625597484987⟩ 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨126344248333052587,136796838681378816⟩ ⟨782547634244,847288609443⟩ ⟨46208655254069111,50031545098999707⟩ 49
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨11567161407445,12524124635136⟩ ⟨9661081906,10460353203⟩ ⟨46208655254069111,50031545098999707⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨41127685008043,44530220924928⟩ ⟨9661081906,10460353203⟩ ⟨21128786126356,22876792454961⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨3765352021,4076863488⟩ ⟨490835,531441⟩ ⟨21128786126356,22876792454961⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.trans (p2.symm.trans (p3.trans (p4.trans (p5.trans (p6.symm.trans (p7.trans (p8.symm.trans (p9.trans (p10.symm.trans (p11.trans (p12.symm.trans (p13.trans p14.symm))))))))))))))

private theorem block45 (i : Inv P) (H : Jump P) (t : ℕ) :
    P (490835+531441*t) ↔ P (3220236113+3486784401*t) := by
  have p0 := arm i H t ⟨6537067,7077888⟩ ⟨490835,531441⟩ ⟨3220359413,3486784401⟩ 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨27418446264389,29686813949952⟩ ⟨3220359413,3486784401⟩ ⟨9661078238,10460353203⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨1665670610561707,1803473947459584⟩ ⟨9661078238,10460353203⟩ ⟨63386334318539,68630377364883⟩ 38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨152496698965,165112971264⟩ ⟨1472501,1594323⟩ ⟨63386334318539,68630377364883⟩ 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨69728533,75497472⟩ ⟨1472501,1594323⟩ ⟨2347635895580,2541865828329⟩ 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨761621523115,824633720832⟩ ⟨39757421,43046721⟩ ⟨2347635895580,2541865828329⟩ 38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨5950168205,6442450944⟩ ⟨18179,19683⟩ ⟨39757421,43046721⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨4902613,5308416⟩ ⟨18179,19683⟩ ⟨9660709259,10460353203⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨53549607595,57982058496⟩ ⟨357804053,387420489⟩ ⟨9660709259,10460353203⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨15422287142029,16698832846848⟩ ⟨357804053,387420489⟩ ⟨86946384197,94143178827⟩ 36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨92533722852011,100192997081088⟩ ⟨86946384197,94143178827⟩ ⟨260839152589,282429536481⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨8471715349,9172942848⟩ ⟨4417334,4782969⟩ ⟨260839152589,282429536481⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨5361006805,5804752896⟩ ⟨4417334,4782969⟩ ⟨570455166666539,617673396283947⟩ 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨58556490328747,63403380965376⟩ ⟨28982125015,31381059609⟩ ⟨570455166666539,617673396283947⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨208200854503117,225434243432448⟩ ⟨3220236113,3486784401⟩ ⟨28982125015,31381059609⟩ 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.trans (p2.trans (p3.symm.trans (p4.trans (p5.symm.trans (p6.symm.trans (p7.trans (p8.symm.trans (p9.trans (p10.trans (p11.symm.trans (p12.trans (p13.symm.trans p14.symm))))))))))))))

private theorem block60 (i : Inv P) (H : Jump P) (t : ℕ) :
    P (3220236113+3486784401*t) ↔ P (63381575257798+68630377364883*t) := by
  have p0 := arm i H t ⟨13324854689147563,14427791579676672⟩ ⟨3220236113,3486784401⟩ ⟨1711365500128832,1853020188851841⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨1219926881941,1320903770112⟩ ⟨9660708341,10460353203⟩ ⟨1711365500128832,1853020188851841⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨1882603213,2038431744⟩ ⟨54535,59049⟩ ⟨9660708341,10460353203⟩ 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨51067,55296⟩ ⟨54535,59049⟩ ⟨1073372512,1162261467⟩ 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨32164856341,34828517376⟩ ⟨1073372512,1162261467⟩ ⟨7042397038351,7625597484987⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨351326004193963,380420285792256⟩ ⟨28981057771,31381059609⟩ ⟨7042397038351,7625597484987⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨5783144101957,6262062317568⟩ ⟨357790837,387420489⟩ ⟨28981057771,31381059609⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨642571565125,695784701952⟩ ⟨357790837,387420489⟩ ⟨9660352564,10460353203⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨39036222581419,42268920643584⟩ ⟨9660352564,10460353203⟩ ⟨190144719515267,205891132094649⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨3573872917,3869835264⟩ ⟨119263616,129140163⟩ ⟨190144719515267,205891132094649⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨32164856917,34828517376⟩ ⟨119263616,129140163⟩ ⟨190144723440541,205891132094649⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨351326010485419,380420285792256⟩ ⟨28981058290,31381059609⟩ ⟨190144723440541,205891132094649⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨361446512845,391378894848⟩ ⟨357790844,387420489⟩ ⟨28981058290,31381059609⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨20080361869,21743271936⟩ ⟨4417171,4782969⟩ ⟨357790844,387420489⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨28590984277,30958682112⟩ ⟨4417171,4782969⟩ ⟨63381575257798,68630377364883⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.symm.trans (p2.symm.trans (p3.trans (p4.trans (p5.symm.trans (p6.symm.trans (p7.trans (p8.trans (p9.symm.trans (p10.trans (p11.symm.trans (p12.symm.trans (p13.symm.trans p14))))))))))))))

private theorem block75 (i : Inv P) (H : Jump P) (t : ℕ) :
    P (63381575257798+68630377364883*t) ↔ P (260829603029+282429536481*t) := by
  have p0 := arm i H t ⟨312289790929579,338151365148672⟩ ⟨782488583432,847288609443⟩ ⟨63381575257798,68630377364883⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨2631973217381035,2849934139195392⟩ ⟨782488583432,847288609443⟩ ⟨46205168362920755,50031545098999707⟩ 45
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨240964344853,260919263232⟩ ⟨9660352895,10460353203⟩ ⟨46205168362920755,50031545098999707⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨114363937141,123834728448⟩ ⟨9660352895,10460353203⟩ ⟨21127191758696,22876792454961⟩ 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨1249159164078763,1352605460594688⟩ ⟨782488583657,847288609443⟩ ⟨21127191758696,22876792454961⟩ 36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨568506215118547627,615585774066204672⟩ ⟨782488583657,847288609443⟩ ⟨46205168376269605,50031545098999707⟩ 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨52048298503285,56358560858112⟩ ⟨260829527888,282429536481⟩ ⟨46205168376269605,50031545098999707⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨17349432834325,18786186952704⟩ ⟨260829527888,282429536481⟩ ⟨415846515383949647,450283905890997363⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨189502071705053867,205195258022068224⟩ ⟨260829527885,282429536481⟩ ⟨415846515383949647,450283905890997363⟩ 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨1480484935195789,1603087953297408⟩ ⟨86943175973,94143178827⟩ ⟨260829527885,282429536481⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨30843436149419,33397665693696⟩ ⟨86943175973,94143178827⟩ ⟨782488583639,847288609443⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨2823800917,3057647616⟩ ⟨13251518,14348907⟩ ⟨782488583639,847288609443⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨22590413845,24461180928⟩ ⟨13251518,14348907⟩ ⟨2347466427293,2541865828329⟩ 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨246747560290987,267181325549568⟩ ⟨1073372852,1162261467⟩ ⟨2347466427293,2541865828329⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨26024156748941,28179280429056⟩ ⟨1073372852,1162261467⟩ ⟨260829603029,282429536481⟩ 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.symm.trans (p1.trans (p2.symm.trans (p3.trans (p4.symm.trans (p5.trans (p6.symm.trans (p7.trans (p8.symm.trans (p9.symm.trans (p10.trans (p11.symm.trans (p12.trans (p13.symm.trans p14))))))))))))))

private theorem block90 (i : Inv P) (H : Jump P) (t : ℕ) :
    P (260829603029+282429536481*t) ↔ P (190145176801240+205891132094649*t) := by
  have p0 := arm i H t ⟨3331092063857323,3606947894919168⟩ ⟨260829603029,282429536481⟩ ⟨1711303025460007,1853020188851841⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨304970586901,330225942528⟩ ⟨357790952,387420489⟩ ⟨1711303025460007,1853020188851841⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨2891572980395,3131031158784⟩ ⟨357790952,387420489⟩ ⟨260829603776,282429536481⟩ 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨264731413,286654464⟩ ⟨54533,59049⟩ ⟨260829603776,282429536481⟩ 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨627510037,679477248⟩ ⟨54533,59049⟩ ⟨260828996717,282429536481⟩ 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i H t ⟨6854082964139,7421703487488⟩ ⟨1073370359,1162261467⟩ ⟨260828996717,282429536481⟩ 38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i H t ⟨53547523213,57982058496⟩ ⟨4417163,4782969⟩ ⟨1073370359,1162261467⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i H t ⟨8924585101,9663676416⟩ ⟨4417163,4782969⟩ ⟨357790036,387420489⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i H t ⟨53547510443,57982058496⟩ ⟨357790036,387420489⟩ ⟨357790034,387420489⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i H t ⟨4902421,5308416⟩ ⟨490799,531441⟩ ⟨357790034,387420489⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i H t ⟨6693469901,7247757312⟩ ⟨490799,531441⟩ ⟨3220125266,3486784401⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i H t ⟨4337368495765,4696546738176⟩ ⟨3220125266,3486784401⟩ ⟨570435530415833,617673396283947⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i H t ⟨47375630289742507,51298814505517056⟩ ⟨9660375797,10460353203⟩ ⟨570435530415833,617673396283947⟩ 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i H t ⟨740244223262413,801543976648704⟩ ⟨9660375797,10460353203⟩ ⟨782490439516,847288609443⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i H t ⟨208193687792299,225434243432448⟩ ⟨782490439516,847288609443⟩ ⟨190145176801240,205891132094649⟩ 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.symm.trans (p2.trans (p3.symm.trans (p4.trans (p5.symm.trans (p6.symm.trans (p7.trans (p8.trans (p9.symm.trans (p10.trans (p11.trans (p12.symm.trans (p13.trans p14))))))))))))))

private theorem block105 (i : Inv P) (H : Jump P) (t : ℕ) :
    P (190145176801240+205891132094649*t) ↔ P (2020+2187*t) := by
  have p0 := arm i H t ⟨19060701397,20639121408⟩ ⟨490798,531441⟩ ⟨190145176801240,205891132094649⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i H t ⟨1115578069,1207959552⟩ ⟨490798,531441⟩ ⟨9660373651,10460353203⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i H t ⟨12185087388331,13194139533312⟩ ⟨4417181,4782969⟩ ⟨9660373651,10460353203⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i H t ⟨1255025323,1358954496⟩ ⟨4417181,4782969⟩ ⟨3220124539,3486784401⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i H t ⟨114901,124416⟩ ⟨2020,2187⟩ ⟨3220124539,3486784401⟩ 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.symm.trans (p1.trans (p2.symm.trans (p3.trans p4.symm))))

theorem row (i : Inv P) (H : Jump P) (t : ℕ) : Q P (B t) := by
  exact (normal i t).mpr ((block0 i H t).trans ((block15 i H t).trans ((block30 i H t).trans ((block45 i H t).trans ((block60 i H t).trans ((block75 i H t).trans ((block90 i H t).trans (block105 i H t))))))))

theorem every (i : Inv P) (H : Jump P) (v : Valid d) : Q P d := by
  obtain ⟨ys,_,gates,solve⟩:=WalletSinglePaths.cover d v.2
  apply solve P i
  intro b h
  have e : b%576=532 := (gates b h).1
  rw [show b=B (b/576) by unfold B;omega]
  exact row i H _

#print axioms arm
#print axioms row
#print axioms every
end CollatzConjecture.Row314RelayOdd
