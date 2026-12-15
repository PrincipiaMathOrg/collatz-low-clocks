import Collatz.Community.Ledger.Row314RelaySwitch

/-!
Reverse path, 110 links. Each group checks both affine contacts and
the whole progression of offered directions before composition.
-/
namespace CollatzConjecture.Row314RelayReverse
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (E)
open Row314RelaySwitch (Edge check Move Seen Given path compose)
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 72000
set_option maxHeartbeats 34000000
set_option exponentiation.threshold 8192

def part0 : List Edge :=
  [⟨⟨133,144⟩,⟨4417604,4782969⟩,4,false⟩,
   ⟨⟨3677173,3981312⟩,⟨28983808631,31381059609⟩,14,false⟩,
   ⟨⟨772029825685,835884417024⟩,⟨570488305262507,617673396283947⟩,19,false⟩,
   ⟨⟨8432624442682027,9130086859014144⟩,⟨2347688499023,2541865828329⟩,34,true⟩,
   ⟨⟨138808632801349,150289495621632⟩,⟨9661269545,10460353203⟩,36,true⟩,
   ⟨⟨15423181420613,16698832846848⟩,⟨63387589466395,68630377364883⟩,36,false⟩,
   ⟨⟨936958271302315,1014454095446016⟩,⟨63387589466387,68630377364883⟩,34,false⟩,
   ⟨⟨85781091733,92876046336⟩,⟨1073474396,1162261467⟩,19,true⟩,
   ⟨⟨20082267461,21743271936⟩,⟨2347688497148,2541865828329⟩,28,false⟩,
   ⟨⟨1110469061523313,1202315964973056⟩,⟨5134394743259122,5559060566555523⟩,39,false⟩]

private theorem valid0 : check true ⟨5134394743259122,5559060566555523⟩ part0 ⟨25,27⟩=true := by
  decide +kernel

def part1 : List Edge :=
  [⟨⟨359791975933553323,389550372651270144⟩,⟨46209552689332019,50031545098999707⟩,41,false⟩,
   ⟨⟨32939939202901,35664401793024⟩,⟨1073474393,1162261467⟩,26,true⟩,
   ⟨⟨1927897676053,2087354105856⟩,⟨138628658053416914,150094635296999121⟩,33,false⟩,
   ⟨⟨21057783682968235,22799473113563136⟩,⟨260854277435,282429536481⟩,48,true⟩,
   ⟨⟨164513935023245,178120883699712⟩,⟨13252771,14348907⟩,41,true⟩,
   ⟨⟨2439995548117,2641807540224⟩,⟨570488316872375,617673396283947⟩,27,false⟩,
   ⟨⟨26651258040232619,28855583159353344⟩,⟨9661269740,10460353203⟩,42,true⟩,
   ⟨⟨49409909847637,53496602689536⟩,⟨46209553665042307,50031545098999707⟩,25,false⟩,
   ⟨⟨539687975295789739,584325558976905216⟩,⟨782562848906,847288609443⟩,40,true⟩,
   ⟨⟨8883752679766085,9618527719784448⟩,⟨7043065640156,7625597484987⟩,42,true⟩]

private theorem valid1 : check true ⟨7043065640156,7625597484987⟩ part1 ⟨5134394743259122,5559060566555523⟩=true := by
  decide +kernel

def part2 : List Edge :=
  [⟨⟨2118051691,2293235712⟩,⟨357824807,387420489⟩,20,true⟩,
   ⟨⟨1737067148629,1880739938304⟩,⟨1711464956023364,1853020188851841⟩,17,false⟩,
   ⟨⟨18973405442091691,20542695432781824⟩,⟨21129196987943,22876792454961⟩,32,true⟩,
   ⟨⟨312319431145541,338151365148672⟩,⟨782562851410,847288609443⟩,34,true⟩,
   ⟨⟨1110469088520875,1202315964973056⟩,⟨570488318676199,617673396283947⟩,39,false⟩,
   ⟨⟨101666481493,110075314176⟩,⟨4417591,4782969⟩,24,true⟩,
   ⟨⟨1219997922901,1320903770112⟩,⟨190162795491083,205891132094649⟩,26,false⟩,
   ⟨⟨13325630645873323,14427791579676672⟩,⟨28983812756,31381059609⟩,41,true⟩,
   ⟨⟨219351944788037,237494511599616⟩,⟨86951438269,94143178827⟩,43,true⟩,
   ⟨⟨52297579,56623104⟩,⟨490844,531441⟩,21,true⟩]

private theorem valid2 : check true ⟨490844,531441⟩ part2 ⟨7043065640156,7625597484987⟩=true := by
  decide +kernel

def part3 : List Edge :=
  [⟨⟨557840453,603979776⟩,⟨1073473802,1162261467⟩,26,false⟩,
   ⟨⟨33888807595,36691771392⟩,⟨28983792575,31381059609⟩,24,false⟩,
   ⟨⟨3102613,3359232⟩,⟨163615,177147⟩,9,true⟩,
   ⟨⟨726341,786432⟩,⟨1073453471,1162261467⟩,18,false⟩,
   ⟨⟨40163751793,43486543872⟩,⟨86949730442,94143178827⟩,29,false⟩,
   ⟨⟨13013055580843,14089640214528⟩,⟨63386353489895,68630377364883⟩,31,false⟩,
   ⟨⟨1191380821,1289945088⟩,⟨4417505,4782969⟩,16,true⟩,
   ⟨⟨642620078869,695784701952⟩,⟨1711431677881262,1853020188851841⟩,33,false⟩,
   ⟨⟨7019124914793131,7599824371187712⟩,⟨1073453548,1162261467⟩,48,true⟩,
   ⟨⟨481965058645,521838526464⟩,⟨7042928708156,7625597484987⟩,31,false⟩]

private theorem valid3 : check true ⟨7042928708156,7625597484987⟩ part3 ⟨490844,531441⟩=true := by
  decide +kernel

def part4 : List Edge :=
  [⟨⟨5264343680559787,5699868278390784⟩,⟨782547634244,847288609443⟩,46,true⟩,
   ⟨⟨126344248333052587,136796838681378816⟩,⟨46208655254069111,50031545098999707⟩,49,false⟩,
   ⟨⟨11567161407445,12524124635136⟩,⟨9661081906,10460353203⟩,34,true⟩,
   ⟨⟨41127685008043,44530220924928⟩,⟨21128786126356,22876792454961⟩,39,false⟩,
   ⟨⟨3765352021,4076863488⟩,⟨490835,531441⟩,24,true⟩,
   ⟨⟨6537067,7077888⟩,⟨3220359413,3486784401⟩,18,false⟩,
   ⟨⟨27418446264389,29686813949952⟩,⟨9661078238,10460353203⟩,40,false⟩,
   ⟨⟨1665670610561707,1803473947459584⟩,⟨63386334318539,68630377364883⟩,38,false⟩,
   ⟨⟨152496698965,165112971264⟩,⟨1472501,1594323⟩,23,true⟩,
   ⟨⟨69728533,75497472⟩,⟨2347635895580,2541865828329⟩,23,false⟩]

private theorem valid4 : check true ⟨2347635895580,2541865828329⟩ part4 ⟨7042928708156,7625597484987⟩=true := by
  decide +kernel

def part5 : List Edge :=
  [⟨⟨761621523115,824633720832⟩,⟨39757421,43046721⟩,38,true⟩,
   ⟨⟨5950168205,6442450944⟩,⟨18179,19683⟩,31,true⟩,
   ⟨⟨4902613,5308416⟩,⟨9660709259,10460353203⟩,16,false⟩,
   ⟨⟨53549607595,57982058496⟩,⟨357804053,387420489⟩,31,true⟩,
   ⟨⟨15422287142029,16698832846848⟩,⟨86946384197,94143178827⟩,36,false⟩,
   ⟨⟨92533722852011,100192997081088⟩,⟨260839152589,282429536481⟩,37,false⟩,
   ⟨⟨8471715349,9172942848⟩,⟨4417334,4782969⟩,22,true⟩,
   ⟨⟨5361006805,5804752896⟩,⟨570455166666539,617673396283947⟩,15,false⟩,
   ⟨⟨58556490328747,63403380965376⟩,⟨28982125015,31381059609⟩,30,true⟩,
   ⟨⟨208200854503117,225434243432448⟩,⟨3220236113,3486784401⟩,35,true⟩]

private theorem valid5 : check true ⟨3220236113,3486784401⟩ part5 ⟨2347635895580,2541865828329⟩=true := by
  decide +kernel

def part6 : List Edge :=
  [⟨⟨13324854689147563,14427791579676672⟩,⟨1711365500128832,1853020188851841⟩,41,false⟩,
   ⟨⟨1219926881941,1320903770112⟩,⟨9660708341,10460353203⟩,26,true⟩,
   ⟨⟨1882603213,2038431744⟩,⟨54535,59049⟩,23,true⟩,
   ⟨⟨51067,55296⟩,⟨1073372512,1162261467⟩,11,false⟩,
   ⟨⟨32164856341,34828517376⟩,⟨7042397038351,7625597484987⟩,16,false⟩,
   ⟨⟨351326004193963,380420285792256⟩,⟨28981057771,31381059609⟩,31,true⟩,
   ⟨⟨5783144101957,6262062317568⟩,⟨357790837,387420489⟩,33,true⟩,
   ⟨⟨642571565125,695784701952⟩,⟨9660352564,10460353203⟩,33,false⟩,
   ⟨⟨39036222581419,42268920643584⟩,⟨190144719515267,205891132094649⟩,31,false⟩,
   ⟨⟨3573872917,3869835264⟩,⟨119263616,129140163⟩,16,true⟩]

private theorem valid6 : check true ⟨119263616,129140163⟩ part6 ⟨3220236113,3486784401⟩=true := by
  decide +kernel

def part7 : List Edge :=
  [⟨⟨32164856917,34828517376⟩,⟨190144723440541,205891132094649⟩,16,false⟩,
   ⟨⟨351326010485419,380420285792256⟩,⟨28981058290,31381059609⟩,31,true⟩,
   ⟨⟨361446512845,391378894848⟩,⟨357790844,387420489⟩,29,true⟩,
   ⟨⟨20080361869,21743271936⟩,⟨4417171,4782969⟩,28,true⟩,
   ⟨⟨28590984277,30958682112⟩,⟨63381575257798,68630377364883⟩,19,false⟩,
   ⟨⟨312289790929579,338151365148672⟩,⟨782488583432,847288609443⟩,34,true⟩,
   ⟨⟨2631973217381035,2849934139195392⟩,⟨46205168362920755,50031545098999707⟩,45,false⟩,
   ⟨⟨240964344853,260919263232⟩,⟨9660352895,10460353203⟩,30,true⟩,
   ⟨⟨114363937141,123834728448⟩,⟨21127191758696,22876792454961⟩,21,false⟩,
   ⟨⟨1249159164078763,1352605460594688⟩,⟨782488583657,847288609443⟩,36,true⟩]

private theorem valid7 : check true ⟨782488583657,847288609443⟩ part7 ⟨119263616,129140163⟩=true := by
  decide +kernel

def part8 : List Edge :=
  [⟨⟨568506215118547627,615585774066204672⟩,⟨46205168376269605,50031545098999707⟩,48,false⟩,
   ⟨⟨52048298503285,56358560858112⟩,⟨260829527888,282429536481⟩,33,true⟩,
   ⟨⟨17349432834325,18786186952704⟩,⟨415846515383949647,450283905890997363⟩,33,false⟩,
   ⟨⟨189502071705053867,205195258022068224⟩,⟨260829527885,282429536481⟩,48,true⟩,
   ⟨⟨1480484935195789,1603087953297408⟩,⟨86943175973,94143178827⟩,41,true⟩,
   ⟨⟨30843436149419,33397665693696⟩,⟨782488583639,847288609443⟩,37,false⟩,
   ⟨⟨2823800917,3057647616⟩,⟨13251518,14348907⟩,22,true⟩,
   ⟨⟨22590413845,24461180928⟩,⟨2347466427293,2541865828329⟩,25,false⟩,
   ⟨⟨246747560290987,267181325549568⟩,⟨1073372852,1162261467⟩,40,true⟩,
   ⟨⟨26024156748941,28179280429056⟩,⟨260829603029,282429536481⟩,32,false⟩]

private theorem valid8 : check true ⟨260829603029,282429536481⟩ part8 ⟨782488583657,847288609443⟩=true := by
  decide +kernel

def part9 : List Edge :=
  [⟨⟨3331092063857323,3606947894919168⟩,⟨1711303025460007,1853020188851841⟩,39,false⟩,
   ⟨⟨304970586901,330225942528⟩,⟨357790952,387420489⟩,24,true⟩,
   ⟨⟨2891572980395,3131031158784⟩,⟨260829603776,282429536481⟩,32,false⟩,
   ⟨⟨264731413,286654464⟩,⟨54533,59049⟩,17,true⟩,
   ⟨⟨627510037,679477248⟩,⟨260828996717,282429536481⟩,23,false⟩,
   ⟨⟨6854082964139,7421703487488⟩,⟨1073370359,1162261467⟩,38,true⟩,
   ⟨⟨53547523213,57982058496⟩,⟨4417163,4782969⟩,31,true⟩,
   ⟨⟨8924585101,9663676416⟩,⟨357790036,387420489⟩,30,false⟩,
   ⟨⟨53547510443,57982058496⟩,⟨357790034,387420489⟩,31,false⟩,
   ⟨⟨4902421,5308416⟩,⟨490799,531441⟩,16,true⟩]

private theorem valid9 : check true ⟨490799,531441⟩ part9 ⟨260829603029,282429536481⟩=true := by
  decide +kernel

def part10 : List Edge :=
  [⟨⟨6693469901,7247757312⟩,⟨3220125266,3486784401⟩,28,false⟩,
   ⟨⟨4337368495765,4696546738176⟩,⟨570435530415833,617673396283947⟩,31,false⟩,
   ⟨⟨47375630289742507,51298814505517056⟩,⟨9660375797,10460353203⟩,46,true⟩,
   ⟨⟨740244223262413,801543976648704⟩,⟨782490439516,847288609443⟩,40,false⟩,
   ⟨⟨208193687792299,225434243432448⟩,⟨190145176801240,205891132094649⟩,35,false⟩,
   ⟨⟨19060701397,20639121408⟩,⟨490798,531441⟩,20,true⟩,
   ⟨⟨1115578069,1207959552⟩,⟨9660373651,10460353203⟩,27,false⟩,
   ⟨⟨12185087388331,13194139533312⟩,⟨4417181,4782969⟩,42,true⟩,
   ⟨⟨1255025323,1358954496⟩,⟨3220124539,3486784401⟩,24,false⟩,
   ⟨⟨114901,124416⟩,⟨2020,2187⟩,9,true⟩]

private theorem valid10 : check true ⟨2020,2187⟩ part10 ⟨490799,531441⟩=true := by
  decide +kernel

def Base (x : ℕ) : Prop :=
  Seen part0 x ∨
  Seen part1 x ∨
  Seen part2 x ∨
  Seen part3 x ∨
  Seen part4 x ∨
  Seen part5 x ∨
  Seen part6 x ∨
  Seen part7 x ∨
  Seen part8 x ∨
  Seen part9 x ∨
  Seen part10 x

theorem walk {P : ℕ → Prop} (i : Inv P) (h : ∀ x, Base x → Given true P x) (t : ℕ) :
    Move true (P (value ⟨25,27⟩ (E t))) (P (value ⟨2020,2187⟩ (E t))) := by
  have w0:=path i t valid0 (fun x g => h x (Or.inl g))
  have w1:=path i t valid1 (fun x g => h x (Or.inr (Or.inl g)))
  have w2:=path i t valid2 (fun x g => h x (Or.inr (Or.inr (Or.inl g))))
  have w3:=path i t valid3 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inl g)))))
  have w4:=path i t valid4 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
  have w5:=path i t valid5 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))
  have w6:=path i t valid6 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))
  have w7:=path i t valid7 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))
  have w8:=path i t valid8 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))
  have w9:=path i t valid9 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))
  have w10:=path i t valid10 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr g)))))))))))
  exact (compose w0 (compose w1 (compose w2 (compose w3 (compose w4 (compose w5 (compose w6 (compose w7 (compose w8 (compose w9 w10))))))))))

def AtSite (es : List Edge) (t x : ℕ) :=
  ∃ e∈es, x=value e.root (E t)

theorem place {es : List Edge} {t x : ℕ} (g : AtSite es t x) : Seen es x := by
  obtain ⟨e,r,h⟩:=g
  exact ⟨e,r,t,h⟩

theorem pinpoint {P : ℕ → Prop} {y z : Form} {es : List Edge}
    (i : Inv P) (t : ℕ) (v : check true y es z=true)
    (h : ∀ x, AtSite es t x → Given true P x) :
    Move true (P (value z (E t))) (P (value y (E t))) := by
  induction es generalizing z with
  | nil =>
    simp only [check,decide_eq_true_eq] at v
    have eq : value z (E t)=value y (E t) := by unfold value;rw [v.1,v.2]
    rw [eq]
    exact fun a => a
  | cons e es ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at v
    apply compose (Row314RelaySwitch.arm i v.1 t (h _ ⟨e,by simp,rfl⟩))
    apply ih v.2
    rintro x ⟨q,a,r⟩
    exact h _ ⟨q,List.mem_cons_of_mem _ a,r⟩

def Located (t x : ℕ) : Prop :=
  AtSite part0 t x ∨
  AtSite part1 t x ∨
  AtSite part2 t x ∨
  AtSite part3 t x ∨
  AtSite part4 t x ∨
  AtSite part5 t x ∨
  AtSite part6 t x ∨
  AtSite part7 t x ∨
  AtSite part8 t x ∨
  AtSite part9 t x ∨
  AtSite part10 t x

theorem local_walk {P : ℕ → Prop} (i : Inv P) (t : ℕ) (h : ∀ x, Located t x → Given true P x) :
    Move true (P (value ⟨25,27⟩ (E t))) (P (value ⟨2020,2187⟩ (E t))) := by
  have w0:=pinpoint i t valid0 (fun x g => h x (Or.inl g))
  have w1:=pinpoint i t valid1 (fun x g => h x (Or.inr (Or.inl g)))
  have w2:=pinpoint i t valid2 (fun x g => h x (Or.inr (Or.inr (Or.inl g))))
  have w3:=pinpoint i t valid3 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inl g)))))
  have w4:=pinpoint i t valid4 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
  have w5:=pinpoint i t valid5 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))
  have w6:=pinpoint i t valid6 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))
  have w7:=pinpoint i t valid7 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))
  have w8:=pinpoint i t valid8 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))
  have w9:=pinpoint i t valid9 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))
  have w10:=pinpoint i t valid10 (fun x g => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr g)))))))))))
  exact (compose w0 (compose w1 (compose w2 (compose w3 (compose w4 (compose w5 (compose w6 (compose w7 (compose w8 (compose w9 w10))))))))))

theorem included {x t : ℕ} (b : Located t x) : Base x := by
  rcases b with a0|a1|a2|a3|a4|a5|a6|a7|a8|a9|a10
  · exact (Or.inl (place a0))
  · exact (Or.inr (Or.inl (place a1)))
  · exact (Or.inr (Or.inr (Or.inl (place a2))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (place a3)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (place a4))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (place a5)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (place a6))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (place a7)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (place a8))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (place a9)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (place a10)))))))))))

#print axioms walk
#print axioms place
#print axioms pinpoint
#print axioms local_walk
#print axioms included
end CollatzConjecture.Row314RelayReverse
