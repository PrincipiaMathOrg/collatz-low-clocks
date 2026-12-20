import Collatz.Community.Ledger.Row314RelayOdd

/-!
Pointwise form of the odd-unit path. A single 532 input uses just 110
odd-unit inputs. Each increases the parameter by at least a factor 144.
-/
namespace CollatzConjecture.Row314RelayHere
open Row314CriticalTransfer (Inv)
open Row314RelayPositive (B)
open Row314RelayLattice (F)
open Row314RelayTwin (normal ext)
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open Row314RelayOdd (addresses Call)

set_option maxRecDepth 90000
set_option maxHeartbeats 112000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {x t : ℕ}

def Here (t x : ℕ) : Prop :=
  x%2=1 ∧ x%3≠0 ∧ ∃ a∈addresses, x=a.1+a.2*t

def JumpAt (P : ℕ → Prop) (t : ℕ) : Prop := ∀ x, Here t x → (P x ↔ F P x)

theorem addr (p : Here t x) : Call x := by
  obtain ⟨h,u,a,v,e⟩:=p
  exact ⟨h,u,a,v,t,e⟩

theorem size (p : Here t x) : 133+144*t≤ x := by
  obtain ⟨_,_,a,h,rfl⟩:=p
  have c : addresses.all (fun a => decide (133≤ a.1 ∧ 144≤ a.2))=true := by decide +kernel
  have e : 133≤ a.1 ∧ 144≤ a.2 := of_decide_eq_true (List.all_eq_true.mp c _ h)
  exact Nat.add_le_add e.1 (Nat.mul_le_mul_right t e.2)

theorem arm (i : Inv P) (z : ℕ) (H : JumpAt P z) (f g y : Form) (h : ℕ)
    (u : f.constant%2=1 ∧ f.constant%3≠0 ∧ f.slope%6=0)
    (hit : (f.constant,f.slope) ∈ addresses)
    (l : Contact f g h 0) (r : Contact (ext f) y h 0) :
    P (value g z) ↔ P (value y z) := by
  have v : Here z (value f z) := by
    refine ⟨?_,?_,(f.constant,f.slope),hit,rfl⟩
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

private theorem block0 (i : Inv P) (t : ℕ) (H : JumpAt P t) :
    P (25+27*t) ↔ P (13252771+14348907*t) := by
  have p0 := arm i t H ⟨133,144⟩ ⟨25,27⟩ ⟨4417604,4782969⟩ 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i t H ⟨3677173,3981312⟩ ⟨4417604,4782969⟩ ⟨28983808631,31381059609⟩ 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i t H ⟨772029825685,835884417024⟩ ⟨28983808631,31381059609⟩ ⟨570488305262507,617673396283947⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i t H ⟨8432624442682027,9130086859014144⟩ ⟨2347688499023,2541865828329⟩ ⟨570488305262507,617673396283947⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i t H ⟨138808632801349,150289495621632⟩ ⟨9661269545,10460353203⟩ ⟨2347688499023,2541865828329⟩ 36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i t H ⟨15423181420613,16698832846848⟩ ⟨9661269545,10460353203⟩ ⟨63387589466395,68630377364883⟩ 36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i t H ⟨936958271302315,1014454095446016⟩ ⟨63387589466395,68630377364883⟩ ⟨63387589466387,68630377364883⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i t H ⟨85781091733,92876046336⟩ ⟨1073474396,1162261467⟩ ⟨63387589466387,68630377364883⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i t H ⟨20082267461,21743271936⟩ ⟨1073474396,1162261467⟩ ⟨2347688497148,2541865828329⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i t H ⟨1110469061523313,1202315964973056⟩ ⟨2347688497148,2541865828329⟩ ⟨5134394743259122,5559060566555523⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i t H ⟨359791975933553323,389550372651270144⟩ ⟨5134394743259122,5559060566555523⟩ ⟨46209552689332019,50031545098999707⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i t H ⟨32939939202901,35664401793024⟩ ⟨1073474393,1162261467⟩ ⟨46209552689332019,50031545098999707⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i t H ⟨1927897676053,2087354105856⟩ ⟨1073474393,1162261467⟩ ⟨138628658053416914,150094635296999121⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i t H ⟨21057783682968235,22799473113563136⟩ ⟨260854277435,282429536481⟩ ⟨138628658053416914,150094635296999121⟩ 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i t H ⟨164513935023245,178120883699712⟩ ⟨13252771,14348907⟩ ⟨260854277435,282429536481⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.trans (p2.trans (p3.symm.trans (p4.symm.trans (p5.trans (p6.trans (p7.symm.trans (p8.trans (p9.trans (p10.trans (p11.symm.trans (p12.trans (p13.symm.trans p14.symm))))))))))))))

private theorem block15 (i : Inv P) (t : ℕ) (H : JumpAt P t) :
    P (13252771+14348907*t) ↔ P (490844+531441*t) := by
  have p0 := arm i t H ⟨2439995548117,2641807540224⟩ ⟨13252771,14348907⟩ ⟨570488316872375,617673396283947⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i t H ⟨26651258040232619,28855583159353344⟩ ⟨9661269740,10460353203⟩ ⟨570488316872375,617673396283947⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i t H ⟨49409909847637,53496602689536⟩ ⟨9661269740,10460353203⟩ ⟨46209553665042307,50031545098999707⟩ 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i t H ⟨539687975295789739,584325558976905216⟩ ⟨782562848906,847288609443⟩ ⟨46209553665042307,50031545098999707⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i t H ⟨8883752679766085,9618527719784448⟩ ⟨7043065640156,7625597484987⟩ ⟨782562848906,847288609443⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i t H ⟨2118051691,2293235712⟩ ⟨357824807,387420489⟩ ⟨7043065640156,7625597484987⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i t H ⟨1737067148629,1880739938304⟩ ⟨357824807,387420489⟩ ⟨1711464956023364,1853020188851841⟩ 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i t H ⟨18973405442091691,20542695432781824⟩ ⟨21129196987943,22876792454961⟩ ⟨1711464956023364,1853020188851841⟩ 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i t H ⟨312319431145541,338151365148672⟩ ⟨782562851410,847288609443⟩ ⟨21129196987943,22876792454961⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i t H ⟨1110469088520875,1202315964973056⟩ ⟨782562851410,847288609443⟩ ⟨570488318676199,617673396283947⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i t H ⟨101666481493,110075314176⟩ ⟨4417591,4782969⟩ ⟨570488318676199,617673396283947⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i t H ⟨1219997922901,1320903770112⟩ ⟨4417591,4782969⟩ ⟨190162795491083,205891132094649⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i t H ⟨13325630645873323,14427791579676672⟩ ⟨28983812756,31381059609⟩ ⟨190162795491083,205891132094649⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i t H ⟨219351944788037,237494511599616⟩ ⟨86951438269,94143178827⟩ ⟨28983812756,31381059609⟩ 43
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i t H ⟨52297579,56623104⟩ ⟨490844,531441⟩ ⟨86951438269,94143178827⟩ 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.symm.trans (p2.trans (p3.symm.trans (p4.symm.trans (p5.symm.trans (p6.trans (p7.symm.trans (p8.symm.trans (p9.trans (p10.symm.trans (p11.trans (p12.symm.trans (p13.symm.trans p14.symm))))))))))))))

private theorem block30 (i : Inv P) (t : ℕ) (H : JumpAt P t) :
    P (490844+531441*t) ↔ P (490835+531441*t) := by
  have p0 := arm i t H ⟨557840453,603979776⟩ ⟨490844,531441⟩ ⟨1073473802,1162261467⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i t H ⟨33888807595,36691771392⟩ ⟨1073473802,1162261467⟩ ⟨28983792575,31381059609⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i t H ⟨3102613,3359232⟩ ⟨163615,177147⟩ ⟨28983792575,31381059609⟩ 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i t H ⟨726341,786432⟩ ⟨163615,177147⟩ ⟨1073453471,1162261467⟩ 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i t H ⟨40163751793,43486543872⟩ ⟨1073453471,1162261467⟩ ⟨86949730442,94143178827⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i t H ⟨13013055580843,14089640214528⟩ ⟨86949730442,94143178827⟩ ⟨63386353489895,68630377364883⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i t H ⟨1191380821,1289945088⟩ ⟨4417505,4782969⟩ ⟨63386353489895,68630377364883⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i t H ⟨642620078869,695784701952⟩ ⟨4417505,4782969⟩ ⟨1711431677881262,1853020188851841⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i t H ⟨7019124914793131,7599824371187712⟩ ⟨1073453548,1162261467⟩ ⟨1711431677881262,1853020188851841⟩ 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i t H ⟨481965058645,521838526464⟩ ⟨1073453548,1162261467⟩ ⟨7042928708156,7625597484987⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i t H ⟨5264343680559787,5699868278390784⟩ ⟨782547634244,847288609443⟩ ⟨7042928708156,7625597484987⟩ 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i t H ⟨126344248333052587,136796838681378816⟩ ⟨782547634244,847288609443⟩ ⟨46208655254069111,50031545098999707⟩ 49
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i t H ⟨11567161407445,12524124635136⟩ ⟨9661081906,10460353203⟩ ⟨46208655254069111,50031545098999707⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i t H ⟨41127685008043,44530220924928⟩ ⟨9661081906,10460353203⟩ ⟨21128786126356,22876792454961⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i t H ⟨3765352021,4076863488⟩ ⟨490835,531441⟩ ⟨21128786126356,22876792454961⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.trans (p2.symm.trans (p3.trans (p4.trans (p5.trans (p6.symm.trans (p7.trans (p8.symm.trans (p9.trans (p10.symm.trans (p11.trans (p12.symm.trans (p13.trans p14.symm))))))))))))))

private theorem block45 (i : Inv P) (t : ℕ) (H : JumpAt P t) :
    P (490835+531441*t) ↔ P (3220236113+3486784401*t) := by
  have p0 := arm i t H ⟨6537067,7077888⟩ ⟨490835,531441⟩ ⟨3220359413,3486784401⟩ 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i t H ⟨27418446264389,29686813949952⟩ ⟨3220359413,3486784401⟩ ⟨9661078238,10460353203⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i t H ⟨1665670610561707,1803473947459584⟩ ⟨9661078238,10460353203⟩ ⟨63386334318539,68630377364883⟩ 38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i t H ⟨152496698965,165112971264⟩ ⟨1472501,1594323⟩ ⟨63386334318539,68630377364883⟩ 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i t H ⟨69728533,75497472⟩ ⟨1472501,1594323⟩ ⟨2347635895580,2541865828329⟩ 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i t H ⟨761621523115,824633720832⟩ ⟨39757421,43046721⟩ ⟨2347635895580,2541865828329⟩ 38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i t H ⟨5950168205,6442450944⟩ ⟨18179,19683⟩ ⟨39757421,43046721⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i t H ⟨4902613,5308416⟩ ⟨18179,19683⟩ ⟨9660709259,10460353203⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i t H ⟨53549607595,57982058496⟩ ⟨357804053,387420489⟩ ⟨9660709259,10460353203⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i t H ⟨15422287142029,16698832846848⟩ ⟨357804053,387420489⟩ ⟨86946384197,94143178827⟩ 36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i t H ⟨92533722852011,100192997081088⟩ ⟨86946384197,94143178827⟩ ⟨260839152589,282429536481⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i t H ⟨8471715349,9172942848⟩ ⟨4417334,4782969⟩ ⟨260839152589,282429536481⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i t H ⟨5361006805,5804752896⟩ ⟨4417334,4782969⟩ ⟨570455166666539,617673396283947⟩ 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i t H ⟨58556490328747,63403380965376⟩ ⟨28982125015,31381059609⟩ ⟨570455166666539,617673396283947⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i t H ⟨208200854503117,225434243432448⟩ ⟨3220236113,3486784401⟩ ⟨28982125015,31381059609⟩ 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.trans (p2.trans (p3.symm.trans (p4.trans (p5.symm.trans (p6.symm.trans (p7.trans (p8.symm.trans (p9.trans (p10.trans (p11.symm.trans (p12.trans (p13.symm.trans p14.symm))))))))))))))

private theorem block60 (i : Inv P) (t : ℕ) (H : JumpAt P t) :
    P (3220236113+3486784401*t) ↔ P (63381575257798+68630377364883*t) := by
  have p0 := arm i t H ⟨13324854689147563,14427791579676672⟩ ⟨3220236113,3486784401⟩ ⟨1711365500128832,1853020188851841⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i t H ⟨1219926881941,1320903770112⟩ ⟨9660708341,10460353203⟩ ⟨1711365500128832,1853020188851841⟩ 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i t H ⟨1882603213,2038431744⟩ ⟨54535,59049⟩ ⟨9660708341,10460353203⟩ 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i t H ⟨51067,55296⟩ ⟨54535,59049⟩ ⟨1073372512,1162261467⟩ 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i t H ⟨32164856341,34828517376⟩ ⟨1073372512,1162261467⟩ ⟨7042397038351,7625597484987⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i t H ⟨351326004193963,380420285792256⟩ ⟨28981057771,31381059609⟩ ⟨7042397038351,7625597484987⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i t H ⟨5783144101957,6262062317568⟩ ⟨357790837,387420489⟩ ⟨28981057771,31381059609⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i t H ⟨642571565125,695784701952⟩ ⟨357790837,387420489⟩ ⟨9660352564,10460353203⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i t H ⟨39036222581419,42268920643584⟩ ⟨9660352564,10460353203⟩ ⟨190144719515267,205891132094649⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i t H ⟨3573872917,3869835264⟩ ⟨119263616,129140163⟩ ⟨190144719515267,205891132094649⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i t H ⟨32164856917,34828517376⟩ ⟨119263616,129140163⟩ ⟨190144723440541,205891132094649⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i t H ⟨351326010485419,380420285792256⟩ ⟨28981058290,31381059609⟩ ⟨190144723440541,205891132094649⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i t H ⟨361446512845,391378894848⟩ ⟨357790844,387420489⟩ ⟨28981058290,31381059609⟩ 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i t H ⟨20080361869,21743271936⟩ ⟨4417171,4782969⟩ ⟨357790844,387420489⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i t H ⟨28590984277,30958682112⟩ ⟨4417171,4782969⟩ ⟨63381575257798,68630377364883⟩ 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.symm.trans (p2.symm.trans (p3.trans (p4.trans (p5.symm.trans (p6.symm.trans (p7.trans (p8.trans (p9.symm.trans (p10.trans (p11.symm.trans (p12.symm.trans (p13.symm.trans p14))))))))))))))

private theorem block75 (i : Inv P) (t : ℕ) (H : JumpAt P t) :
    P (63381575257798+68630377364883*t) ↔ P (260829603029+282429536481*t) := by
  have p0 := arm i t H ⟨312289790929579,338151365148672⟩ ⟨782488583432,847288609443⟩ ⟨63381575257798,68630377364883⟩ 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i t H ⟨2631973217381035,2849934139195392⟩ ⟨782488583432,847288609443⟩ ⟨46205168362920755,50031545098999707⟩ 45
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i t H ⟨240964344853,260919263232⟩ ⟨9660352895,10460353203⟩ ⟨46205168362920755,50031545098999707⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i t H ⟨114363937141,123834728448⟩ ⟨9660352895,10460353203⟩ ⟨21127191758696,22876792454961⟩ 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i t H ⟨1249159164078763,1352605460594688⟩ ⟨782488583657,847288609443⟩ ⟨21127191758696,22876792454961⟩ 36
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i t H ⟨568506215118547627,615585774066204672⟩ ⟨782488583657,847288609443⟩ ⟨46205168376269605,50031545098999707⟩ 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i t H ⟨52048298503285,56358560858112⟩ ⟨260829527888,282429536481⟩ ⟨46205168376269605,50031545098999707⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i t H ⟨17349432834325,18786186952704⟩ ⟨260829527888,282429536481⟩ ⟨415846515383949647,450283905890997363⟩ 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i t H ⟨189502071705053867,205195258022068224⟩ ⟨260829527885,282429536481⟩ ⟨415846515383949647,450283905890997363⟩ 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i t H ⟨1480484935195789,1603087953297408⟩ ⟨86943175973,94143178827⟩ ⟨260829527885,282429536481⟩ 41
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i t H ⟨30843436149419,33397665693696⟩ ⟨86943175973,94143178827⟩ ⟨782488583639,847288609443⟩ 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i t H ⟨2823800917,3057647616⟩ ⟨13251518,14348907⟩ ⟨782488583639,847288609443⟩ 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i t H ⟨22590413845,24461180928⟩ ⟨13251518,14348907⟩ ⟨2347466427293,2541865828329⟩ 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i t H ⟨246747560290987,267181325549568⟩ ⟨1073372852,1162261467⟩ ⟨2347466427293,2541865828329⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i t H ⟨26024156748941,28179280429056⟩ ⟨1073372852,1162261467⟩ ⟨260829603029,282429536481⟩ 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.symm.trans (p1.trans (p2.symm.trans (p3.trans (p4.symm.trans (p5.trans (p6.symm.trans (p7.trans (p8.symm.trans (p9.symm.trans (p10.trans (p11.symm.trans (p12.trans (p13.symm.trans p14))))))))))))))

private theorem block90 (i : Inv P) (t : ℕ) (H : JumpAt P t) :
    P (260829603029+282429536481*t) ↔ P (190145176801240+205891132094649*t) := by
  have p0 := arm i t H ⟨3331092063857323,3606947894919168⟩ ⟨260829603029,282429536481⟩ ⟨1711303025460007,1853020188851841⟩ 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i t H ⟨304970586901,330225942528⟩ ⟨357790952,387420489⟩ ⟨1711303025460007,1853020188851841⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i t H ⟨2891572980395,3131031158784⟩ ⟨357790952,387420489⟩ ⟨260829603776,282429536481⟩ 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i t H ⟨264731413,286654464⟩ ⟨54533,59049⟩ ⟨260829603776,282429536481⟩ 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i t H ⟨627510037,679477248⟩ ⟨54533,59049⟩ ⟨260828996717,282429536481⟩ 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := arm i t H ⟨6854082964139,7421703487488⟩ ⟨1073370359,1162261467⟩ ⟨260828996717,282429536481⟩ 38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := arm i t H ⟨53547523213,57982058496⟩ ⟨4417163,4782969⟩ ⟨1073370359,1162261467⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := arm i t H ⟨8924585101,9663676416⟩ ⟨4417163,4782969⟩ ⟨357790036,387420489⟩ 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := arm i t H ⟨53547510443,57982058496⟩ ⟨357790036,387420489⟩ ⟨357790034,387420489⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := arm i t H ⟨4902421,5308416⟩ ⟨490799,531441⟩ ⟨357790034,387420489⟩ 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := arm i t H ⟨6693469901,7247757312⟩ ⟨490799,531441⟩ ⟨3220125266,3486784401⟩ 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := arm i t H ⟨4337368495765,4696546738176⟩ ⟨3220125266,3486784401⟩ ⟨570435530415833,617673396283947⟩ 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := arm i t H ⟨47375630289742507,51298814505517056⟩ ⟨9660375797,10460353203⟩ ⟨570435530415833,617673396283947⟩ 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := arm i t H ⟨740244223262413,801543976648704⟩ ⟨9660375797,10460353203⟩ ⟨782490439516,847288609443⟩ 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := arm i t H ⟨208193687792299,225434243432448⟩ ⟨782490439516,847288609443⟩ ⟨190145176801240,205891132094649⟩ 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.trans (p1.symm.trans (p2.trans (p3.symm.trans (p4.trans (p5.symm.trans (p6.symm.trans (p7.trans (p8.trans (p9.symm.trans (p10.trans (p11.trans (p12.symm.trans (p13.trans p14))))))))))))))

private theorem block105 (i : Inv P) (t : ℕ) (H : JumpAt P t) :
    P (190145176801240+205891132094649*t) ↔ P (2020+2187*t) := by
  have p0 := arm i t H ⟨19060701397,20639121408⟩ ⟨490798,531441⟩ ⟨190145176801240,205891132094649⟩ 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 := arm i t H ⟨1115578069,1207959552⟩ ⟨490798,531441⟩ ⟨9660373651,10460353203⟩ 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := arm i t H ⟨12185087388331,13194139533312⟩ ⟨4417181,4782969⟩ ⟨9660373651,10460353203⟩ 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := arm i t H ⟨1255025323,1358954496⟩ ⟨4417181,4782969⟩ ⟨3220124539,3486784401⟩ 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := arm i t H ⟨114901,124416⟩ ⟨2020,2187⟩ ⟨3220124539,3486784401⟩ 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (p0.symm.trans (p1.trans (p2.symm.trans (p3.trans p4.symm))))

theorem row (i : Inv P) (t : ℕ) (H : JumpAt P t) : Q P (B t) := by
  exact (normal i t).mpr ((block0 i t H).trans ((block15 i t H).trans ((block30 i t H).trans ((block45 i t H).trans ((block60 i t H).trans ((block75 i t H).trans ((block90 i t H).trans (block105 i t H))))))))

#print axioms addr
#print axioms size
#print axioms arm
#print axioms row
end CollatzConjecture.Row314RelayHere
