import Collatz.Community.Ledger.WalletZerothChart
import Collatz.Community.Ledger.WalletMixedPhaseRealization

namespace CollatzConjecture.WalletZerothBook
open WalletZerothChart
structure Entry where
  g : Chart
  trits : ℕ
  gate : Fin 4
  first : ℕ
  step : ℕ
def entries : Vector Entry 27 := #v[
  ⟨⟨11842892496,94143178827,1070511232391548805170,8509857740691213385728,169,256,3233307800639630223671470527508815209317496700299771526650859990219159591129522346⟩,23,2,17289354055,137438953472⟩,
  ⟨⟨681761924335,7625597484987,51297338281360208728114,573767527668661893464064,178,270,54679428372640293805731622279108402089235732249295296318159862464881504194889137979070⟩,27,1,6291274950992,70368744177664⟩,
  ⟨⟨2259979110245,2541865828329,322821772020195423789106,363087263602825104457728,173,263,400581385793029665880701108389417971643469475526334186587283602868878063165552219594⟩,26,3,977578471116,1099511627776⟩,
  ⟨⟨37897174029,282429536481,4567504713386003308594,34039430962764853542912,170,258,11452771925485359295935172911255187649116924919323166120690052032135564945328136702⟩,24,2,73767751106,549755813888⟩,
  ⟨⟨705013947688,7625597484987,50353087526355867312178,544630895404237656686592,173,262,217392679631383681848469567505127474164646234257964070882959056883497974134087308746⟩,27,2,813230475122,8796093022208⟩,
  ⟨⟨681396885257,847288609443,54749614182182348693554,68078861925529707085824,171,259,26215627272975095723101965523873829983441065749419327077333838829023081854039107066⟩,25,2,884236835146,1099511627776⟩,
  ⟨⟨1647472923123,7625597484987,235329665653540247871538,1089261790808475313373184,173,263,398583944101759241409649274137349621153540216463231241919129439127842855083628254666⟩,27,2,3800705482262,17592186044416⟩,
  ⟨⟨159025783363,282429536481,20191724565439638179890,35860470479291368341504,175,266,3219670560384267657085400487880446841505248275280586787388796556546555892449933046810⟩,24,1,2476379773918,4398046511104⟩,
  ⟨⟨1948272295112,7625597484987,278296693909603705462834,1089261790808475313373184,173,263,405937357761657441232282575454698592868678019739787215210741227767406098995843913162⟩,27,2,4494646976616,17592186044416⟩,
  ⟨⟨2146283711514,2541865828329,229935901133374116896818,272315447702118828343296,172,261,102851319690393005153856558256242310032906403409341679653979154172135349585317097966⟩,26,2,3713593173982,4398046511104⟩,
  ⟨⟨1512935436286,2541865828329,170755123092263224512562,286883763834330946732032,177,269,26874406076019835756964166642872109696718317455578760995658088924125257815964407452906⟩,26,1,20941972130640,35184372088832⟩,
  ⟨⟨511406700959,847288609443,54788078575069186334770,90771815900706276114432,172,261,93712582040952213547362767917133131242699085394968030154548157233062760396337541614⟩,25,3,165910885604,274877906944⟩,
  ⟨⟨7703318685,10460353203,783364395977661784114,1063732217586401673216,167,253,395385857438817238375804256528219963265880357249487466601169079851872418355778010⟩,21,2,12651772336,17179869184⟩,
  ⟨⟨3484765519753,7625597484987,497773707315117569908786,1089261790808475313373184,173,263,386139705600393057094423687292605207481768549379828825579478719891658903847570986442⟩,27,2,8039323274714,17592186044416⟩,
  ⟨⟨24039613310,2541865828329,643853620084746002482,68078861925529707085824,172,259,32500594894420066530245588992333379543660724395800114631619099159879574104091816430⟩,26,2,10398595418,1099511627776⟩,
  ⟨⟨1365705085452,2541865828329,195081155283304195137586,363087263602825104457728,173,263,364379964698146220600044855750161495507406444010981702690117874181797477751567439306⟩,26,3,590750544276,1099511627776⟩,
  ⟨⟨1940148203938,7625597484987,277136225878304561340466,1089261790808475313373184,173,263,420078537876846287045038924141908153859327641425471779233071590535796952673181717962⟩,27,2,4475904770034,17592186044416⟩,
  ⟨⟨84882589379,282429536481,10230357196843416854578,34039430962764853542912,170,258,12584066334700466960955680806231952528368894654177931242476481053606833239515161086⟩,24,2,165225980222,549755813888⟩,
  ⟨⟨634411469907,847288609443,50974379193210739662898,68078861925529707085824,171,259,23953038454544880393060949733920300224937126279709796833760980786080545265665058298⟩,25,2,823264682402,1099511627776⟩,
  ⟨⟨17062667515,2541865828329,1925751636248888643634,286883763834330946732032,177,269,23616278177480325681705103905339026844472644619197037444913173342288005128705777226986⟩,26,1,236180539512,35184372088832⟩,
  ⟨⟨148193035211,282429536481,8930380749322107527218,17019715481382426771456,170,257,6815780469137314381073142358820938727536085547620697917428678887708124307261972990⟩,24,2,144230634832,274877906944⟩,
  ⟨⟨9665091309,31381059609,690294412295633408050,2241279404955710521344,173,262,212163757327853306283487083260083501338963057739343364514389556337967199879802947018⟩,22,1,84659986078,274877906944⟩,
  ⟨⟨5246067551935,7625597484987,526301615960035406793010,765023370224882524618752,179,272,378883853865194824820656707790200358729956750851505531138615979483113154374255554017594⟩,27,0,1549136832790712,2251799813685248⟩,
  ⟨⟨60647431424,94143178827,3654724078757081882674,5673238493794142257152,170,257,6868809894569272552870978666397974581251021628942015032512417748089590008551989758⟩,23,3,11067343922,17179869184⟩,
  ⟨⟨7134978439491,7625597484987,1019180386544374781616178,1089261790808475313373184,173,263,403674768943227225902241559664745063110174080270077684967168369724463562407469864394⟩,27,2,16460332239872,17592186044416⟩,
  ⟨⟨2866918593427,7625597484987,409518714740392366481458,1089261790808475313373184,173,263,399715238510974349074669782032326386032792186198086007040915868149314123377815279050⟩,27,2,6613955872842,17592186044416⟩,
  ⟨⟨1734385760630,2541865828329,185808404846011515183154,272315447702118828343296,172,261,105113908508823220483897574046195839791410342879051209897552012215077886173691146734⟩,26,2,3000909473046,4398046511104⟩]
def entry (i:Fin 27) := entries.get i
def tickets : Vector (ℕ×ℕ) 4 := #v[(831932722,339738624), (23660367922,8153726976), (170422476850,61917364224), (833099767858,330225942528)]
def atGate (x:Entry) := tickets.get x.gate
def Shape (i:Fin 27) : Prop :=
  let x:=entry i
  x.g.stride=3^x.trits ∧ x.trits≤27 ∧ x.g.a%27=i.val ∧ 27∣x.g.stride ∧
  x.g.d≤272 ∧ x.g.b=(atGate x).1+(atGate x).2*x.first ∧ x.g.step=(atGate x).2*x.step
theorem shape (i:Fin 27) : Shape i :=by fin_cases i <;> unfold Shape <;> decide +kernel
set_option maxRecDepth 5000
set_option exponentiation.threshold 1200
set_option maxHeartbeats 2000000
theorem geo (i:Fin 27) : Geometry (entry i).g :=by fin_cases i <;> constructor <;> decide +kernel
theorem ticket (i:Fin 27) (n:ℕ) :
    (entry i).g.c n=(atGate (entry i)).1+(atGate (entry i)).2*((entry i).first+(entry i).step*n) :=by
  obtain ⟨_,_,_,_,_,a,s⟩:=shape i
  unfold Chart.c
  rw [a,s];ring
#print axioms geo
#print axioms shape
end CollatzConjecture.WalletZerothBook
namespace CollatzConjecture.WalletZerothRealization
open WalletZerothBook
open WalletWholeCalledExit (Y O)
open WalletZerothChart (Chart)
theorem scope (i:Fin 27) (t bits suffix bound:ℕ) :
    ∃ n, bound≤(entry i).g.v n ∧ (entry i).g.v n%27=i.val ∧
      ∃ U V, Y ((entry i).g.v n)+112=2^199*U ∧ 3^130*U=5+2^(240+t)*V ∧
        V≡suffix [MOD 2^bits] :=by
  let x:=entry i
  obtain ⟨period,_,row,div,_,_,_⟩:=shape i
  obtain ⟨v,large,rem,U,V,head,shell,low⟩:=
    WalletMixedPhaseRealization.physical (240+t) bits suffix x.trits x.g.a (x.g.a+bound)
  have le:x.g.a≤v := (Nat.le_add_right ..).trans large
  change v≡x.g.a [MOD 3^x.trits] at rem
  have step : v≡x.g.a [MOD x.g.stride] :=by rwa [period]
  obtain ⟨n,eq⟩:=(Nat.modEq_iff_exists_eq_add le).mp step.symm
  have id : x.g.v n=v :=eq.symm
  have r : v%27=x.g.a%27 :=step.of_dvd div
  have res : v%27=i.val :=r.trans row
  refine ⟨n,?_,?_,U,V,?_,?_,low⟩
  · change bound≤x.g.v n
    rw [id];exact (Nat.le_add_left ..).trans large
  · convert res using 1;rw [show (entry i).g.v n=v from id]
  · convert head using 1;rw [show (entry i).g.v n=v from id]
  · exact shell
#print axioms scope
end CollatzConjecture.WalletZerothRealization
namespace CollatzConjecture.WalletZerothPage0
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word0 : WalletZerothWord.Word (entry 0).g.e (240+(entry 0).g.d) (entry 0).g.N :=by
  constructor <;> decide +kernel
#print axioms word0
theorem word1 : WalletZerothWord.Word (entry 1).g.e (240+(entry 1).g.d) (entry 1).g.N :=by
  constructor <;> decide +kernel
#print axioms word1
theorem word2 : WalletZerothWord.Word (entry 2).g.e (240+(entry 2).g.d) (entry 2).g.N :=by
  constructor <;> decide +kernel
#print axioms word2
end CollatzConjecture.WalletZerothPage0
namespace CollatzConjecture.WalletZerothPage1
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word3 : WalletZerothWord.Word (entry 3).g.e (240+(entry 3).g.d) (entry 3).g.N :=by
  constructor <;> decide +kernel
#print axioms word3
theorem word4 : WalletZerothWord.Word (entry 4).g.e (240+(entry 4).g.d) (entry 4).g.N :=by
  constructor <;> decide +kernel
#print axioms word4
theorem word5 : WalletZerothWord.Word (entry 5).g.e (240+(entry 5).g.d) (entry 5).g.N :=by
  constructor <;> decide +kernel
#print axioms word5
end CollatzConjecture.WalletZerothPage1
namespace CollatzConjecture.WalletZerothPage2
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word6 : WalletZerothWord.Word (entry 6).g.e (240+(entry 6).g.d) (entry 6).g.N :=by
  constructor <;> decide +kernel
#print axioms word6
theorem word7 : WalletZerothWord.Word (entry 7).g.e (240+(entry 7).g.d) (entry 7).g.N :=by
  constructor <;> decide +kernel
#print axioms word7
theorem word8 : WalletZerothWord.Word (entry 8).g.e (240+(entry 8).g.d) (entry 8).g.N :=by
  constructor <;> decide +kernel
#print axioms word8
end CollatzConjecture.WalletZerothPage2
namespace CollatzConjecture.WalletZerothPage3
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word9 : WalletZerothWord.Word (entry 9).g.e (240+(entry 9).g.d) (entry 9).g.N :=by
  constructor <;> decide +kernel
#print axioms word9
theorem word10 : WalletZerothWord.Word (entry 10).g.e (240+(entry 10).g.d) (entry 10).g.N :=by
  constructor <;> decide +kernel
#print axioms word10
theorem word11 : WalletZerothWord.Word (entry 11).g.e (240+(entry 11).g.d) (entry 11).g.N :=by
  constructor <;> decide +kernel
#print axioms word11
end CollatzConjecture.WalletZerothPage3
namespace CollatzConjecture.WalletZerothPage4
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word12 : WalletZerothWord.Word (entry 12).g.e (240+(entry 12).g.d) (entry 12).g.N :=by
  constructor <;> decide +kernel
#print axioms word12
theorem word13 : WalletZerothWord.Word (entry 13).g.e (240+(entry 13).g.d) (entry 13).g.N :=by
  constructor <;> decide +kernel
#print axioms word13
theorem word14 : WalletZerothWord.Word (entry 14).g.e (240+(entry 14).g.d) (entry 14).g.N :=by
  constructor <;> decide +kernel
#print axioms word14
end CollatzConjecture.WalletZerothPage4
namespace CollatzConjecture.WalletZerothPage5
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word15 : WalletZerothWord.Word (entry 15).g.e (240+(entry 15).g.d) (entry 15).g.N :=by
  constructor <;> decide +kernel
#print axioms word15
theorem word16 : WalletZerothWord.Word (entry 16).g.e (240+(entry 16).g.d) (entry 16).g.N :=by
  constructor <;> decide +kernel
#print axioms word16
theorem word17 : WalletZerothWord.Word (entry 17).g.e (240+(entry 17).g.d) (entry 17).g.N :=by
  constructor <;> decide +kernel
#print axioms word17
end CollatzConjecture.WalletZerothPage5
namespace CollatzConjecture.WalletZerothPage6
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word18 : WalletZerothWord.Word (entry 18).g.e (240+(entry 18).g.d) (entry 18).g.N :=by
  constructor <;> decide +kernel
#print axioms word18
theorem word19 : WalletZerothWord.Word (entry 19).g.e (240+(entry 19).g.d) (entry 19).g.N :=by
  constructor <;> decide +kernel
#print axioms word19
theorem word20 : WalletZerothWord.Word (entry 20).g.e (240+(entry 20).g.d) (entry 20).g.N :=by
  constructor <;> decide +kernel
#print axioms word20
end CollatzConjecture.WalletZerothPage6
namespace CollatzConjecture.WalletZerothPage7
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word21 : WalletZerothWord.Word (entry 21).g.e (240+(entry 21).g.d) (entry 21).g.N :=by
  constructor <;> decide +kernel
#print axioms word21
theorem word22 : WalletZerothWord.Word (entry 22).g.e (240+(entry 22).g.d) (entry 22).g.N :=by
  constructor <;> decide +kernel
#print axioms word22
theorem word23 : WalletZerothWord.Word (entry 23).g.e (240+(entry 23).g.d) (entry 23).g.N :=by
  constructor <;> decide +kernel
#print axioms word23
end CollatzConjecture.WalletZerothPage7
namespace CollatzConjecture.WalletZerothPage8
open WalletZerothBook
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
theorem word24 : WalletZerothWord.Word (entry 24).g.e (240+(entry 24).g.d) (entry 24).g.N :=by
  constructor <;> decide +kernel
#print axioms word24
theorem word25 : WalletZerothWord.Word (entry 25).g.e (240+(entry 25).g.d) (entry 25).g.N :=by
  constructor <;> decide +kernel
#print axioms word25
theorem word26 : WalletZerothWord.Word (entry 26).g.e (240+(entry 26).g.d) (entry 26).g.N :=by
  constructor <;> decide +kernel
#print axioms word26
end CollatzConjecture.WalletZerothPage8
namespace CollatzConjecture.WalletZerothMesh
open WalletZerothBook
open WalletWholeCalledExit (Y O)
theorem sign (i:Fin 27) : WalletZerothWord.Word (entry i).g.e (240+(entry i).g.d) (entry i).g.N :=by
  fin_cases i
  · exact WalletZerothPage0.word0
  · exact WalletZerothPage0.word1
  · exact WalletZerothPage0.word2
  · exact WalletZerothPage1.word3
  · exact WalletZerothPage1.word4
  · exact WalletZerothPage1.word5
  · exact WalletZerothPage2.word6
  · exact WalletZerothPage2.word7
  · exact WalletZerothPage2.word8
  · exact WalletZerothPage3.word9
  · exact WalletZerothPage3.word10
  · exact WalletZerothPage3.word11
  · exact WalletZerothPage4.word12
  · exact WalletZerothPage4.word13
  · exact WalletZerothPage4.word14
  · exact WalletZerothPage5.word15
  · exact WalletZerothPage5.word16
  · exact WalletZerothPage5.word17
  · exact WalletZerothPage6.word18
  · exact WalletZerothPage6.word19
  · exact WalletZerothPage6.word20
  · exact WalletZerothPage7.word21
  · exact WalletZerothPage7.word22
  · exact WalletZerothPage7.word23
  · exact WalletZerothPage8.word24
  · exact WalletZerothPage8.word25
  · exact WalletZerothPage8.word26
theorem member (W:ℕ→ℕ) (cover:∀ i:Fin 27,∀ n,W ((entry i).g.c n)≤(entry i).g.c n)
    (floor:∀ v,O v≤W (O v)) (i:Fin 27) {n U V t:ℕ}
    (head:Y ((entry i).g.v n)+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V) :
    WalletBoundedPaid.Bounded W (O ((entry i).g.v n)/288) (240+(entry i).g.d+t) :=
  (geo i).bounded (sign i) W (cover i n) (floor _) head shell

theorem cofinal (W:ℕ→ℕ) (cover:∀ i:Fin 27,∀ n,W ((entry i).g.c n)≤(entry i).g.c n)
    (floor:∀ v,O v≤W (O v)) (i:Fin 27) (t bits suffix bound:ℕ) :
    ∃ v≥bound, v%27=i.val ∧ ∃ U V H, Y v+112=2^199*U ∧
        3^130*U=5+2^(240+t)*V ∧ V≡suffix [MOD 2^bits] ∧ H≤512+t ∧ WalletBoundedPaid.Bounded W (O v/288) H :=by
  obtain ⟨n,large,row,U,V,head,shell,low⟩:=WalletZerothRealization.scope i t bits suffix bound
  have cap:240+(entry i).g.d+t≤512+t:=by
    have h:=(shape i).2.2.2.2.1
    omega
  exact ⟨(entry i).g.v n,large,row,U,V,240+(entry i).g.d+t,head,shell,low,cap,
    member W cover floor i head shell⟩
#print axioms member
#print axioms cofinal
end CollatzConjecture.WalletZerothMesh
