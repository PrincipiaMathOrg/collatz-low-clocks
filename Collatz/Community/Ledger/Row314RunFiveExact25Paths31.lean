import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths31

open ThreeHeightSixGateCertificates (Form value upper)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Ticket cheap)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private unmarked_unshielded from Collatz.Community.Ledger.Row314CrossBranch3247Payment
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 90000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 8192

private theorem transfer {b : ℕ} {P : ℕ → Prop} (inv : Inv P) (low : Below old P b)
    (own : Row314OwnTwoLift.OwnOne b) (phase : b%95551488=69597586)
    (fund : L*b ≤ old b → Q P b) : Q P b := by
  have nd : ¬Discounted b := by
    rintro ⟨_,h,_,_,_,terminal,_⟩
    exact Row314RunFiveNoTerminal.no_terminal phase h terminal
  by_cases held : Shield b
  · exact fund (Row314CriticalOriginal.at_shield own.1 held nd).ge
  · exact unmarked_unshielded (extra:=Extra) inv own held nd low


abbrev buyer248 (n : ℕ) : ℕ := 548845523961785743762+1196698744784701882368*n
private def b248 : Form := ⟨548845523961785743762,1196698744784701882368⟩
private def g248_0 : Form := ⟨538928572467273462121796146,1175075896665419557814403072⟩
private theorem g248_0_ticket (n : ℕ) : Ticket (value g248_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_1 : Form := ⟨137965714551622006303231182898,300819429546347406800487186432⟩
private theorem g248_1_ticket (n : ℕ) : Ticket (value g248_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_2 : Form := ⟨174612857479396601728251142450,380724590519595936731866595328⟩
private theorem g248_2_ticket (n : ℕ) : Ticket (value g248_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_3 : Form := ⟨551862858206488025215972184626,1203277718185389627201948745728⟩
private theorem g248_3_ticket (n : ℕ) : Ticket (value g248_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:7514:14. -/
theorem pay248 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer248 n)) : Q P (buyer248 n) := by
  apply transfer inv low (by constructor <;> unfold buyer248 <;> omega) (by unfold buyer248; omega)
  intro budget
  have paid0 : Q P (value g248_0 n) :=
    cheap (x:=buyer248 n) low (g248_0_ticket n)
      (by unfold buyer248 g248_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g248_0 ⟨50183158194970932233,109418989131512359209⟩ ⟨4064835813792645510814,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g248_1 n) :=
    cheap (x:=buyer248 n) low (g248_1_ticket n)
      (by unfold buyer248 g248_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g248_1 ⟨50183158194970932233,109418989131512359209⟩ ⟨16727719398323644079,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g248_2 n) :=
    cheap (x:=buyer248 n) low (g248_2_ticket n)
      (by unfold buyer248 g248_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g248_2 ⟨451648423754738390090,984770902183611232881⟩ ⟨16727719398323644079,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g248_3 n) :=
    cheap (x:=buyer248 n) low (g248_3_ticket n)
      (by unfold buyer248 g248_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g248_3 ⟨109750566972401428791937,239299329230617529590083⟩ ⟨451648423754738390090,984770902183611232881⟩
    92 92 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b248 ⟨109750566972401428791937,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b248) ⟨4064835813792645510814,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b248 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer249 (n : ℕ) : ℕ := 557172163177206643090+1196698744784701882368*n
private def b249 : Form := ⟨557172163177206643090,1196698744784701882368⟩
private def g249_0 : Form := ⟨157566170804126945502793604914,338421858239640832650548084736⟩
private theorem g249_0_ticket (n : ℕ) : Ticket (value g249_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g249_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g249_1 : Form := ⟨315132341608253891005616300338,676843716479281665301096169472⟩
private theorem g249_1_ticket (n : ℕ) : Ticket (value g249_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g249_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g249_2 : Form := ⟨19695771350515868187852398386,42302732279955104081318510592⟩
private theorem g249_2_ticket (n : ℕ) : Ticket (value g249_2 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g249_2) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:7628:14. -/
theorem pay249 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer249 n)) : Q P (buyer249 n) := by
  apply transfer inv low (by constructor <;> unfold buyer249 <;> omega) (by unfold buyer249; omega)
  intro budget
  have paid0 : Q P (value g249_0 n) :=
    cheap (x:=buyer249 n) low (g249_0_ticket n)
      (by unfold buyer249 g249_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g249_0 ⟨16981498792061282606,36472996377170786403⟩ ⟨1375501402156963891076,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g249_1 n) :=
    cheap (x:=buyer249 n) low (g249_1_ticket n)
      (by unfold buyer249 g249_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g249_1 ⟨16981498792061282606,36472996377170786403⟩ ⟨334246840724142225530981,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g249_2 n) :=
    cheap (x:=buyer249 n) low (g249_2_ticket n)
      (by unfold buyer249 g249_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g249_2 ⟨4126504206470891673224,8862938119652501095929⟩ ⟨334246840724142225530981,717897987691852588770249⟩
    84 84 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b249 ⟨4126504206470891673224,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b249) ⟨1375501402156963891076,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b249 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer250 (n : ℕ) : ℕ := 608446730977430075794+1196698744784701882368*n
private def b250 : Form := ⟨608446730977430075794,1196698744784701882368⟩
private def g250_0 : Form := ⟨597452860289476975255130674,1175075896665419557814403072⟩
private theorem g250_0_ticket (n : ℕ) : Ticket (value g250_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g250_1 : Form := ⟨152947932234106105665364822066,300819429546347406800487186432⟩
private theorem g250_1_ticket (n : ℕ) : Ticket (value g250_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g250_2 : Form := ⟨67976858770713824740048926514,133697524242821069689105416192⟩
private theorem g250_2_ticket (n : ℕ) : Ticket (value g250_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g250_3 : Form := ⟨5664738230892818728330972978,11141460353568422474092118016⟩
private theorem g250_3_ticket (n : ℕ) : Ticket (value g250_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g250_4 : Form := ⟨33988429385356912370073888562,66848762121410534844552708096⟩
private theorem g250_4_ticket (n : ℕ) : Ticket (value g250_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g250_5 : Form := ⟨86033211881684684436749530162,169210929119820416325274042368⟩
private theorem g250_5_ticket (n : ℕ) : Ticket (value g250_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g250_6 : Form := ⟨16994214692678456185036944178,33424381060705267422276354048⟩
private theorem g250_6_ticket (n : ℕ) : Ticket (value g250_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:8330:14. -/
theorem pay250 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer250 n)) : Q P (buyer250 n) := by
  apply transfer inv low (by constructor <;> unfold buyer250 <;> omega) (by unfold buyer250; omega)
  intro budget
  have paid0 : Q P (value g250_0 n) :=
    cheap (x:=buyer250 n) low (g250_0_ticket n)
      (by unfold buyer250 g250_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g250_0 ⟨6181415195025755744,12157665459056928801⟩ ⟨1502083892391258645497,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g250_1 n) :=
    cheap (x:=buyer250 n) low (g250_1_ticket n)
      (by unfold buyer250 g250_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g250_1 ⟨6181415195025755744,12157665459056928801⟩ ⟨18544245585077267230,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g250_2 n) :=
    cheap (x:=buyer250 n) low (g250_2_ticket n)
      (by unfold buyer250 g250_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g250_2 ⟨18544245585077267230,36472996377170786403⟩ ⟨1502083892391258645488,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g250_3 n) :=
    cheap (x:=buyer250 n) low (g250_3_ticket n)
      (by unfold buyer250 g250_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g250_3 ⟨13518755031521327809394,26588814358957503287787⟩ ⟨1502083892391258645488,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g250_4 n) :=
    cheap (x:=buyer250 n) low (g250_4_ticket n)
      (by unfold buyer250 g250_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g250_4 ⟨13518755031521327809394,26588814358957503287787⟩ ⟨3285057472659682657680964,6461081889226673298932241⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g250_5 n) :=
    cheap (x:=buyer250 n) low (g250_5_ticket n)
      (by unfold buyer250 g250_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g250_5 ⟨3285057472659682657680964,6461081889226673298932241⟩ ⟨1095019157553227552560322,2153693963075557766310747⟩
    86 86 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g250_6 n) :=
    cheap (x:=buyer250 n) low (g250_6_ticket n)
      (by unfold buyer250 g250_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g250_6 ⟨4506251677173775936489,8862938119652501095929⟩ ⟨1095019157553227552560322,2153693963075557766310747⟩
    90 90 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b250 ⟨4506251677173775936489,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b250) ⟨1502083892391258645497,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b250 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer251 (n : ℕ) : ℕ := 632404078895483189650+1196698744784701882368*n
private def b251 : Form := ⟨632404078895483189650,1196698744784701882368⟩
private def g251_0 : Form := ⟨211960261606021841198940721714,401092572728463209067316248576⟩
private theorem g251_0_ticket (n : ℕ) : Ticket (value g251_0 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g251_0) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g251_1 : Form := ⟨35326710267670306866473625394,66848762121410534844552708096⟩
private theorem g251_1_ticket (n : ℕ) : Ticket (value g251_1 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g251_1) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g251_2 : Form := ⟨89420735365040464255761364018,169210929119820416325274042368⟩
private theorem g251_2_ticket (n : ℕ) : Ticket (value g251_2 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g251_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g251_3 : Form := ⟨17663355133835153433236812594,33424381060705267422276354048⟩
private theorem g251_3_ticket (n : ℕ) : Ticket (value g251_3 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g251_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:8658:14. -/
theorem pay251 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer251 n)) : Q P (buyer251 n) := by
  apply transfer inv low (by constructor <;> unfold buyer251 <;> omega) (by unfold buyer251; omega)
  intro budget
  have paid0 : Q P (value g251_0 n) :=
    cheap (x:=buyer251 n) low (g251_0_ticket n)
      (by unfold buyer251 g251_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g251_0 ⟨1561227847942325140433,2954312706550833698643⟩ ⟨57823253627493523720,109418989131512359209⟩
    92 92 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g251_1 n) :=
    cheap (x:=buyer251 n) low (g251_1_ticket n)
      (by unfold buyer251 g251_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g251_1 ⟨1561227847942325140433,2954312706550833698643⟩ ⟨10243215910349595246367435,19383245667680019896796723⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g251_2 n) :=
    cheap (x:=buyer251 n) low (g251_2_ticket n)
      (by unfold buyer251 g251_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g251_2 ⟨10243215910349595246367435,19383245667680019896796723⟩ ⟨379378367049985009124720,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g251_3 n) :=
    cheap (x:=buyer251 n) low (g251_3_ticket n)
      (by unfold buyer251 g251_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g251_3 ⟨379378367049985009126859,717897987691852588770249⟩ ⟨379378367049985009124720,717897987691852588770249⟩
    90 90 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b251 ⟨379378367049985009126859,717897987691852588770249⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b251) ⟨57823253627493523720,109418989131512359209⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b251 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer252 (n : ℕ) : ℕ := 758034074075517811090+1196698744784701882368*n
private def b252 : Form := ⟨758034074075517811090,1196698744784701882368⟩
private def g252_0 : Form := ⟨744337347372654419981931058,1175075896665419557814403072⟩
private theorem g252_0_ticket (n : ℕ) : Ticket (value g252_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g252_1 : Form := ⟨11909397557962470719607104818,18801214346646712925030449152⟩
private theorem g252_1_ticket (n : ℕ) : Ticket (value g252_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g252_2 : Form := ⟨203483222337999402062711082802,321236373250909071617512439808⟩
private theorem g252_2_ticket (n : ℕ) : Ticket (value g252_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g252_3 : Form := ⟨451674929605687778407147672114,713053462628379038341895553024⟩
private theorem g252_3_ticket (n : ℕ) : Ticket (value g252_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:10378:14. -/
theorem pay252 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer252 n)) : Q P (buyer252 n) := by
  apply transfer inv low (by constructor <;> unfold buyer252 <;> omega) (by unfold buyer252; omega)
  intro budget
  have paid0 : Q P (value g252_0 n) :=
    cheap (x:=buyer252 n) low (g252_0_ticket n)
      (by unfold buyer252 g252_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g252_0 ⟨23103370132223615531,36472996377170786403⟩ ⟨1871372980710112857827,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g252_1 n) :=
    cheap (x:=buyer252 n) low (g252_1_ticket n)
      (by unfold buyer252 g252_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g252_1 ⟨23103370132223615531,36472996377170786403⟩ ⟨69310110396670846586,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g252_2 n) :=
    cheap (x:=buyer252 n) low (g252_2_ticket n)
      (by unfold buyer252 g252_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g252_2 ⟨1364230902937672273350050,2153693963075557766310747⟩ ⟨69310110396670846586,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g252_3 n) :=
    cheap (x:=buyer252 n) low (g252_3_ticket n)
      (by unfold buyer252 g252_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g252_3 ⟨5614118942130338573480,8862938119652501095929⟩ ⟨1364230902937672273350050,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b252 ⟨5614118942130338573480,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b252) ⟨1871372980710112857827,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b252 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer253 (n : ℕ) : ℕ := 838671001214330730898+1196698744784701882368*n
private def b253 : Form := ⟨838671001214330730898,1196698744784701882368⟩
private def g253_0 : Form := ⟨823517266190929761279971890,1175075896665419557814403072⟩
private theorem g253_0_ticket (n : ℕ) : Ticket (value g253_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_1 : Form := ⟨210820420144878018887724173362,300819429546347406800487186432⟩
private theorem g253_1_ticket (n : ℕ) : Ticket (value g253_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_2 : Form := ⟨93697964508834675061097527090,133697524242821069689105416192⟩
private theorem g253_2_ticket (n : ℕ) : Ticket (value g253_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_3 : Form := ⟨474345945325975542497463276082,676843716479281665301096169472⟩
private theorem g253_3_ticket (n : ℕ) : Ticket (value g253_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_4 : Form := ⟨225129032644945423490062995250,321236373250909071617512439808⟩
private theorem g253_4_ticket (n : ℕ) : Ticket (value g253_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_5 : Form := ⟨499722477380451600326669931058,713053462628379038341895553024⟩
private theorem g253_5_ticket (n : ℕ) : Ticket (value g253_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:11482:14. -/
theorem pay253 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer253 n)) : Q P (buyer253 n) := by
  apply transfer inv low (by constructor <;> unfold buyer253 <;> omega) (by unfold buyer253; omega)
  intro budget
  have paid0 : Q P (value g253_0 n) :=
    cheap (x:=buyer253 n) low (g253_0_ticket n)
      (by unfold buyer253 g253_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g253_0 ⟨690147626627331735553,984770902183611232881⟩ ⟨690147626627331735554,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g253_1 n) :=
    cheap (x:=buyer253 n) low (g253_1_ticket n)
      (by unfold buyer253 g253_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g253_1 ⟨690147626627331735553,984770902183611232881⟩ ⟨25561023208419693910,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g253_2 n) :=
    cheap (x:=buyer253 n) low (g253_2_ticket n)
      (by unfold buyer253 g253_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g253_2 ⟨25561023208419693910,36472996377170786403⟩ ⟨690147626627331735551,984770902183611232881⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g253_3 n) :=
    cheap (x:=buyer253 n) low (g253_3_ticket n)
      (by unfold buyer253 g253_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g253_3 ⟨18633985918937956859903,26588814358957503287787⟩ ⟨690147626627331735551,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g253_4 n) :=
    cheap (x:=buyer253 n) low (g253_4_ticket n)
      (by unfold buyer253 g253_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g253_4 ⟨4528058578301923516950830,6461081889226673298932241⟩ ⟨18633985918937956859903,26588814358957503287787⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g253_5 n) :=
    cheap (x:=buyer253 n) low (g253_5_ticket n)
      (by unfold buyer253 g253_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g253_5 ⟨1509352859433974505655814,2153693963075557766310747⟩ ⟨4528058578301923516950830,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b253 ⟨1509352859433974505655814,2153693963075557766310747⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b253) ⟨690147626627331735554,984770902183611232881⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b253 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer254 (n : ℕ) : ℕ := 907621417173605546386+1196698744784701882368*n
private def b254 : Form := ⟨907621417173605546386,1196698744784701882368⟩
private def g254_0 : Form := ⟨256671888323279577037054451506,338421858239640832650548084736⟩
private theorem g254_0_ticket (n : ℕ) : Ticket (value g254_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g254_1 : Form := ⟨577511748727379048333364528178,761449181039191873463733190656⟩
private theorem g254_1_ticket (n : ℕ) : Ticket (value g254_1 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_1) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:12426:14. -/
theorem pay254 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer254 n)) : Q P (buyer254 n) := by
  apply transfer inv low (by constructor <;> unfold buyer254 <;> omega) (by unfold buyer254; omega)
  intro budget
  have paid0 : Q P (value g254_0 n) :=
    cheap (x:=buyer254 n) low (g254_0_ticket n)
      (by unfold buyer254 g254_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g254_0 ⟨248962452114329674462,328256967394537077627⟩ ⟨6721986207086901210473,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g254_1 n) :=
    cheap (x:=buyer254 n) low (g254_1_ticket n)
      (by unfold buyer254 g254_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g254_1 ⟨248962452114329674462,328256967394537077627⟩ ⟨2240662069028967070157,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b254 ⟨2240662069028967070157,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b254) ⟨6721986207086901210473,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b254 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1)).symm.trans hi.symm)


abbrev buyer255 (n : ℕ) : ℕ := 931578765091658660242+1196698744784701882368*n
private def b255 : Form := ⟨931578765091658660242,1196698744784701882368⟩
private def g255_0 : Form := ⟨526893870579982273350185328946,676843716479281665301096169472⟩
private theorem g255_0_ticket (n : ℕ) : Ticket (value g255_0 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_0) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g255_1 : Form := ⟨250068770607296274265055416114,321236373250909071617512439808⟩
private theorem g255_1_ticket (n : ℕ) : Ticket (value g255_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g255_2 : Form := ⟨555081608512244699494815142450,713053462628379038341895553024⟩
private theorem g255_2_ticket (n : ℕ) : Ticket (value g255_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:12754:14. -/
theorem pay255 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer255 n)) : Q P (buyer255 n) := by
  apply transfer inv low (by constructor <;> unfold buyer255 <;> omega) (by unfold buyer255; omega)
  intro budget
  have paid0 : Q P (value g255_0 n) :=
    cheap (x:=buyer255 n) low (g255_0_ticket n)
      (by unfold buyer255 g255_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g255_0 ⟨255534002731114840567,328256967394537077627⟩ ⟨766602008193344521700,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g255_1 n) :=
    cheap (x:=buyer255 n) low (g255_1_ticket n)
      (by unfold buyer255 g255_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g255_1 ⟨186284287990982718772525,239299329230617529590083⟩ ⟨766602008193344521700,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g255_2 n) :=
    cheap (x:=buyer255 n) low (g255_2_ticket n)
      (by unfold buyer255 g255_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g255_2 ⟨558852863972948156319421,717897987691852588770249⟩ ⟨186284287990982718772525,239299329230617529590083⟩
    96 96 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b255 ⟨558852863972948156319421,717897987691852588770249⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b255) ⟨255534002731114840567,328256967394537077627⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b255 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths31
