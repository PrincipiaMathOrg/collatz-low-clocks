import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths19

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


abbrev buyer152 (n : ℕ) : ℕ := 4165638132291648747922+4786794979138807529472*n
private def b152 : Form := ⟨4165638132291648747922,4786794979138807529472⟩
private def g152_0 : Form := ⟨4090370266383894125822644786,4700303586661678231257612288⟩
private theorem g152_0_ticket (n : ℕ) : Ticket (value g152_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g152_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g152_1 : Form := ⟨1861572956789825593264372331314,2139160387885137115025686659072⟩
private theorem g152_1_ticket (n : ℕ) : Ticket (value g152_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g152_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g152_2 : Form := ⟨1118204971572697056647411290930,1284945493003636286470049759232⟩
private theorem g152_2_ticket (n : ℕ) : Ticket (value g152_2 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g152_2) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g152_3 : Form := ⟨465393239197456398316201969714,534790096971284278756421664768⟩
private theorem g152_3_ticket (n : ℕ) : Ticket (value g152_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g152_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:28515:15. -/
theorem pay152 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer152 n)) : Q P (buyer152 n) := by
  apply transfer inv low (by constructor <;> unfold buyer152 <;> omega) (by unfold buyer152; omega)
  intro budget
  have paid0 : Q P (value g152_0 n) :=
    cheap (x:=buyer152 n) low (g152_0_ticket n)
      (by unfold buyer152 g152_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g152_0 ⟨856982435969155929679,984770902183611232881⟩ ⟨23138525771167210101326,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g152_1 n) :=
    cheap (x:=buyer152 n) low (g152_1_ticket n)
      (by unfold buyer152 g152_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g152_1 ⟨856982435969155929679,984770902183611232881⟩ ⟨208246731940504890911875,239299329230617529590083⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g152_2 n) :=
    cheap (x:=buyer152 n) low (g152_2_ticket n)
      (by unfold buyer152 g152_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g152_2 ⟨208246731940504890911875,239299329230617529590083⟩ ⟨2570947307907467789036,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g152_3 n) :=
    cheap (x:=buyer152 n) low (g152_3_ticket n)
      (by unfold buyer152 g152_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g152_3 ⟨2570947307907467789036,2954312706550833698643⟩ ⟨208246731940504890911927,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b152 ⟨208246731940504890911927,239299329230617529590083⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b152) ⟨23138525771167210101326,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b152 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer153 (n : ℕ) : ℕ := 4193685759122540198290+4786794979138807529472*n
private def b153 : Form := ⟨4193685759122540198290,4786794979138807529472⟩
private def g153_0 : Form := ⟨4117911107711989896708919858,4700303586661678231257612288⟩
private theorem g153_0_ticket (n : ℕ) : Ticket (value g153_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g153_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g153_1 : Form := ⟨1054185243574269413557534853170,1203277718185389627201948745728⟩
private theorem g153_1_ticket (n : ℕ) : Ticket (value g153_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g153_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g153_2 : Form := ⟨1334203198898684726534479225138,1522898362078383746927466381312⟩
private theorem g153_2_ticket (n : ℕ) : Ticket (value g153_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g153_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g153_3 : Form := ⟨1874107099687590068547725964082,2139160387885137115025686659072⟩
private theorem g153_3_ticket (n : ℕ) : Ticket (value g153_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g153_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g153_4 : Form := ⟨58565846865237189642120464434,66848762121410534844552708096⟩
private theorem g153_4_ticket (n : ℕ) : Ticket (value g153_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g153_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:28707:15. -/
theorem pay153 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer153 n)) : Q P (buyer153 n) := by
  apply transfer inv low (by constructor <;> unfold buyer153 <;> omega) (by unfold buyer153; omega)
  intro budget
  have paid0 : Q P (value g153_0 n) :=
    cheap (x:=buyer153 n) low (g153_0_ticket n)
      (by unfold buyer153 g153_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g153_0 ⟨2588257733922414080243,2954312706550833698643⟩ ⟨209648876447715540499372,239299329230617529590083⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g153_1 n) :=
    cheap (x:=buyer153 n) low (g153_1_ticket n)
      (by unfold buyer153 g153_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g153_1 ⟨2588257733922414080243,2954312706550833698643⟩ ⟨31953799184227334324,36472996377170786403⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g153_2 n) :=
    cheap (x:=buyer153 n) low (g153_2_ticket n)
      (by unfold buyer153 g153_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g153_2 ⟨2588257733922414080239,2954312706550833698643⟩ ⟨31953799184227334324,36472996377170786403⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g153_3 n) :=
    cheap (x:=buyer153 n) low (g153_3_ticket n)
      (by unfold buyer153 g153_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g153_3 ⟨2588257733922414080239,2954312706550833698643⟩ ⟨7764773201767242240716,8862938119652501095929⟩
    96 96 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g153_4 n) :=
    cheap (x:=buyer153 n) low (g153_4_ticket n)
      (by unfold buyer153 g153_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g153_4 ⟨7764773201767242240716,8862938119652501095929⟩ ⟨628946629343146621498106,717897987691852588770249⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b153 ⟨628946629343146621498106,717897987691852588770249⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b153) ⟨209648876447715540499372,239299329230617529590083⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b153 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer154 (n : ℕ) : ℕ := 4626378835544938510738+4786794979138807529472*n
private def b154 : Form := ⟨4626378835544938510738,4786794979138807529472⟩
private def g154_0 : Form := ⟨4542785961950634028819059250,4700303586661678231257612288⟩
private theorem g154_0_ticket (n : ℕ) : Ticket (value g154_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g154_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g154_1 : Form := ⟨1241884112348254577628561002290,1284945493003636286470049759232⟩
private theorem g154_1_ticket (n : ℕ) : Ticket (value g154_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g154_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g154_2 : Form := ⟨2756629822244414367710388720178,2852213850513516153367582212096⟩
private theorem g154_2_ticket (n : ℕ) : Ticket (value g154_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g154_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:31669:15. -/
theorem pay154 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer154 n)) : Q P (buyer154 n) := by
  apply transfer inv low (by constructor <;> unfold buyer154 <;> omega) (by unfold buyer154; omega)
  intro budget
  have paid0 : Q P (value g154_0 n) :=
    cheap (x:=buyer154 n) low (g154_0_ticket n)
      (by unfold buyer154 g154_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g154_0 ⟨77093292201943277524070,79766443076872509863361⟩ ⟨2855307118590491760152,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g154_1 n) :=
    cheap (x:=buyer154 n) low (g154_1_ticket n)
      (by unfold buyer154 g154_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g154_1 ⟨2081518889452468493149318,2153693963075557766310747⟩ ⟨77093292201943277524070,79766443076872509863361⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g154_2 n) :=
    cheap (x:=buyer154 n) low (g154_2_ticket n)
      (by unfold buyer154 g154_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g154_2 ⟨693839629817489497716902,717897987691852588770249⟩ ⟨2081518889452468493149318,2153693963075557766310747⟩
    98 98 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b154 ⟨693839629817489497716902,717897987691852588770249⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b154) ⟨2855307118590491760152,2954312706550833698643⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b154 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer155 (n : ℕ) : ℕ := 4633098579473172920722+4786794979138807529472*n
private def b155 : Form := ⟨4633098579473172920722,4786794979138807529472⟩
private def g155_0 : Form := ⟨1310222675093421208491981840178,1353687432958563330602192338944⟩
private theorem g155_0_ticket (n : ℕ) : Ticket (value g155_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g155_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:31715:15. -/
theorem pay155 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer155 n)) : Q P (buyer155 n) := by
  apply transfer inv low (by constructor <;> unfold buyer155 <;> omega) (by unfold buyer155; omega)
  intro budget
  have paid0 : Q P (value g155_0 n) :=
    cheap (x:=buyer155 n) low (g155_0_ticket n)
      (by unfold buyer155 g155_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g155_0 ⟨231615807060682384035959,239299329230617529590083⟩ ⟨953151469385524214140,984770902183611232881⟩
    89 89 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b155 ⟨231615807060682384035959,239299329230617529590083⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b155) ⟨953151469385524214140,984770902183611232881⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b155 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer156 (n : ℕ) : ℕ := 425954554839455365522+9573589958277615058944*n
private def b156 : Form := ⟨425954554839455365522,9573589958277615058944⟩
private def g156_0 : Form := ⟨418258089304458007652635186,9400607173323356462515224576⟩
private theorem g156_0_ticket (n : ℕ) : Ticket (value g156_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g156_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g156_1 : Form := ⟨4019811509658030744461206834,90347729976818176392425373696⟩
private theorem g156_1_ticket (n : ℕ) : Ticket (value g156_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g156_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g156_2 : Form := ⟨2117431577103818663744409394,47590573814949492091483324416⟩
private theorem g156_2_ticket (n : ℕ) : Ticket (value g156_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g156_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨18697593628069371326,420239888429195722752⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g156_3 : Form := ⟨114341305163606207842189823794,2569890986007272572940099518464⟩
private theorem g156_3_ticket (n : ℕ) : Ticket (value g156_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g156_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g156_4 : Form := ⟨253805205006082962866289021490,5704427701027032306735164424192⟩
private theorem g156_4_ticket (n : ℕ) : Ticket (value g156_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g156_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2915:16. -/
theorem pay156 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer156 n)) : Q P (buyer156 n) := by
  apply transfer inv low (by constructor <;> unfold buyer156 <;> omega) (by unfold buyer156; omega)
  intro budget
  have paid0 : Q P (value g156_0 n) :=
    cheap (x:=buyer156 n) low (g156_0_ticket n)
      (by unfold buyer156 g156_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g156_0 ⟨1622780900707586185,36472996377170786403⟩ ⟨3549021829847490986615,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g156_1 n) :=
    cheap (x:=buyer156 n) low (g156_1_ticket n)
      (by unfold buyer156 g156_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g156_1 ⟨31941196468627418879354,717897987691852588770249⟩ ⟨1622780900707586185,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g156_2 n) :=
    cheap (x:=buyer156 n) low (g156_2_ticket n)
      (by unfold buyer156 g156_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g156_2 ⟨10647065489542472959784,239299329230617529590083⟩ ⟨31941196468627418879354,717897987691852588770249⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g156_3 n) :=
    cheap (x:=buyer156 n) low (g156_3_ticket n)
      (by unfold buyer156 g156_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g156_3 ⟨7761710741876462787665222,174449211009120179071170507⟩ ⟨10647065489542472959784,239299329230617529590083⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g156_4 n) :=
    cheap (x:=buyer156 n) low (g156_4_ticket n)
      (by unfold buyer156 g156_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g156_4 ⟨31941196468627418879512,717897987691852588770249⟩ ⟨7761710741876462787665222,174449211009120179071170507⟩
    99 99 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b156 ⟨31941196468627418879512,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b156) ⟨3549021829847490986615,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b156 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer157 (n : ℕ) : ℕ := 575541897937543100818+9573589958277615058944*n
private def b157 : Form := ⟨575541897937543100818,9573589958277615058944⟩
private def g157_0 : Form := ⟨565142576387635452379435570,9400607173323356462515224576⟩
private theorem g157_0_ticket (n : ℕ) : Ticket (value g157_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g157_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g157_1 : Form := ⟨257202665875972756995107337010,4278320775770274230051373318144⟩
private theorem g157_1_ticket (n : ℕ) : Ticket (value g157_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g157_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g157_2 : Form := ⟨154495851819969841794873971506,2569890986007272572940099518464⟩
private theorem g157_2_ticket (n : ℕ) : Ticket (value g157_2 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g157_2) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g157_3 : Form := ⟨192901999406979567746511064882,3208740581827705672538529988608⟩
private theorem g157_3_ticket (n : ℕ) : Ticket (value g157_3 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g157_3) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g157_4 : Form := ⟨8037583308624148656101132338,133697524242821069689105416192⟩
private theorem g157_4_ticket (n : ℕ) : Ticket (value g157_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g157_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3939:16. -/
theorem pay157 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer157 n)) : Q P (buyer157 n) := by
  apply transfer inv low (by constructor <;> unfold buyer157 <;> omega) (by unfold buyer157; omega)
  intro budget
  have paid0 : Q P (value g157_0 n) :=
    cheap (x:=buyer157 n) low (g157_0_ticket n)
      (by unfold buyer157 g157_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g157_0 ⟨19734043221907917503,328256967394537077627⟩ ⟨43158352526312615579060,717897987691852588770249⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g157_1 n) :=
    cheap (x:=buyer157 n) low (g157_1_ticket n)
      (by unfold buyer157 g157_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g157_1 ⟨19734043221907917503,328256967394537077627⟩ ⟨43158352526312615578970,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g157_2 n) :=
    cheap (x:=buyer157 n) low (g157_2_ticket n)
      (by unfold buyer157 g157_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g157_2 ⟨43158352526312615578970,717897987691852588770249⟩ ⟨1598457500974541317742,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g157_3 n) :=
    cheap (x:=buyer157 n) low (g157_3_ticket n)
      (by unfold buyer157 g157_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g157_3 ⟨4795372502923623953222,79766443076872509863361⟩ ⟨1598457500974541317742,26588814358957503287787⟩
    95 95 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g157_4 n) :=
    cheap (x:=buyer157 n) low (g157_4_ticket n)
      (by unfold buyer157 g157_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g157_4 ⟨4795372502923623953222,79766443076872509863361⟩ ⟨129475057578937846737142,2153693963075557766310747⟩
    92 92 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b157 ⟨129475057578937846737142,2153693963075557766310747⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b157) ⟨43158352526312615579060,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b157 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer158 (n : ℕ) : ℕ := 603589524768434551186+9573589958277615058944*n
private def b158 : Form := ⟨603589524768434551186,9573589958277615058944⟩
private def g158_0 : Form := ⟨592683417715731223265710642,9400607173323356462515224576⟩
private theorem g158_0_ticket (n : ℕ) : Ticket (value g158_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g158_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g158_1 : Form := ⟨151726954935227193156073293874,2406555436370779254403897491456⟩
private theorem g158_1_ticket (n : ℕ) : Ticket (value g158_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g158_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g158_2 : Form := ⟨192029427339896916338879439154,3045796724156767493854932762624⟩
private theorem g158_2_ticket (n : ℕ) : Ticket (value g158_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g158_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g158_3 : Form := ⟨269736808773737232278460969778,4278320775770274230051373318144⟩
private theorem g158_3_ticket (n : ℕ) : Ticket (value g158_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g158_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g158_4 : Form := ⟨8429275274179288508705933362,133697524242821069689105416192⟩
private theorem g158_4_ticket (n : ℕ) : Ticket (value g158_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g158_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:4131:16. -/
theorem pay158 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer158 n)) : Q P (buyer158 n) := by
  apply transfer inv low (by constructor <;> unfold buyer158 <;> omega) (by unfold buyer158; omega)
  intro budget
  have paid0 : Q P (value g158_0 n) :=
    cheap (x:=buyer158 n) low (g158_0_ticket n)
      (by unfold buyer158 g158_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g158_0 ⟨186261602004644403131,2954312706550833698643⟩ ⟨15087189762376196653405,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g158_1 n) :=
    cheap (x:=buyer158 n) low (g158_1_ticket n)
      (by unfold buyer158 g158_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g158_1 ⟨186261602004644403131,2954312706550833698643⟩ ⟨62087200668214801046,984770902183611232881⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g158_2 n) :=
    cheap (x:=buyer158 n) low (g158_2_ticket n)
      (by unfold buyer158 g158_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g158_2 ⟨558784806013933209386,8862938119652501095929⟩ ⟨62087200668214801046,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g158_3 n) :=
    cheap (x:=buyer158 n) low (g158_3_ticket n)
      (by unfold buyer158 g158_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g158_3 ⟨558784806013933209386,8862938119652501095929⟩ ⟨1676354418041799628154,26588814358957503287787⟩
    97 97 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g158_4 n) :=
    cheap (x:=buyer158 n) low (g158_4_ticket n)
      (by unfold buyer158 g158_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g158_4 ⟨1676354418041799628154,26588814358957503287787⟩ ⟨135784707861385769880629,2153693963075557766310747⟩
    92 92 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b158 ⟨135784707861385769880629,2153693963075557766310747⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b158) ⟨15087189762376196653405,239299329230617529590083⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b158 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer159 (n : ℕ) : ℕ := 1036282601190832863634+9573589958277615058944*n
private def b159 : Form := ⟨1036282601190832863634,9573589958277615058944⟩
private def g159_0 : Form := ⟨1017558271954375355375850034,9400607173323356462515224576⟩
private theorem g159_0_ticket (n : ℕ) : Ticket (value g159_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g159_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g159_1 : Form := ⟨278174992595527362776023682866,2569890986007272572940099518464⟩
private theorem g159_1_ticket (n : ℕ) : Ticket (value g159_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g159_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g159_2 : Form := ⟨617469434359277252684702061106,5704427701027032306735164424192⟩
private theorem g159_2_ticket (n : ℕ) : Ticket (value g159_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g159_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7093:16. -/
theorem pay159 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer159 n)) : Q P (buyer159 n) := by
  apply transfer inv low (by constructor <;> unfold buyer159 <;> omega) (by unfold buyer159; omega)
  intro budget
  have paid0 : Q P (value g159_0 n) :=
    cheap (x:=buyer159 n) low (g159_0_ticket n)
      (by unfold buyer159 g159_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g159_0 ⟨25902689841433342689824,239299329230617529590083⟩ ⟨8634229947144447563294,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g159_1 n) :=
    cheap (x:=buyer159 n) low (g159_1_ticket n)
      (by unfold buyer159 g159_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g159_1 ⟨233124208572900084208129,2153693963075557766310747⟩ ⟨25902689841433342689824,239299329230617529590083⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g159_2 n) :=
    cheap (x:=buyer159 n) low (g159_2_ticket n)
      (by unfold buyer159 g159_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g159_2 ⟨233124208572900084208823,2153693963075557766310747⟩ ⟨233124208572900084208129,2153693963075557766310747⟩
    99 99 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b159 ⟨233124208572900084208823,2153693963075557766310747⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b159) ⟨8634229947144447563294,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b159 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths19
