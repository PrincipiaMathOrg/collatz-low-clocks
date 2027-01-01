import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths12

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


abbrev buyer96 (n : ℕ) : ℕ := 19081364054349052306+37396835774521933824*n
private def b96 : Form := ⟨19081364054349052306,37396835774521933824⟩
private def g96_0 : Form := ⟨18736587694672872959939122,36721121770794361181700096⟩
private theorem g96_0_ticket (n : ℕ) : Ticket (value g96_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_1 : Form := ⟨4796566449836255477795784754,9400607173323356462515224576⟩
private theorem g96_1_ticket (n : ℕ) : Ticket (value g96_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_2 : Form := ⟨1280528665257799161444376882,2509659166022727122011815936⟩
private theorem g96_2_ticket (n : ℕ) : Ticket (value g96_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_3 : Form := ⟨94853975204281419362635570,185900678964646453482356736⟩
private theorem g96_3_ticket (n : ℕ) : Ticket (value g96_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g96_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨837590740382948798,1641562064176545792⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g96_4 : Form := ⟨2023551471024670279729975858,3965881151245791007623610368⟩
private theorem g96_4_ticket (n : ℕ) : Ticket (value g96_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_5 : Form := ⟨4263614622076671535617294130,8356095265176316855569088512⟩
private theorem g96_5_ticket (n : ℕ) : Ticket (value g96_5 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_5) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_6 : Form := ⟨1798712418688595804088545842,3525227689996258673443209216⟩
private theorem g96_6_ticket (n : ℕ) : Ticket (value g96_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_7 : Form := ⟨9105981619611016258178385970,17846465180606059534306246656⟩
private theorem g96_7_ticket (n : ℕ) : Ticket (value g96_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_8 : Form := ⟨2131807311038335767796021042,4178047632588158427784544256⟩
private theorem g96_8_ticket (n : ℕ) : Ticket (value g96_8 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_8) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_9 : Form := ⟨6070654413074010839809466674,11897643453737373022870831104⟩
private theorem g96_9_ticket (n : ℕ) : Ticket (value g96_9 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_9) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_10 : Form := ⟨10792274512131574826833617202,21151366139977552040659255296⟩
private theorem g96_10_ticket (n : ℕ) : Ticket (value g96_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_11 : Form := ⟨2131807311038335768267458610,4178047632588158427784544256⟩
private theorem g96_11_ticket (n : ℕ) : Ticket (value g96_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:261:9. -/
theorem pay96 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer96 n)) : Q P (buyer96 n) := by
  apply transfer inv low (by constructor <;> unfold buyer96 <;> omega) (by unfold buyer96; omega)
  intro budget
  have paid0 : Q P (value g96_0 n) :=
    cheap (x:=buyer96 n) low (g96_0_ticket n)
      (by unfold buyer96 g96_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g96_0 ⟨502469572773245138891,984770902183611232881⟩ ⟨4522226154959206250756,8862938119652501095929⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g96_1 n) :=
    cheap (x:=buyer96 n) low (g96_1_ticket n)
      (by unfold buyer96 g96_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g96_1 ⟨502469572773245138891,984770902183611232881⟩ ⟨2067776019642984112,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g96_2 n) :=
    cheap (x:=buyer96 n) low (g96_2_ticket n)
      (by unfold buyer96 g96_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g96_2 ⟨55829952530360570990,109418989131512359209⟩ ⟨2067776019642984112,4052555153018976267⟩
    72 72 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g96_3 n) :=
    cheap (x:=buyer96 n) low (g96_3_ticket n)
      (by unfold buyer96 g96_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g96_3 ⟨6203328058928952332,12157665459056928801⟩ ⟨55829952530360570990,109418989131512359209⟩
    73 73 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g96_4 n) :=
    cheap (x:=buyer96 n) low (g96_4_ticket n)
      (by unfold buyer96 g96_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g96_4 ⟨18609984176786856998,36472996377170786403⟩ ⟨6203328058928952332,12157665459056928801⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g96_5 n) :=
    cheap (x:=buyer96 n) low (g96_5_ticket n)
      (by unfold buyer96 g96_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g96_5 ⟨18609984176786856998,36472996377170786403⟩ ⟨3296702866965261356039810,6461081889226673298932241⟩
    88 88 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g96_6 n) :=
    cheap (x:=buyer96 n) low (g96_6_ticket n)
      (by unfold buyer96 g96_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g96_6 ⟨3296702866965261356039810,6461081889226673298932241⟩ ⟨55829952530360570987,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g96_7 n) :=
    cheap (x:=buyer96 n) low (g96_7_ticket n)
      (by unfold buyer96 g96_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g96_7 ⟨55829952530360570987,109418989131512359209⟩ ⟨167489857591081712954,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g96_8 n) :=
    cheap (x:=buyer96 n) low (g96_8_ticket n)
      (by unfold buyer96 g96_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g96_8 ⟨55829952530360570996,109418989131512359209⟩ ⟨167489857591081712954,328256967394537077627⟩
    87 87 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g96_9 n) :=
    cheap (x:=buyer96 n) low (g96_9_ticket n)
      (by unfold buyer96 g96_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g96_9 ⟨55829952530360570996,109418989131512359209⟩ ⟨229752891071442679,450283905890997363⟩
    79 79 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g96_10 n) :=
    cheap (x:=buyer96 n) low (g96_10_ticket n)
      (by unfold buyer96 g96_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g96_10 ⟨229752891071442679,450283905890997363⟩ ⟨4522226154959206250689,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g96_11 n) :=
    cheap (x:=buyer96 n) low (g96_11_ticket n)
      (by unfold buyer96 g96_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g96_11 ⟨4522226154959206250689,8862938119652501095929⟩ ⟨13566678464877618752216,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b96 ⟨13566678464877618752216,26588814358957503287787⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b96) ⟨4522226154959206250756,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b96 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm.trans (edge9.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


abbrev buyer97 (n : ℕ) : ℕ := 20834340731279767954+37396835774521933824*n
private def b97 : Form := ⟨20834340731279767954,37396835774521933824⟩
private def g97_0 : Form := ⟨5891872399971511289355214642,10575683069988776020329627648⟩
private theorem g97_0_ticket (n : ℕ) : Ticket (value g97_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_1 : Form := ⟨1745739970361929270916900146,3133535724441118820838408192⟩
private theorem g97_1_ticket (n : ℕ) : Ticket (value g97_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_2 : Form := ⟨11783744799943022578739519794,21151366139977552040659255296⟩
private theorem g97_2_ticket (n : ℕ) : Ticket (value g97_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_3 : Form := ⟨2327653293815905694569859122,4178047632588158427784544256⟩
private theorem g97_3_ticket (n : ℕ) : Ticket (value g97_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:285:9. -/
theorem pay97 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer97 n)) : Q P (buyer97 n) := by
  apply transfer inv low (by constructor <;> unfold buyer97 <;> omega) (by unfold buyer97; omega)
  intro budget
  have paid0 : Q P (value g97_0 n) :=
    cheap (x:=buyer97 n) low (g97_0_ticket n)
      (by unfold buyer97 g97_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g97_0 ⟨548630708813101915510,984770902183611232881⟩ ⟨60958967645900212835,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g97_1 n) :=
    cheap (x:=buyer97 n) low (g97_1_ticket n)
      (by unfold buyer97 g97_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g97_1 ⟨6773218627322245871,12157665459056928801⟩ ⟨548630708813101915510,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g97_2 n) :=
    cheap (x:=buyer97 n) low (g97_2_ticket n)
      (by unfold buyer97 g97_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g97_2 ⟨6773218627322245871,12157665459056928801⟩ ⟨548630708813101915507,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g97_3 n) :=
    cheap (x:=buyer97 n) low (g97_3_ticket n)
      (by unfold buyer97 g97_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g97_3 ⟨548630708813101915507,984770902183611232881⟩ ⟨14813029137953751718829,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b97 ⟨14813029137953751718829,26588814358957503287787⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b97) ⟨60958967645900212835,109418989131512359209⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b97 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer98 (n : ℕ) : ℕ := 21126503510768220562+37396835774521933824*n
private def b98 : Form := ⟨21126503510768220562,37396835774521933824⟩
private def g98_0 : Form := ⟨5974494923955798602014039858,10575683069988776020329627648⟩
private theorem g98_0_ticket (n : ℕ) : Ticket (value g98_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_1 : Form := ⟨2360294290945500682286925874,4178047632588158427784544256⟩
private theorem g98_1_ticket (n : ℕ) : Ticket (value g98_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:289:9. -/
theorem pay98 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer98 n)) : Q P (buyer98 n) := by
  apply transfer inv low (by constructor <;> unfold buyer98 <;> omega) (by unfold buyer98; omega)
  intro budget
  have paid0 : Q P (value g98_0 n) :=
    cheap (x:=buyer98 n) low (g98_0_ticket n)
      (by unfold buyer98 g98_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g98_0 ⟨185441410495470459422,328256967394537077627⟩ ⟨61813803498490153142,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g98_1 n) :=
    cheap (x:=buyer98 n) low (g98_1_ticket n)
      (by unfold buyer98 g98_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g98_1 ⟨185441410495470459422,328256967394537077627⟩ ⟨5006918083377702404422,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b98 ⟨5006918083377702404422,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b98) ⟨61813803498490153142,109418989131512359209⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b98 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1)).symm.trans hi.symm)


abbrev buyer99 (n : ℕ) : ℕ := 22806439492826823058+37396835774521933824*n
private def b99 : Form := ⟨22806439492826823058,37396835774521933824⟩
private def g99_0 : Form := ⟨6449574436865450649802284850,10575683069988776020329627648⟩
private theorem g99_0_ticket (n : ℕ) : Ticket (value g99_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_1 : Form := ⟨5732955054991511688743522866,9400607173323356462515224576⟩
private theorem g99_1_ticket (n : ℕ) : Ticket (value g99_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_2 : Form := ⟨22931820219966046754764001842,37602428693293425850060898304⟩
private theorem g99_2_ticket (n : ℕ) : Ticket (value g99_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:312:9. -/
theorem pay99 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer99 n)) : Q P (buyer99 n) := by
  apply transfer inv low (by constructor <;> unfold buyer99 <;> omega) (by unfold buyer99; omega)
  intro budget
  have paid0 : Q P (value g99_0 n) :=
    cheap (x:=buyer99 n) low (g99_0_ticket n)
      (by unfold buyer99 g99_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g99_0 ⟨600561986857940789120,984770902183611232881⟩ ⟨200187328952646929708,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g99_1 n) :=
    cheap (x:=buyer99 n) low (g99_1_ticket n)
      (by unfold buyer99 g99_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g99_1 ⟨66729109650882309902,109418989131512359209⟩ ⟨600561986857940789120,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g99_2 n) :=
    cheap (x:=buyer99 n) low (g99_2_ticket n)
      (by unfold buyer99 g99_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g99_2 ⟨600561986857940789122,984770902183611232881⟩ ⟨66729109650882309902,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b99 ⟨600561986857940789122,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b99) ⟨200187328952646929708,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b99 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer100 (n : ℕ) : ℕ := 23171642967187388818+37396835774521933824*n
private def b100 : Form := ⟨23171642967187388818,37396835774521933824⟩
private def g100_0 : Form := ⟨970792976569749598564911154,1566767862220559410419204096⟩
private theorem g100_0_ticket (n : ℕ) : Ticket (value g100_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_1 : Form := ⟨123004720273305009941252146,198517961374844625862262784⟩
private theorem g100_1_ticket (n : ℕ) : Ticket (value g100_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_2 : Form := ⟨13105705183691619581280723250,21151366139977552040659255296⟩
private theorem g100_2_ticket (n : ℕ) : Ticket (value g100_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_3 : Form := ⟨2588781270852665596306393138,4178047632588158427784544256⟩
private theorem g100_3_ticket (n : ℕ) : Ticket (value g100_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:317:9. -/
theorem pay100 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer100 n)) : Q P (buyer100 n) := by
  apply transfer inv low (by constructor <;> unfold buyer100 <;> omega) (by unfold buyer100; omega)
  intro budget
  have paid0 : Q P (value g100_0 n) :=
    cheap (x:=buyer100 n) low (g100_0_ticket n)
      (by unfold buyer100 g100_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g100_0 ⟨67797654466619735282,109418989131512359209⟩ ⟨203392963399859205857,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g100_1 n) :=
    cheap (x:=buyer100 n) low (g100_1_ticket n)
      (by unfold buyer100 g100_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g100_1 ⟨67797654466619735282,109418989131512359209⟩ ⟨7533072718513303922,12157665459056928801⟩
    62 62 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g100_2 n) :=
    cheap (x:=buyer100 n) low (g100_2_ticket n)
      (by unfold buyer100 g100_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g100_2 ⟨7533072718513303922,12157665459056928801⟩ ⟨203392963399859205854,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g100_3 n) :=
    cheap (x:=buyer100 n) low (g100_3_ticket n)
      (by unfold buyer100 g100_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g100_3 ⟨203392963399859205854,328256967394537077627⟩ ⟨49424490106165787022947,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b100 ⟨49424490106165787022947,79766443076872509863361⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b100) ⟨203392963399859205857,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b100 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer101 (n : ℕ) : ℕ := 23609887136420067730+37396835774521933824*n
private def b101 : Form := ⟨23609887136420067730,37396835774521933824⟩
private def g101_0 : Form := ⟨23183286034105002634285618,36721121770794361181700096⟩
private theorem g101_0_ticket (n : ℕ) : Ticket (value g101_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_1 : Form := ⟨5934921224730880674428487730,9400607173323356462515224576⟩
private theorem g101_1_ticket (n : ℕ) : Ticket (value g101_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_2 : Form := ⟨1584432704893363773875495218,2509659166022727122011815936⟩
private theorem g101_2_ticket (n : ℕ) : Ticket (value g101_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_3 : Form := ⟨1251897445841670142321379122,1982940575622895503811805184⟩
private theorem g101_3_ticket (n : ℕ) : Ticket (value g101_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_4 : Form := ⟨312974361460417535593452082,495735143905723875952951296⟩
private theorem g101_4_ticket (n : ℕ) : Ticket (value g101_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_5 : Form := ⟨8450307759431273461014368818,13384848885454544650729684992⟩
private theorem g101_5_ticket (n : ℕ) : Ticket (value g101_5 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_5) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_6 : Form := ⟨11869842449461761349963139890,18801214346646712925030449152⟩
private theorem g101_6_ticket (n : ℕ) : Ticket (value g101_6 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_6) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_7 : Form := ⟨10550971066188232311092425522,16712190530352633711138177024⟩
private theorem g101_7_ticket (n : ℕ) : Ticket (value g101_7 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_7) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_8 : Form := ⟨7511384675050020854297731378,11897643453737373022870831104⟩
private theorem g101_8_ticket (n : ℕ) : Ticket (value g101_8 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_8) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_9 : Form := ⟨13353572755644481519257198898,21151366139977552040659255296⟩
private theorem g101_9_ticket (n : ℕ) : Ticket (value g101_9 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_9) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_10 : Form := ⟨2637742766547058077881993266,4178047632588158427784544256⟩
private theorem g101_10_ticket (n : ℕ) : Ticket (value g101_10 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_10) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:323:9. -/
theorem pay101 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer101 n)) : Q P (buyer101 n) := by
  apply transfer inv low (by constructor <;> unfold buyer101 <;> omega) (by unfold buyer101; omega)
  intro budget
  have paid0 : Q P (value g101_0 n) :=
    cheap (x:=buyer101 n) low (g101_0_ticket n)
      (by unfold buyer101 g101_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g101_0 ⟨2558515120203875768,4052555153018976267⟩ ⟨7675545360611627305,12157665459056928801⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g101_1 n) :=
    cheap (x:=buyer101 n) low (g101_1_ticket n)
      (by unfold buyer101 g101_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g101_1 ⟨2558515120203875768,4052555153018976267⟩ ⟨2558515120203875771,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g101_2 n) :=
    cheap (x:=buyer101 n) low (g101_2_ticket n)
      (by unfold buyer101 g101_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g101_2 ⟨16786417703657628914327,26588814358957503287787⟩ ⟨2558515120203875771,4052555153018976267⟩
    72 72 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g101_3 n) :=
    cheap (x:=buyer101 n) low (g101_3_ticket n)
      (by unfold buyer101 g101_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g101_3 ⟨23026636081834881914,36472996377170786403⟩ ⟨16786417703657628914327,26588814358957503287787⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g101_4 n) :=
    cheap (x:=buyer101 n) low (g101_4_ticket n)
      (by unfold buyer101 g101_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g101_4 ⟨5595472567885876305011,8862938119652501095929⟩ ⟨23026636081834881914,36472996377170786403⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g101_5 n) :=
    cheap (x:=buyer101 n) low (g101_5_ticket n)
      (by unfold buyer101 g101_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g101_5 ⟨621719174209541811671,984770902183611232881⟩ ⟨5595472567885876305011,8862938119652501095929⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g101_6 n) :=
    cheap (x:=buyer101 n) low (g101_6_ticket n)
      (by unfold buyer101 g101_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g101_6 ⟨207239724736513937225,328256967394537077627⟩ ⟨621719174209541811671,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g101_7 n) :=
    cheap (x:=buyer101 n) low (g101_7_ticket n)
      (by unfold buyer101 g101_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g101_7 ⟨207239724736513937228,328256967394537077627⟩ ⟨207239724736513937225,328256967394537077627⟩
    89 89 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g101_8 n) :=
    cheap (x:=buyer101 n) low (g101_8_ticket n)
      (by unfold buyer101 g101_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g101_8 ⟨207239724736513937228,328256967394537077627⟩ ⟨23026636081834881920,36472996377170786403⟩
    79 79 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g101_9 n) :=
    cheap (x:=buyer101 n) low (g101_9_ticket n)
      (by unfold buyer101 g101_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g101_9 ⟨23026636081834881920,36472996377170786403⟩ ⟨621719174209541811698,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g101_10 n) :=
    cheap (x:=buyer101 n) low (g101_10_ticket n)
      (by unfold buyer101 g101_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g101_10 ⟨621719174209541811698,984770902183611232881⟩ ⟨1865157522628625435108,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b101 ⟨1865157522628625435108,2954312706550833698643⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b101) ⟨7675545360611627305,12157665459056928801⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b101 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.trans (edge10))))))))))).symm.trans hi.symm)


abbrev buyer102 (n : ℕ) : ℕ := 23902049915908520338+37396835774521933824*n
private def b102 : Form := ⟨23902049915908520338,37396835774521933824⟩
private def g102_0 : Form := ⟨6759408901806528072272879410,10575683069988776020329627648⟩
private theorem g102_0_ticket (n : ℕ) : Ticket (value g102_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g102_1 : Form := ⟨2670383763676653065599060018,4178047632588158427784544256⟩
private theorem g102_1_ticket (n : ℕ) : Ticket (value g102_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:327:9. -/
theorem pay102 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer102 n)) : Q P (buyer102 n) := by
  apply transfer inv low (by constructor <;> unfold buyer102 <;> omega) (by unfold buyer102; omega)
  intro budget
  have paid0 : Q P (value g102_0 n) :=
    cheap (x:=buyer102 n) low (g102_0_ticket n)
      (by unfold buyer102 g102_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g102_0 ⟨69934744098094586051,109418989131512359209⟩ ⟨69934744098094586053,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g102_1 n) :=
    cheap (x:=buyer102 n) low (g102_1_ticket n)
      (by unfold buyer102 g102_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g102_1 ⟨69934744098094586051,109418989131512359209⟩ ⟨1888238090648553823379,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b102 ⟨1888238090648553823379,2954312706550833698643⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b102) ⟨69934744098094586053,109418989131512359209⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b102 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1)).symm.trans hi.symm)


abbrev buyer103 (n : ℕ) : ℕ := 24778538254373878162+37396835774521933824*n
private def b103 : Form := ⟨24778538254373878162,37396835774521933824⟩
private def g103_0 : Form := ⟨7007276473759390010249355058,10575683069988776020329627648⟩
private theorem g103_0_ticket (n : ℕ) : Ticket (value g103_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_1 : Form := ⟨2076230066299078521552201010,3133535724441118820838408192⟩
private theorem g103_1_ticket (n : ℕ) : Ticket (value g103_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_2 : Form := ⟨24914760795588942258575807026,37602428693293425850060898304⟩
private theorem g103_2_ticket (n : ℕ) : Ticket (value g103_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_3 : Form := ⟨7883186032979313761262444850,11897643453737373022870831104⟩
private theorem g103_3_ticket (n : ℕ) : Ticket (value g103_3 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_3) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_4 : Form := ⟨14014552947518780020527800626,21151366139977552040659255296⟩
private theorem g103_4_ticket (n : ℕ) : Ticket (value g103_4 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_4) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_5 : Form := ⟨2768306755065438028750260274,4178047632588158427784544256⟩
private theorem g103_5_ticket (n : ℕ) : Ticket (value g103_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:339:9. -/
theorem pay103 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer103 n)) : Q P (buyer103 n) := by
  apply transfer inv low (by constructor <;> unfold buyer103 <;> omega) (by unfold buyer103; omega)
  intro budget
  have paid0 : Q P (value g103_0 n) :=
    cheap (x:=buyer103 n) low (g103_0_ticket n)
      (by unfold buyer103 g103_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g103_0 ⟨652493264902779662729,984770902183611232881⟩ ⟨217497754967593220912,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g103_1 n) :=
    cheap (x:=buyer103 n) low (g103_1_ticket n)
      (by unfold buyer103 g103_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g103_1 ⟨8055472406207156330,12157665459056928801⟩ ⟨652493264902779662729,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g103_2 n) :=
    cheap (x:=buyer103 n) low (g103_2_ticket n)
      (by unfold buyer103 g103_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g103_2 ⟨8055472406207156330,12157665459056928801⟩ ⟨72499251655864406969,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g103_3 n) :=
    cheap (x:=buyer103 n) low (g103_3_ticket n)
      (by unfold buyer103 g103_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g103_3 ⟨72499251655864406969,109418989131512359209⟩ ⟨2685157468735718777,4052555153018976267⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g103_4 n) :=
    cheap (x:=buyer103 n) low (g103_4_ticket n)
      (by unfold buyer103 g103_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g103_4 ⟨2685157468735718777,4052555153018976267⟩ ⟨652493264902779662725,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g103_5 n) :=
    cheap (x:=buyer103 n) low (g103_5_ticket n)
      (by unfold buyer103 g103_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g103_5 ⟨652493264902779662725,984770902183611232881⟩ ⟨5872439384125016964572,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b103 ⟨5872439384125016964572,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b103) ⟨217497754967593220912,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b103 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths12
