import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths23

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


abbrev buyer184 (n : ℕ) : ℕ := 106949319985501174162+149587343098087735296*n
private def b184 : Form := ⟨106949319985501174162,149587343098087735296⟩
private def g184_0 : Form := ⟨105016879667847905189597746,146884487083177444726800384⟩
private theorem g184_0_ticket (n : ℕ) : Ticket (value g184_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_1 : Form := ⟨3982862399254676107933727026,5570730176784211237046059008⟩
private theorem g184_1_ticket (n : ℕ) : Ticket (value g184_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g184_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨105509821554148888797,147573952589676412928⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g184_2 : Form := ⟨47794348791056113295218741810,66848762121410534844552708096⟩
private theorem g184_2_ticket (n : ℕ) : Ticket (value g184_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_3 : Form := ⟨72669629619219737736857834290,101641196223920448441478545408⟩
private theorem g184_3_ticket (n : ℕ) : Ticket (value g184_3 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_383[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g184_3) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_383 (List.getElem_mem (by decide +kernel))
    ⟨2566783679652028180470,3590096234354105647104⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g184_4 : Form := ⟨5974293598882014161901348658,8356095265176316855569088512⟩
private theorem g184_4_ticket (n : ℕ) : Ticket (value g184_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_5 : Form := ⟨15122430672170098347312788530,21151366139977552040659255296⟩
private theorem g184_5_ticket (n : ℕ) : Ticket (value g184_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_6 : Form := ⟨2987146799441007080950674226,4178047632588158427784544256⟩
private theorem g184_6_ticket (n : ℕ) : Ticket (value g184_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1464:11. -/
theorem pay184 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer184 n)) : Q P (buyer184 n) := by
  apply transfer inv low (by constructor <;> unfold buyer184 <;> omega) (by unfold buyer184; omega)
  intro budget
  have paid0 : Q P (value g184_0 n) :=
    cheap (x:=buyer184 n) low (g184_0_ticket n)
      (by unfold buyer184 g184_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g184_0 ⟨8692273199910697726,12157665459056928801⟩ ⟨2112222387578299547330,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g184_1 n) :=
    cheap (x:=buyer184 n) low (g184_1_ticket n)
      (by unfold buyer184 g184_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g184_1 ⟨8692273199910697726,12157665459056928801⟩ ⟨704074129192766515753,984770902183611232881⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g184_2 n) :=
    cheap (x:=buyer184 n) low (g184_2_ticket n)
      (by unfold buyer184 g184_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g184_2 ⟨2112222387578299547258,2954312706550833698643⟩ ⟨704074129192766515753,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g184_3 n) :=
    cheap (x:=buyer184 n) low (g184_3_ticket n)
      (by unfold buyer184 g184_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g184_3 ⟨2112222387578299547258,2954312706550833698643⟩ ⟨234691376397588838585,328256967394537077627⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g184_4 n) :=
    cheap (x:=buyer184 n) low (g184_4_ticket n)
      (by unfold buyer184 g184_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g184_4 ⟨234691376397588838585,328256967394537077627⟩ ⟨513270040181526789983515,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g184_5 n) :=
    cheap (x:=buyer184 n) low (g184_5_ticket n)
      (by unfold buyer184 g184_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g184_5 ⟨513270040181526789983515,717897987691852588770249⟩ ⟨171090013393842263327839,239299329230617529590083⟩
    83 83 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g184_6 n) :=
    cheap (x:=buyer184 n) low (g184_6_ticket n)
      (by unfold buyer184 g184_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g184_6 ⟨234691376397588838592,328256967394537077627⟩ ⟨171090013393842263327839,239299329230617529590083⟩
    87 87 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b184 ⟨234691376397588838592,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b184) ⟨2112222387578299547330,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b184 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer185 (n : ℕ) : ℕ := 107752767629094418834+149587343098087735296*n
private def b185 : Form := ⟨107752767629094418834,149587343098087735296⟩
private def g185_0 : Form := ⟨105805810018392315293110834,146884487083177444726800384⟩
private theorem g185_0_ticket (n : ℕ) : Ticket (value g185_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_1 : Form := ⟨27086287364708432715087743026,37602428693293425850060898304⟩
private theorem g185_1_ticket (n : ℕ) : Ticket (value g185_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_2 : Form := ⟨18057524909805621788694285106,25068285795528950566707265536⟩
private theorem g185_2_ticket (n : ℕ) : Ticket (value g185_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_3 : Form := ⟨1525324041937511674404717106,2117524921331676009197469696⟩
private theorem g185_3_ticket (n : ℕ) : Ticket (value g185_3 n) := by
  let r := Row314JointInterior.b124416_44722[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_3) (r:=r) .b124416_44722Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_4 : Form := ⟨16051133253160552701056815666,22282920707136844948184236032⟩
private theorem g185_4_ticket (n : ℕ) : Ticket (value g185_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_5 : Form := ⟨18057524909805621794417971762,25068285795528950566707265536⟩
private theorem g185_5_ticket (n : ℕ) : Ticket (value g185_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_6 : Form := ⟨60944146570593973610740523314,84605464559910208162637021184⟩
private theorem g185_6_ticket (n : ℕ) : Ticket (value g185_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_7 : Form := ⟨12038349939870414540397217842,16712190530352633711138177024⟩
private theorem g185_7_ticket (n : ℕ) : Ticket (value g185_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1475:11. -/
theorem pay185 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer185 n)) : Q P (buyer185 n) := by
  apply transfer inv low (by constructor <;> unfold buyer185 <;> omega) (by unfold buyer185; omega)
  intro budget
  have paid0 : Q P (value g185_0 n) :=
    cheap (x:=buyer185 n) low (g185_0_ticket n)
      (by unfold buyer185 g185_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g185_0 ⟨26272719482617287830,36472996377170786403⟩ ⟨78818158447851863492,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g185_1 n) :=
    cheap (x:=buyer185 n) low (g185_1_ticket n)
      (by unfold buyer185 g185_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g185_1 ⟨26272719482617287830,36472996377170786403⟩ ⟨78818158447851863510,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g185_2 n) :=
    cheap (x:=buyer185 n) low (g185_2_ticket n)
      (by unfold buyer185 g185_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g185_2 ⟨78818158447851863510,109418989131512359209⟩ ⟨236454475343555590187,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g185_3 n) :=
    cheap (x:=buyer185 n) low (g185_3_ticket n)
      (by unfold buyer185 g185_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g185_3 ⟨78818158447851863396,109418989131512359209⟩ ⟨236454475343555590187,328256967394537077627⟩
    67 67 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g185_4 n) :=
    cheap (x:=buyer185 n) low (g185_4_ticket n)
      (by unfold buyer185 g185_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g185_4 ⟨8757573160872429269,12157665459056928801⟩ ⟨78818158447851863396,109418989131512359209⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g185_5 n) :=
    cheap (x:=buyer185 n) low (g185_5_ticket n)
      (by unfold buyer185 g185_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g185_5 ⟨26272719482617287832,36472996377170786403⟩ ⟨8757573160872429269,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g185_6 n) :=
    cheap (x:=buyer185 n) low (g185_6_ticket n)
      (by unfold buyer185 g185_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g185_6 ⟨26272719482617287832,36472996377170786403⟩ ⟨709363426030666771420,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g185_7 n) :=
    cheap (x:=buyer185 n) low (g185_7_ticket n)
      (by unfold buyer185 g185_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g185_7 ⟨709363426030666771420,984770902183611232881⟩ ⟨57458437508484008485121,79766443076872509863361⟩
    89 89 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b185 ⟨57458437508484008485121,79766443076872509863361⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b185) ⟨78818158447851863492,109418989131512359209⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b185 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer186 (n : ℕ) : ℕ := 109286622221408795026+149587343098087735296*n
private def b186 : Form := ⟨109286622221408795026,149587343098087735296⟩
private def g186_0 : Form := ⟨107311949778522552763454002,146884487083177444726800384⟩
private theorem g186_0_ticket (n : ℕ) : Ticket (value g186_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_1 : Form := ⟨1017476264566732352113594162,1392682544196052809261514752⟩
private theorem g186_1_ticket (n : ℕ) : Ticket (value g186_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_2 : Form := ⟨12376295551703082457324207666,16940199370653408073579757568⟩
private theorem g186_2_ticket (n : ℕ) : Ticket (value g186_2 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g186_2) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨218573244442817590100,299174686196175470592⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g186_3 : Form := ⟨61811683072428990391948972594,84605464559910208162637021184⟩
private theorem g186_3_ticket (n : ℕ) : Ticket (value g186_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_4 : Form := ⟨29336404270703602861859917618,40154546656363633952189054976⟩
private theorem g186_4_ticket (n : ℕ) : Ticket (value g186_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_5 : Form := ⟨65118480932270870536498483762,89131682828547379792736944128⟩
private theorem g186_5_ticket (n : ℕ) : Ticket (value g186_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1496:11. -/
theorem pay186 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer186 n)) : Q P (buyer186 n) := by
  apply transfer inv low (by constructor <;> unfold buyer186 <;> omega) (by unfold buyer186; omega)
  intro budget
  have paid0 : Q P (value g186_0 n) :=
    cheap (x:=buyer186 n) low (g186_0_ticket n)
      (by unfold buyer186 g186_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g186_0 ⟨8882236722708462238,12157665459056928801⟩ ⟨719461174539385441291,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g186_1 n) :=
    cheap (x:=buyer186 n) low (g186_1_ticket n)
      (by unfold buyer186 g186_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g186_1 ⟨8882236722708462238,12157665459056928801⟩ ⟨79940130504376160141,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g186_2 n) :=
    cheap (x:=buyer186 n) low (g186_2_ticket n)
      (by unfold buyer186 g186_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g186_2 ⟨79940130504376160141,109418989131512359209⟩ ⟨6475150570854468971413,8862938119652501095929⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g186_3 n) :=
    cheap (x:=buyer186 n) low (g186_3_ticket n)
      (by unfold buyer186 g186_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g186_3 ⟨719461174539385441273,984770902183611232881⟩ ⟨6475150570854468971413,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g186_4 n) :=
    cheap (x:=buyer186 n) low (g186_4_ticket n)
      (by unfold buyer186 g186_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g186_4 ⟨19425451712563406914274,26588814358957503287787⟩ ⟨719461174539385441273,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g186_5 n) :=
    cheap (x:=buyer186 n) low (g186_5_ticket n)
      (by unfold buyer186 g186_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g186_5 ⟨6475150570854468971609,8862938119652501095929⟩ ⟨19425451712563406914274,26588814358957503287787⟩
    93 93 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b186 ⟨6475150570854468971609,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b186) ⟨719461174539385441291,984770902183611232881⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b186 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer187 (n : ℕ) : ℕ := 116079406844515318162+149587343098087735296*n
private def b187 : Form := ⟨116079406844515318162,149587343098087735296⟩
private def g187_0 : Form := ⟨113981997287670747274973746,146884487083177444726800384⟩
private theorem g187_0_ticket (n : ℕ) : Ticket (value g187_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_1 : Form := ⟨577033861268833158082498354,743602715858585813929426944⟩
private theorem g187_1_ticket (n : ℕ) : Ticket (value g187_1 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g187_1) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨5095392344340864446,6566248256706183168⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g187_2 : Form := ⟨31159828508516990536446627634,40154546656363633952189054976⟩
private theorem g187_2_ticket (n : ℕ) : Ticket (value g187_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_3 : Form := ⟨69165964576340649013414761010,89131682828547379792736944128⟩
private theorem g187_3_ticket (n : ℕ) : Ticket (value g187_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_4 : Form := ⟨1621077294757983961282119730,2089023816294079213892272128⟩
private theorem g187_4_ticket (n : ℕ) : Ticket (value g187_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_5 : Form := ⟨216387697975812434284498738,278851018446969680223535104⟩
private theorem g187_5_ticket (n : ℕ) : Ticket (value g187_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_6 : Form := ⟨7294847826410927825756972338,9400607173323356462515224576⟩
private theorem g187_6_ticket (n : ℕ) : Ticket (value g187_6 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_6) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_7 : Form := ⟨36930167121205322117880684850,47590573814949492091483324416⟩
private theorem g187_7_ticket (n : ℕ) : Ticket (value g187_7 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_7) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_8 : Form := ⟨65653630437698350432293560626,84605464559910208162637021184⟩
private theorem g187_8_ticket (n : ℕ) : Ticket (value g187_8 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_8) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_9 : Form := ⟨12968618358063871690333620274,16712190530352633711138177024⟩
private theorem g187_9_ticket (n : ℕ) : Ticket (value g187_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1589:11. -/
theorem pay187 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer187 n)) : Q P (buyer187 n) := by
  apply transfer inv low (by constructor <;> unfold buyer187 <;> omega) (by unfold buyer187; omega)
  intro budget
  have paid0 : Q P (value g187_0 n) :=
    cheap (x:=buyer187 n) low (g187_0_ticket n)
      (by unfold buyer187 g187_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g187_0 ⟨254726591692665564515,328256967394537077627⟩ ⟨2292539325233990080697,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g187_1 n) :=
    cheap (x:=buyer187 n) low (g187_1_ticket n)
      (by unfold buyer187 g187_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g187_1 ⟨254726591692665564515,328256967394537077627⟩ ⟨2292539325233990080643,2954312706550833698643⟩
    75 75 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g187_2 n) :=
    cheap (x:=buyer187 n) low (g187_2_ticket n)
      (by unfold buyer187 g187_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g187_2 ⟨6877617975701970241894,8862938119652501095929⟩ ⟨2292539325233990080643,2954312706550833698643⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g187_3 n) :=
    cheap (x:=buyer187 n) low (g187_3_ticket n)
      (by unfold buyer187 g187_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g187_3 ⟨2292539325233990080693,2954312706550833698643⟩ ⟨6877617975701970241894,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g187_4 n) :=
    cheap (x:=buyer187 n) low (g187_4_ticket n)
      (by unfold buyer187 g187_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g187_4 ⟨764179775077996693559,984770902183611232881⟩ ⟨2292539325233990080693,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g187_5 n) :=
    cheap (x:=buyer187 n) low (g187_5_ticket n)
      (by unfold buyer187 g187_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g187_5 ⟨764179775077996693559,984770902183611232881⟩ ⟨61898561781317732178116,79766443076872509863361⟩
    72 72 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g187_6 n) :=
    cheap (x:=buyer187 n) low (g187_6_ticket n)
      (by unfold buyer187 g187_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g187_6 ⟨254726591692665564521,328256967394537077627⟩ ⟨61898561781317732178116,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g187_7 n) :=
    cheap (x:=buyer187 n) low (g187_7_ticket n)
      (by unfold buyer187 g187_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g187_7 ⟨254726591692665564521,328256967394537077627⟩ ⟨254726591692665564530,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g187_8 n) :=
    cheap (x:=buyer187 n) low (g187_8_ticket n)
      (by unfold buyer187 g187_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g187_8 ⟨254726591692665564530,328256967394537077627⟩ ⟨185695685343953196535718,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g187_9 n) :=
    cheap (x:=buyer187 n) low (g187_9_ticket n)
      (by unfold buyer187 g187_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g187_9 ⟨185695685343953196535718,239299329230617529590083⟩ ⟨1671261168095578768824467,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b187 ⟨1671261168095578768824467,2153693963075557766310747⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b187) ⟨2292539325233990080697,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b187 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.trans (edge8.trans (edge9)))))))))).symm.trans hi.symm)


abbrev buyer188 (n : ℕ) : ℕ := 118635831165039278482+149587343098087735296*n
private def b188 : Form := ⟨118635831165039278482,149587343098087735296⟩
private def g188_0 : Form := ⟨116492230221221143058879026,146884487083177444726800384⟩
private theorem g188_0_ticket (n : ℕ) : Ticket (value g188_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_1 : Form := ⟨53016908331791311329578862898,66848762121410534844552708096⟩
private theorem g188_1_ticket (n : ℕ) : Ticket (value g188_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_2 : Form := ⟨11183254101237229733586776626,14100910759985034693772836864⟩
private theorem g188_2_ticket (n : ℕ) : Ticket (value g188_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_3 : Form := ⟨26508454165895655664798285618,33424381060705267422276354048⟩
private theorem g188_3_ticket (n : ℕ) : Ticket (value g188_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_4 : Form := ⟨12581160863891883450415485490,15863524604983164030494441472⟩
private theorem g188_4_ticket (n : ℕ) : Ticket (value g188_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_5 : Form := ⟨4478352670789640153988687154,5646733123551136024526585856⟩
private theorem g188_5_ticket (n : ℕ) : Ticket (value g188_5 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_5) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_6 : Form := ⟨6627113541473913916242683698,8356095265176316855569088512⟩
private theorem g188_6_ticket (n : ℕ) : Ticket (value g188_6 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_7 : Form := ⟨16774881151855844600489292850,21151366139977552040659255296⟩
private theorem g188_7_ticket (n : ℕ) : Ticket (value g188_7 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_7) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_8 : Form := ⟨3313556770736956958121341746,4178047632588158427784544256⟩
private theorem g188_8_ticket (n : ℕ) : Ticket (value g188_8 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_8) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1624:11. -/
theorem pay188 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer188 n)) : Q P (buyer188 n) := by
  apply transfer inv low (by constructor <;> unfold buyer188 <;> omega) (by unfold buyer188; omega)
  intro budget
  have paid0 : Q P (value g188_0 n) :=
    cheap (x:=buyer188 n) low (g188_0_ticket n)
      (by unfold buyer188 g188_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g188_0 ⟨3214030271299840096,4052555153018976267⟩ ⟨86778817325095682594,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g188_1 n) :=
    cheap (x:=buyer188 n) low (g188_1_ticket n)
      (by unfold buyer188 g188_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g188_1 ⟨3214030271299840096,4052555153018976267⟩ ⟨260336451975287047775,328256967394537077627⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g188_2 n) :=
    cheap (x:=buyer188 n) low (g188_2_ticket n)
      (by unfold buyer188 g188_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g188_2 ⟨1708067461409858320432459,2153693963075557766310747⟩ ⟨260336451975287047775,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g188_3 n) :=
    cheap (x:=buyer188 n) low (g188_3_ticket n)
      (by unfold buyer188 g188_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g188_3 ⟨86778817325095682593,109418989131512359209⟩ ⟨1708067461409858320432459,2153693963075557766310747⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g188_4 n) :=
    cheap (x:=buyer188 n) low (g188_4_ticket n)
      (by unfold buyer188 g188_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g188_4 ⟨86778817325095682593,109418989131512359209⟩ ⟨2343028067777583429977,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g188_5 n) :=
    cheap (x:=buyer188 n) low (g188_5_ticket n)
      (by unfold buyer188 g188_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g188_5 ⟨2343028067777583429977,2954312706550833698643⟩ ⟨781009355925861143327,984770902183611232881⟩
    70 70 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g188_6 n) :=
    cheap (x:=buyer188 n) low (g188_6_ticket n)
      (by unfold buyer188 g188_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g188_6 ⟨781009355925861143327,984770902183611232881⟩ ⟨5124202384229574961330714,6461081889226673298932241⟩
    88 88 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g188_7 n) :=
    cheap (x:=buyer188 n) low (g188_7_ticket n)
      (by unfold buyer188 g188_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g188_7 ⟨5124202384229574961330714,6461081889226673298932241⟩ ⟨569355820469952773481191,717897987691852588770249⟩
    83 83 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g188_8 n) :=
    cheap (x:=buyer188 n) low (g188_8_ticket n)
      (by unfold buyer188 g188_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g188_8 ⟨7029084203332750290104,8862938119652501095929⟩ ⟨569355820469952773481191,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b188 ⟨7029084203332750290104,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b188) ⟨86778817325095682594,109418989131512359209⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b188 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer189 (n : ℕ) : ℕ := 126743348295843838354+149587343098087735296*n
private def b189 : Form := ⟨126743348295843838354,149587343098087735296⟩
private def g189_0 : Form := ⟨124453254667623826830692914,146884487083177444726800384⟩
private theorem g189_0_ticket (n : ℕ) : Ticket (value g189_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_1 : Form := ⟨31860033194911699668708755506,37602428693293425850060898304⟩
private theorem g189_1_ticket (n : ℕ) : Ticket (value g189_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_2 : Form := ⟨21240022129941133091108293426,25068285795528950566707265536⟩
private theorem g189_2_ticket (n : ℕ) : Ticket (value g189_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_3 : Form := ⟨1794150447965947105259864626,2117524921331676009197469696⟩
private theorem g189_3_ticket (n : ℕ) : Ticket (value g189_3 n) := by
  let r := Row314JointInterior.b124416_44722[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_3) (r:=r) .b124416_44722Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_4 : Form := ⟨18880019671058784969869267506,22282920707136844948184236032⟩
private theorem g189_4_ticket (n : ℕ) : Ticket (value g189_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_5 : Form := ⟨295000307360293514019051826,348170636049013202315378688⟩
private theorem g189_5_ticket (n : ℕ) : Ticket (value g189_5 n) := by
  let r := Row314JointInterior.b41472_9394[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_5) (r:=r) .b41472_9394Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_6 : Form := ⟨7965008298727924878514400050,9400607173323356462515224576⟩
private theorem g189_6_ticket (n : ℕ) : Ticket (value g189_6 n) := by
  let r := Row314JointInterior.b41472_9394[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_6) (r:=r) .b41472_9394Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_7 : Form := ⟨31860033194911699479571501618,37602428693293425850060898304⟩
private theorem g189_7_ticket (n : ℕ) : Ticket (value g189_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_8 : Form := ⟨663750691560660405843014194,783383931110279705209602048⟩
private theorem g189_8_ticket (n : ℕ) : Ticket (value g189_8 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_8) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_9 : Form := ⟨55312557630055033820251186,65281994259189975434133504⟩
private theorem g189_9_ticket (n : ℕ) : Ticket (value g189_9 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_9) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_10 : Form := ⟨71685074688551324256387801394,84605464559910208162637021184⟩
private theorem g189_10_ticket (n : ℕ) : Ticket (value g189_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_11 : Form := ⟨14160014753294088742006556722,16712190530352633711138177024⟩
private theorem g189_11_ticket (n : ℕ) : Ticket (value g189_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1735:11. -/
theorem pay189 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer189 n)) : Q P (buyer189 n) := by
  apply transfer inv low (by constructor <;> unfold buyer189 <;> omega) (by unfold buyer189; omega)
  intro budget
  have paid0 : Q P (value g189_0 n) :=
    cheap (x:=buyer189 n) low (g189_0_ticket n)
      (by unfold buyer189 g189_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g189_0 ⟨92709241052438393468,109418989131512359209⟩ ⟨278127723157315180409,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g189_1 n) :=
    cheap (x:=buyer189 n) low (g189_1_ticket n)
      (by unfold buyer189 g189_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g189_1 ⟨92709241052438393468,109418989131512359209⟩ ⟨1144558531511585105,1350851717672992089⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g189_2 n) :=
    cheap (x:=buyer189 n) low (g189_2_ticket n)
      (by unfold buyer189 g189_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g189_2 ⟨1144558531511585105,1350851717672992089⟩ ⟨2503149508415836621079,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g189_3 n) :=
    cheap (x:=buyer189 n) low (g189_3_ticket n)
      (by unfold buyer189 g189_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g189_3 ⟨2503149508415836621081,2954312706550833698643⟩ ⟨2503149508415836621079,2954312706550833698643⟩
    67 67 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g189_4 n) :=
    cheap (x:=buyer189 n) low (g189_4_ticket n)
      (by unfold buyer189 g189_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g189_4 ⟨381519510503861702,450283905890997363⟩ ⟨2503149508415836621081,2954312706550833698643⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g189_5 n) :=
    cheap (x:=buyer189 n) low (g189_5_ticket n)
      (by unfold buyer189 g189_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g189_5 ⟨1330276277902020624622102250,1570042899082081611640534563⟩ ⟨381519510503861702,450283905890997363⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g189_6 n) :=
    cheap (x:=buyer189 n) low (g189_6_ticket n)
      (by unfold buyer189 g189_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g189_6 ⟨1144558531511585099,1350851717672992089⟩ ⟨1330276277902020624622102250,1570042899082081611640534563⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g189_7 n) :=
    cheap (x:=buyer189 n) low (g189_7_ticket n)
      (by unfold buyer189 g189_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g189_7 ⟨3433675594534755299,4052555153018976267⟩ ⟨1144558531511585099,1350851717672992089⟩
    87 87 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g189_8 n) :=
    cheap (x:=buyer189 n) low (g189_8_ticket n)
      (by unfold buyer189 g189_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g189_8 ⟨3433675594534755299,4052555153018976267⟩ ⟨30903080350812797645,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g189_9 n) :=
    cheap (x:=buyer189 n) low (g189_9_ticket n)
      (by unfold buyer189 g189_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g189_9 ⟨30903080350812797825,36472996377170786403⟩ ⟨30903080350812797645,36472996377170786403⟩
    81 81 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g189_10 n) :=
    cheap (x:=buyer189 n) low (g189_10_ticket n)
      (by unfold buyer189 g189_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g189_10 ⟨30903080350812797825,36472996377170786403⟩ ⟨2503149508415836623662,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g189_11 n) :=
    cheap (x:=buyer189 n) low (g189_11_ticket n)
      (by unfold buyer189 g189_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g189_11 ⟨2503149508415836623662,2954312706550833698643⟩ ⟨22528345575742529612957,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b189 ⟨22528345575742529612957,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b189) ⟨278127723157315180409,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b189 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


abbrev buyer190 (n : ℕ) : ℕ := 127546795939437083026+149587343098087735296*n
private def b190 : Form := ⟨127546795939437083026,149587343098087735296⟩
private def g190_0 : Form := ⟨125242185018168236934206002,146884487083177444726800384⟩
private theorem g190_0_ticket (n : ℕ) : Ticket (value g190_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_1 : Form := ⟨32061999364651068655208106034,37602428693293425850060898304⟩
private theorem g190_1_ticket (n : ℕ) : Ticket (value g190_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_2 : Form := ⟨5072308493235813595642742578,5948821726868686511435415552⟩
private theorem g190_2_ticket (n : ℕ) : Ticket (value g190_2 n) := by
  let r := Row314JointInterior.b41472_19684[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_2) (r:=r) .b41472_19684Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_3 : Form := ⟨28499554990800949914615969586,33424381060705267422276354048⟩
private theorem g190_3_ticket (n : ℕ) : Ticket (value g190_3 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_3) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_4 : Form := ⟨34238082329341741772039245618,40154546656363633952189054976⟩
private theorem g190_4_ticket (n : ℕ) : Ticket (value g190_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_5 : Form := ⟨75998813308802533108854067762,89131682828547379792736944128⟩
private theorem g190_5_ticket (n : ℕ) : Ticket (value g190_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1746:11. -/
theorem pay190 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer190 n)) : Q P (buyer190 n) := by
  apply transfer inv low (by constructor <;> unfold buyer190 <;> omega) (by unfold buyer190; omega)
  intro budget
  have paid0 : Q P (value g190_0 n) :=
    cheap (x:=buyer190 n) low (g190_0_ticket n)
      (by unfold buyer190 g190_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g190_0 ⟨839672466309845796851,984770902183611232881⟩ ⟨279890822103281932289,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g190_1 n) :=
    cheap (x:=buyer190 n) low (g190_1_ticket n)
      (by unfold buyer190 g190_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g190_1 ⟨839672466309845796851,984770902183611232881⟩ ⟨93296940701093977436,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g190_2 n) :=
    cheap (x:=buyer190 n) low (g190_2_ticket n)
      (by unfold buyer190 g190_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g190_2 ⟨93296940701093977436,109418989131512359209⟩ ⟨2519017398929537390432,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g190_3 n) :=
    cheap (x:=buyer190 n) low (g190_3_ticket n)
      (by unfold buyer190 g190_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g190_3 ⟨10366326744565997492,12157665459056928801⟩ ⟨2519017398929537390432,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g190_4 n) :=
    cheap (x:=buyer190 n) low (g190_4_ticket n)
      (by unfold buyer190 g190_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g190_4 ⟨68013469771097509544501,79766443076872509863361⟩ ⟨10366326744565997492,12157665459056928801⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g190_5 n) :=
    cheap (x:=buyer190 n) low (g190_5_ticket n)
      (by unfold buyer190 g190_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g190_5 ⟨22671156590365836515381,26588814358957503287787⟩ ⟨68013469771097509544501,79766443076872509863361⟩
    93 93 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b190 ⟨22671156590365836515381,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b190) ⟨279890822103281932289,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b190 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer191 (n : ℕ) : ℕ := 127985040108669761938+149587343098087735296*n
private def b191 : Form := ⟨127985040108669761938,149587343098087735296⟩
private def g191_0 : Form := ⟨36193683071208883206979362610,42302732279955104081318510592⟩
private theorem g191_0_ticket (n : ℕ) : Ticket (value g191_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_1 : Form := ⟨38129970642919646506125976882,44565841414273689896368472064⟩
private theorem g191_1_ticket (n : ℕ) : Ticket (value g191_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_2 : Form := ⟨2262105191950555199488954930,2643920767497194005082406912⟩
private theorem g191_2_ticket (n : ℕ) : Ticket (value g191_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_3 : Form := ⟨446835593471714607068123698,522255954073519803473068032⟩
private theorem g191_3_ticket (n : ℕ) : Ticket (value g191_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_4 : Form := ⟨57194955964379469746212687666,66848762121410534844552708096⟩
private theorem g191_4_ticket (n : ℕ) : Ticket (value g191_4 n) :=
  Row314FloorTable.direct (a:=⟨31129325362,19327352832⟩) (x:=g191_4)
    (fun u => Row314DirectSupport.Donors.gate0 u) ⟨2959275202431378147,3458764513820540928⟩
    (by decide +kernel) (by decide +kernel) n

private def g191_5 : Form := ⟨4294465325343632137603117618,5019318332045454244023631872⟩
private theorem g191_5_ticket (n : ℕ) : Ticket (value g191_5 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_5) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_6 : Form := ⟨7149369495547433719715751730,8356095265176316855569088512⟩
private theorem g191_6_ticket (n : ℕ) : Ticket (value g191_6 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_7 : Form := ⟨18096841535604441603030496306,21151366139977552040659255296⟩
private theorem g191_7_ticket (n : ℕ) : Ticket (value g191_7 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_7) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_8 : Form := ⟨3574684747773716859857875762,4178047632588158427784544256⟩
private theorem g191_8_ticket (n : ℕ) : Ticket (value g191_8 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_8) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1752:11. -/
theorem pay191 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer191 n)) : Q P (buyer191 n) := by
  apply transfer inv low (by constructor <;> unfold buyer191 <;> omega) (by unfold buyer191; omega)
  intro budget
  have paid0 : Q P (value g191_0 n) :=
    cheap (x:=buyer191 n) low (g191_0_ticket n)
      (by unfold buyer191 g191_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g191_0 ⟨842557537312336845400,984770902183611232881⟩ ⟨280852512437445615134,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g191_1 n) :=
    cheap (x:=buyer191 n) low (g191_1_ticket n)
      (by unfold buyer191 g191_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g191_1 ⟨93617504145815205046,109418989131512359209⟩ ⟨842557537312336845400,984770902183611232881⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g191_2 n) :=
    cheap (x:=buyer191 n) low (g191_2_ticket n)
      (by unfold buyer191 g191_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g191_2 ⟨93617504145815205046,109418989131512359209⟩ ⟨128419072902352819,150094635296999121⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g191_3 n) :=
    cheap (x:=buyer191 n) low (g191_3_ticket n)
      (by unfold buyer191 g191_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g191_3 ⟨128419072902352819,150094635296999121⟩ ⟨3467314968363526112,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g191_4 n) :=
    cheap (x:=buyer191 n) low (g191_4_ticket n)
      (by unfold buyer191 g191_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g191_4 ⟨31205834715271735010,36472996377170786403⟩ ⟨3467314968363526112,4052555153018976267⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g191_5 n) :=
    cheap (x:=buyer191 n) low (g191_5_ticket n)
      (by unfold buyer191 g191_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g191_5 ⟨31205834715271735010,36472996377170786403⟩ ⟨10401944905090578338,12157665459056928801⟩
    73 73 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g191_6 n) :=
    cheap (x:=buyer191 n) low (g191_6_ticket n)
      (by unfold buyer191 g191_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g191_6 ⟨10401944905090578338,12157665459056928801⟩ ⟨614224444700693560279331,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g191_7 n) :=
    cheap (x:=buyer191 n) low (g191_7_ticket n)
      (by unfold buyer191 g191_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g191_7 ⟨614224444700693560279331,717897987691852588770249⟩ ⟨204741481566897853426444,239299329230617529590083⟩
    83 83 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g191_8 n) :=
    cheap (x:=buyer191 n) low (g191_8_ticket n)
      (by unfold buyer191 g191_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g191_8 ⟨22749053507433094825799,26588814358957503287787⟩ ⟨204741481566897853426444,239299329230617529590083⟩
    87 87 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b191 ⟨22749053507433094825799,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b191) ⟨280852512437445615134,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b191 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths23
