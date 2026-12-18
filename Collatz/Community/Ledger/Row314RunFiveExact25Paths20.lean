import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths20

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


abbrev buyer160 (n : ℕ) : ℕ := 71451542277654182290+74793671549043867648*n
private def b160 : Form := ⟨71451542277654182290,74793671549043867648⟩
private def g160_0 : Form := ⟨70160502361976695161655858,73442243541588722363400192⟩
private theorem g160_0_ticket (n : ℕ) : Ticket (value g160_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g160_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g160_1 : Form := ⟨7577334255093483077576331058,7931762302491582015247220736⟩
private theorem g160_1_ticket (n : ℕ) : Ticket (value g160_1 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_568[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g160_1) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of729_568 (List.getElem_mem (by decide +kernel))
    ⟨66910269128777213251,70039981404865953792⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g160_2 : Form := ⟨19180127333205379039968350002,20077273328181816976094527488⟩
private theorem g160_2_ticket (n : ℕ) : Ticket (value g160_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g160_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g160_3 : Form := ⟨42574432248097265686577713714,44565841414273689896368472064⟩
private theorem g160_3_ticket (n : ℕ) : Ticket (value g160_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g160_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:978:10. -/
theorem pay160 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer160 n)) : Q P (buyer160 n) := by
  apply transfer inv low (by constructor <;> unfold buyer160 <;> omega) (by unfold buyer160; omega)
  intro budget
  have paid0 : Q P (value g160_0 n) :=
    cheap (x:=buyer160 n) low (g160_0_ticket n)
      (by unfold buyer160 g160_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g160_0 ⟨104529639553553685449,109418989131512359209⟩ ⟨313588918660661056358,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g160_1 n) :=
    cheap (x:=buyer160 n) low (g160_1_ticket n)
      (by unfold buyer160 g160_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g160_1 ⟨104529639553553685449,109418989131512359209⟩ ⟨34843213184517895150,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g160_2 n) :=
    cheap (x:=buyer160 n) low (g160_2_ticket n)
      (by unfold buyer160 g160_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g160_2 ⟨228606321703621910074442,239299329230617529590083⟩ ⟨34843213184517895150,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g160_3 n) :=
    cheap (x:=buyer160 n) low (g160_3_ticket n)
      (by unfold buyer160 g160_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g160_3 ⟨8466900803837848521640,8862938119652501095929⟩ ⟨228606321703621910074442,239299329230617529590083⟩
    92 92 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b160 ⟨8466900803837848521640,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b160) ⟨313588918660661056358,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b160 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer161 (n : ℕ) : ℕ := 71889786446886861202+74793671549043867648*n
private def b161 : Form := ⟨71889786446886861202,74793671549043867648⟩
private def g161_0 : Form := ⟨70590828007728191581753906,73442243541588722363400192⟩
private theorem g161_0_ticket (n : ℕ) : Ticket (value g161_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_1 : Form := ⟨1608147300551057864472528946,1673106110681818081341210624⟩
private theorem g161_1_ticket (n : ℕ) : Ticket (value g161_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_2 : Form := ⟨8141245709039730438871785778,8470099685326704036789878784⟩
private theorem g161_2_ticket (n : ℕ) : Ticket (value g161_2 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_3 : Form := ⟨9648883803306347186810669362,10038636664090908488047263744⟩
private theorem g161_3_ticket (n : ℕ) : Ticket (value g161_3 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_3) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_4 : Form := ⟨18071251969978417044888785458,18801214346646712925030449152⟩
private theorem g161_4_ticket (n : ℕ) : Ticket (value g161_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_5 : Form := ⟨4015833771106314898877343538,4178047632588158427784544256⟩
private theorem g161_5_ticket (n : ℕ) : Ticket (value g161_5 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_6 : Form := ⟨10165079233112859587783275570,10575683069988776020329627648⟩
private theorem g161_6_ticket (n : ℕ) : Ticket (value g161_6 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_7 : Form := ⟨2007916885553157449438671666,2089023816294079213892272128⟩
private theorem g161_7_ticket (n : ℕ) : Ticket (value g161_7 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_7) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:984:10. -/
theorem pay161 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer161 n)) : Q P (buyer161 n) := by
  apply transfer inv low (by constructor <;> unfold buyer161 <;> omega) (by unfold buyer161; omega)
  intro budget
  have paid0 : Q P (value g161_0 n) :=
    cheap (x:=buyer161 n) low (g161_0_ticket n)
      (by unfold buyer161 g161_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g161_0 ⟨35056922147665380227,36472996377170786403⟩ ⟨315512299328988422047,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g161_1 n) :=
    cheap (x:=buyer161 n) low (g161_1_ticket n)
      (by unfold buyer161 g161_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g161_1 ⟨35056922147665380227,36472996377170786403⟩ ⟨946536897986965266092,984770902183611232881⟩
    73 73 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g161_2 n) :=
    cheap (x:=buyer161 n) low (g161_2_ticket n)
      (by unfold buyer161 g161_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g161_2 ⟨25556496245648062184402,26588814358957503287787⟩ ⟨946536897986965266092,984770902183611232881⟩
    69 69 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g161_3 n) :=
    cheap (x:=buyer161 n) low (g161_3_ticket n)
      (by unfold buyer161 g161_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g161_3 ⟨25556496245648062184402,26588814358957503287787⟩ ⟨8518832081882687394800,8862938119652501095929⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g161_4 n) :=
    cheap (x:=buyer161 n) low (g161_4_ticket n)
      (by unfold buyer161 g161_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g161_4 ⟨35056922147665380226,36472996377170786403⟩ ⟨8518832081882687394800,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g161_5 n) :=
    cheap (x:=buyer161 n) low (g161_5_ticket n)
      (by unfold buyer161 g161_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g161_5 ⟨35056922147665380226,36472996377170786403⟩ ⟨230008466210832559660325,239299329230617529590083⟩
    87 87 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g161_6 n) :=
    cheap (x:=buyer161 n) low (g161_6_ticket n)
      (by unfold buyer161 g161_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g161_6 ⟨230008466210832559660325,239299329230617529590083⟩ ⟨690025398632497678980977,717897987691852588770249⟩
    82 82 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g161_7 n) :=
    cheap (x:=buyer161 n) low (g161_7_ticket n)
      (by unfold buyer161 g161_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g161_7 ⟨946536897986965266139,984770902183611232881⟩ ⟨690025398632497678980977,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b161 ⟨946536897986965266139,984770902183611232881⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b161) ⟨315512299328988422047,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b161 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer162 (n : ℕ) : ℕ := 74227088682794482066+74793671549043867648*n
private def b162 : Form := ⟨74227088682794482066,74793671549043867648⟩
private def g162_0 : Form := ⟨3498523109683336279469288242,3525227689996258673443209216⟩
private theorem g162_0_ticket (n : ℕ) : Ticket (value g162_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g162_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g162_1 : Form := ⟨50435617945237139640284402482,50820598111960224220739272704⟩
private theorem g162_1_ticket (n : ℕ) : Ticket (value g162_1 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_383[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g162_1) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_383 (List.getElem_mem (by decide +kernel))
    ⟨1781450128387067570166,1795048117177052823552⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g162_2 : Form := ⟨4146397759624694849745610546,4178047632588158427784544256⟩
private theorem g162_2_ticket (n : ℕ) : Ticket (value g162_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g162_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g162_3 : Form := ⟨10495569329050008838418576434,10575683069988776020329627648⟩
private theorem g162_3_ticket (n : ℕ) : Ticket (value g162_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g162_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g162_4 : Form := ⟨2073198879812347424872805170,2089023816294079213892272128⟩
private theorem g162_4_ticket (n : ℕ) : Ticket (value g162_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g162_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1016:10. -/
theorem pay162 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer162 n)) : Q P (buyer162 n) := by
  apply transfer inv low (by constructor <;> unfold buyer162 <;> omega) (by unfold buyer162; omega)
  intro budget
  have paid0 : Q P (value g162_0 n) :=
    cheap (x:=buyer162 n) low (g162_0_ticket n)
      (by unfold buyer162 g162_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g162_0 ⟨977310988680203117120,984770902183611232881⟩ ⟨2931932966040609351502,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g162_1 n) :=
    cheap (x:=buyer162 n) low (g162_1_ticket n)
      (by unfold buyer162 g162_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g162_1 ⟨977310988680203117120,984770902183611232881⟩ ⟨977310988680203117126,984770902183611232881⟩
    70 70 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g162_2 n) :=
    cheap (x:=buyer162 n) low (g162_2_ticket n)
      (by unfold buyer162 g162_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g162_2 ⟨977310988680203117126,984770902183611232881⟩ ⟨2137379132243604217140137,2153693963075557766310747⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g162_3 n) :=
    cheap (x:=buyer162 n) low (g162_3_ticket n)
      (by unfold buyer162 g162_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g162_3 ⟨2137379132243604217140137,2153693963075557766310747⟩ ⟨26387396694365484162224,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g162_4 n) :=
    cheap (x:=buyer162 n) low (g162_4_ticket n)
      (by unfold buyer162 g162_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g162_4 ⟨977310988680203117167,984770902183611232881⟩ ⟨26387396694365484162224,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b162 ⟨977310988680203117167,984770902183611232881⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b162) ⟨2931932966040609351502,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b162 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer163 (n : ℕ) : ℕ := 529027556832311698+149587343098087735296*n
private def b163 : Form := ⟨529027556832311698,149587343098087735296⟩
private def g163_0 : Form := ⟨519468691192857842455090,146884487083177444726800384⟩
private theorem g163_0_ticket (n : ℕ) : Ticket (value g163_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_1 : Form := ⟨252461783919728911081146418,71385860722424238137224986624⟩
private theorem g163_1_ticket (n : ℕ) : Ticket (value g163_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_2 : Form := ⟨236415973236216191081924914,66848762121410534844552708096⟩
private theorem g163_2_ticket (n : ℕ) : Ticket (value g163_2 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_2) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_3 : Form := ⟨149606983063543057594541362,42302732279955104081318510592⟩
private theorem g163_3_ticket (n : ℕ) : Ticket (value g163_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_4 : Form := ⟨328726281145480349757490,92950339482323226741178368⟩
private theorem g163_4_ticket (n : ℕ) : Ticket (value g163_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_5 : Form := ⟨1664176798298994270646834,470561093629261335377215488⟩
private theorem g163_5_ticket (n : ℕ) : Ticket (value g163_5 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_6 : Form := ⟨299213966127086119162814770,84605464559910208162637021184⟩
private theorem g163_6_ticket (n : ℕ) : Ticket (value g163_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_7 : Form := ⟨59103993309054048233719858,16712190530352633711138177024⟩
private theorem g163_7_ticket (n : ℕ) : Ticket (value g163_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:7:11. -/
theorem pay163 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer163 n)) : Q P (buyer163 n) := by
  apply transfer inv low (by constructor <;> unfold buyer163 <;> omega) (by unfold buyer163; omega)
  intro budget
  have paid0 : Q P (value g163_0 n) :=
    cheap (x:=buyer163 n) low (g163_0_ticket n)
      (by unfold buyer163 g163_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g163_0 ⟨1160906918174521154,328256967394537077627⟩ ⟨386968972724840387,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g163_1 n) :=
    cheap (x:=buyer163 n) low (g163_1_ticket n)
      (by unfold buyer163 g163_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g163_1 ⟨386968972724840384,109418989131512359209⟩ ⟨1160906918174521154,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g163_2 n) :=
    cheap (x:=buyer163 n) low (g163_2_ticket n)
      (by unfold buyer163 g163_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g163_2 ⟨128989657574946796,36472996377170786403⟩ ⟨386968972724840384,109418989131512359209⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g163_3 n) :=
    cheap (x:=buyer163 n) low (g163_3_ticket n)
      (by unfold buyer163 g163_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g163_3 ⟨128989657574946796,36472996377170786403⟩ ⟨128989657574946794,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g163_4 n) :=
    cheap (x:=buyer163 n) low (g163_4_ticket n)
      (by unfold buyer163 g163_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g163_4 ⟨128989657574946794,36472996377170786403⟩ ⟨94033460372136212189,26588814358957503287787⟩
    72 72 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g163_5 n) :=
    cheap (x:=buyer163 n) low (g163_5_ticket n)
      (by unfold buyer163 g163_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g163_5 ⟨94033460372136212189,26588814358957503287787⟩ ⟨386968972724840389,109418989131512359209⟩
    68 68 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g163_6 n) :=
    cheap (x:=buyer163 n) low (g163_6_ticket n)
      (by unfold buyer163 g163_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g163_6 ⟨386968972724840389,109418989131512359209⟩ ⟨1160906918174521159,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g163_7 n) :=
    cheap (x:=buyer163 n) low (g163_7_ticket n)
      (by unfold buyer163 g163_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g163_7 ⟨1160906918174521159,328256967394537077627⟩ ⟨282100381116408641657,79766443076872509863361⟩
    89 89 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b163 ⟨282100381116408641657,79766443076872509863361⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b163) ⟨386968972724840387,109418989131512359209⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b163 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer164 (n : ℕ) : ℕ := 10900806228672379282+149587343098087735296*n
private def b164 : Form := ⟨10900806228672379282,149587343098087735296⟩
private def g164_0 : Form := ⟨10703842307311606451442226,146884487083177444726800384⟩
private theorem g164_0_ticket (n : ℕ) : Ticket (value g164_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_1 : Form := ⟨2740183630671771251620579378,37602428693293425850060898304⟩
private theorem g164_1_ticket (n : ℕ) : Ticket (value g164_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_2 : Form := ⟨1783973717885267699601970,24480747847196240787800064⟩
private theorem g164_2_ticket (n : ℕ) : Ticket (value g164_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_3 : Form := ⟨192669161531608911557014066,2643920767497194005082406912⟩
private theorem g164_3_ticket (n : ℕ) : Ticket (value g164_3 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_4 : Form := ⟨685045907667942796647161650,9400607173323356462515224576⟩
private theorem g164_4_ticket (n : ℕ) : Ticket (value g164_4 n) := by
  let r := Row314JointInterior.b41472_41138[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_5 : Form := ⟨7307156348458056493683839794,100273143182115802266829062144⟩
private theorem g164_5_ticket (n : ℕ) : Ticket (value g164_5 n) := by
  let r := Row314JointInterior.b124416_113842[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_5) (r:=r) .b124416_113842Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_6 : Form := ⟨513784430750957097243303730,7050455379992517346886418432⟩
private theorem g164_6_ticket (n : ℕ) : Ticket (value g164_6 n) := by
  let r := Row314JointInterior.b41472_15538[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_6) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_7 : Form := ⟨2740183630671771185297619250,37602428693293425850060898304⟩
private theorem g164_7_ticket (n : ℕ) : Ticket (value g164_7 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_7) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_8 : Form := ⟨192669161531608911527555122,2643920767497194005082406912⟩
private theorem g164_8_ticket (n : ℕ) : Ticket (value g164_8 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_8) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_9 : Form := ⟨304464847852419020829266482,4178047632588158427784544256⟩
private theorem g164_9_ticket (n : ℕ) : Ticket (value g164_9 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_9) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_10 : Form := ⟨9742875131277408667890695986,133697524242821069689105416192⟩
private theorem g164_10_ticket (n : ℕ) : Ticket (value g164_10 n) := by
  let r := Row314JointInterior.b41472_34660[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_10) (r:=r) .b41472_34660Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_11 : Form := ⟨1541353292252871319445881906,21151366139977552040659255296⟩
private theorem g164_11_ticket (n : ℕ) : Ticket (value g164_11 n) := by
  let donor := Row314JointCheap.book243_123[14]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g164_11) (g:=donor) (e:=origin)
    .of243_123 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨19937459951847057,273593677362757632⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g164_12 : Form := ⟨7307156348458056630416908594,100273143182115802266829062144⟩
private theorem g164_12_ticket (n : ℕ) : Ticket (value g164_12 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_12) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_13 : Form := ⟨6165413169011485281894926386,84605464559910208162637021184⟩
private theorem g164_13_ticket (n : ℕ) : Ticket (value g164_13 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_13) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_14 : Form := ⟨7803101042030161059902802226,107078791083636357205837479936⟩
private theorem g164_14_ticket (n : ℕ) : Ticket (value g164_14 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_14) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_15 : Form := ⟨1623812521879568140078977586,22282920707136844948184236032⟩
private theorem g164_15_ticket (n : ℕ) : Ticket (value g164_15 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_15) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_16 : Form := ⟨6165413169011485317939405106,84605464559910208162637021184⟩
private theorem g164_16_ticket (n : ℕ) : Ticket (value g164_16 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_16) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_17 : Form := ⟨1217859391409676112189589554,16712190530352633711138177024⟩
private theorem g164_17_ticket (n : ℕ) : Ticket (value g164_17 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_17) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:149:11. -/
theorem pay164 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer164 n)) : Q P (buyer164 n) := by
  apply transfer inv low (by constructor <;> unfold buyer164 <;> omega) (by unfold buyer164; omega)
  intro budget
  have paid0 : Q P (value g164_0 n) :=
    cheap (x:=buyer164 n) low (g164_0_ticket n)
      (by unfold buyer164 g164_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g164_0 ⟨23920911493381681808,328256967394537077627⟩ ⟨7973637164460560605,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g164_1 n) :=
    cheap (x:=buyer164 n) low (g164_1_ticket n)
      (by unfold buyer164 g164_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g164_1 ⟨23920911493381681808,328256967394537077627⟩ ⟨98439964993340255,1350851717672992089⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g164_2 n) :=
    cheap (x:=buyer164 n) low (g164_2_ticket n)
      (by unfold buyer164 g164_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g164_2 ⟨98439964993340255,1350851717672992089⟩ ⟨215288203440435131162,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g164_3 n) :=
    cheap (x:=buyer164 n) low (g164_3_ticket n)
      (by unfold buyer164 g164_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g164_3 ⟨645864610321305393475,8862938119652501095929⟩ ⟨215288203440435131162,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g164_4 n) :=
    cheap (x:=buyer164 n) low (g164_4_ticket n)
      (by unfold buyer164 g164_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g164_4 ⟨2657879054820186830,36472996377170786403⟩ ⟨645864610321305393475,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g164_5 n) :=
    cheap (x:=buyer164 n) low (g164_5_ticket n)
      (by unfold buyer164 g164_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g164_5 ⟨2657879054820186830,36472996377170786403⟩ ⟨215288203440435131083,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g164_6 n) :=
    cheap (x:=buyer164 n) low (g164_6_ticket n)
      (by unfold buyer164 g164_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g164_6 ⟨215288203440435131083,2954312706550833698643⟩ ⟨645864610321305393166,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g164_7 n) :=
    cheap (x:=buyer164 n) low (g164_7_ticket n)
      (by unfold buyer164 g164_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g164_7 ⟨645864610321305393166,8862938119652501095929⟩ ⟨98439964993340252,1350851717672992089⟩
    87 87 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g164_8 n) :=
    cheap (x:=buyer164 n) low (g164_8_ticket n)
      (by unfold buyer164 g164_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g164_8 ⟨885959684940062270,12157665459056928801⟩ ⟨98439964993340252,1350851717672992089⟩
    80 80 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g164_9 n) :=
    cheap (x:=buyer164 n) low (g164_9_ticket n)
      (by unfold buyer164 g164_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g164_9 ⟨2657879054820186806,36472996377170786403⟩ ⟨885959684940062270,12157665459056928801⟩
    87 87 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g164_10 n) :=
    cheap (x:=buyer164 n) low (g164_10_ticket n)
      (by unfold buyer164 g164_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g164_10 ⟨98439964993340254,1350851717672992089⟩ ⟨2657879054820186806,36472996377170786403⟩
    92 92 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g164_11 n) :=
    cheap (x:=buyer164 n) low (g164_11_ticket n)
      (by unfold buyer164 g164_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g164_11 ⟨885959684940062285,12157665459056928801⟩ ⟨98439964993340254,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g164_12 n) :=
    cheap (x:=buyer164 n) low (g164_12_ticket n)
      (by unfold buyer164 g164_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g164_12 ⟨885959684940062285,12157665459056928801⟩ ⟨215288203440435135071,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid12
  have paid13 : Q P (value g164_13 n) :=
    cheap (x:=buyer164 n) low (g164_13_ticket n)
      (by unfold buyer164 g164_13 value; norm_num <;> omega) budget
  have edge13 := Row314DyadicAnchor.align inv g164_13 ⟨1937593830963916215632,26588814358957503287787⟩ ⟨215288203440435135071,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid13
  have paid14 : Q P (value g164_14 n) :=
    cheap (x:=buyer164 n) low (g164_14_ticket n)
      (by unfold buyer164 g164_14 value; norm_num <;> omega) budget
  have edge14 := Row314DyadicAnchor.align inv g164_14 ⟨1937593830963916215632,26588814358957503287787⟩ ⟨645864610321305405211,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid14
  have paid15 : Q P (value g164_15 n) :=
    cheap (x:=buyer164 n) low (g164_15_ticket n)
      (by unfold buyer164 g164_15 value; norm_num <;> omega) budget
  have edge15 := Row314DyadicAnchor.align inv g164_15 ⟨645864610321305405211,8862938119652501095929⟩ ⟨2657879054820186869,36472996377170786403⟩
    91 91 0 0 n (by decide +kernel) paid15
  have paid16 : Q P (value g164_16 n) :=
    cheap (x:=buyer164 n) low (g164_16_ticket n)
      (by unfold buyer164 g164_16 value; norm_num <;> omega) budget
  have edge16 := Row314DyadicAnchor.align inv g164_16 ⟨2657879054820186869,36472996377170786403⟩ ⟨645864610321305408989,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid16
  have paid17 : Q P (value g164_17 n) :=
    cheap (x:=buyer164 n) low (g164_17_ticket n)
      (by unfold buyer164 g164_17 value; norm_num <;> omega) budget
  have edge17 := Row314DyadicAnchor.align inv g164_17 ⟨645864610321305408989,8862938119652501095929⟩ ⟨645864610321305409001,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid17
  have lo := Row314DyadicAnchor.contact inv b164 ⟨645864610321305409001,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b164) ⟨7973637164460560605,109418989131512359209⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b164 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm.trans (edge9.symm.trans (edge10.symm.trans (edge11.symm.trans (edge12.trans (edge13.symm.trans (edge14.trans (edge15.trans (edge16.trans (edge17)))))))))))))))))).symm.trans hi.symm)


abbrev buyer165 (n : ℕ) : ℕ := 15940614174848186770+149587343098087735296*n
private def b165 : Form := ⟨15940614174848186770,149587343098087735296⟩
private def g165_0 : Form := ⟨4507945123234698802319892274,42302732279955104081318510592⟩
private theorem g165_0_ticket (n : ℕ) : Ticket (value g165_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g165_1 : Form := ⟨10142876527278072305211769906,95181147629898984182966648832⟩
private theorem g165_1_ticket (n : ℕ) : Ticket (value g165_1 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_1) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g165_2 : Form := ⟨16028249327056706852604383794,150409714773173703400243593216⟩
private theorem g165_2_ticket (n : ℕ) : Ticket (value g165_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:218:11. -/
theorem pay165 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer165 n)) : Q P (buyer165 n) := by
  apply transfer inv low (by constructor <;> unfold buyer165 <;> omega) (by unfold buyer165; omega)
  intro budget
  have paid0 : Q P (value g165_0 n) :=
    cheap (x:=buyer165 n) low (g165_0_ticket n)
      (by unfold buyer165 g165_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g165_0 ⟨34980350336264034530,328256967394537077627⟩ ⟨11660116778754678176,109418989131512359209⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g165_1 n) :=
    cheap (x:=buyer165 n) low (g165_1_ticket n)
      (by unfold buyer165 g165_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g165_1 ⟨34980350336264034530,328256967394537077627⟩ ⟨314823153026376310745,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g165_2 n) :=
    cheap (x:=buyer165 n) low (g165_2_ticket n)
      (by unfold buyer165 g165_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g165_2 ⟨25500675395136481170821,239299329230617529590083⟩ ⟨314823153026376310745,2954312706550833698643⟩
    89 89 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b165 ⟨25500675395136481170821,239299329230617529590083⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b165) ⟨11660116778754678176,109418989131512359209⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b165 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer166 (n : ℕ) : ℕ := 31644363572352514450+149587343098087735296*n
private def b166 : Form := ⟨31644363572352514450,149587343098087735296⟩
private def g166_0 : Form := ⟨1491484297898356976131992370,7050455379992517346886418432⟩
private theorem g166_0_ticket (n : ℕ) : Ticket (value g166_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g166_1 : Form := ⟨441921273451365029993924914,2089023816294079213892272128⟩
private theorem g166_1_ticket (n : ℕ) : Ticket (value g166_1 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_1) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:433:11. -/
theorem pay166 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer166 n)) : Q P (buyer166 n) := by
  apply transfer inv low (by constructor <;> unfold buyer166 <;> omega) (by unfold buyer166; omega)
  intro budget
  have paid0 : Q P (value g166_0 n) :=
    cheap (x:=buyer166 n) low (g166_0_ticket n)
      (by unfold buyer166 g166_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g166_0 ⟨23146973547932001041,109418989131512359209⟩ ⟨69440920643796003128,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g166_1 n) :=
    cheap (x:=buyer166 n) low (g166_1_ticket n)
      (by unfold buyer166 g166_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g166_1 ⟨151867293447981858837452,717897987691852588770249⟩ ⟨23146973547932001041,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b166 ⟨151867293447981858837452,717897987691852588770249⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b166) ⟨69440920643796003128,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b166 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer167 (n : ℕ) : ℕ := 32155648436457306514+149587343098087735296*n
private def b167 : Form := ⟨32155648436457306514,149587343098087735296⟩
/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:440:11. -/
theorem pay167 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer167 n)) : Q P (buyer167 n) := by
  apply transfer inv low (by constructor <;> unfold buyer167 <;> omega) (by unfold buyer167; omega)
  intro budget
  have lo := Row314DyadicAnchor.contact inv b167 ⟨211688678100960899336,984770902183611232881⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b167) ⟨211688678100960899336,984770902183611232881⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b167 n (by decide +kernel)] at hi
  exact lo.trans hi.symm


end CollatzConjecture.Row314RunFiveExact25Paths20
