import Collatz.Community.Ledger.Row314Ray29Periodic
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DirectCrossedTable

namespace CollatzConjecture.Row314Ray29Pivots
open Row314PositiveFloor (cheap Ticket Pool)
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open Row314Ray29Transfer (B)
open Row314UnitContacts (price29)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Hop Chain)
open ThreeLowPairRank (Q)
set_option maxRecDepth 100000
set_option maxHeartbeats 94000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {t : ℕ}

def pathA : Chain :=
  ⟨⟨17184772182618029458,49862447699362578432⟩,28,[
    ⟨⟨3239858853818599784140866610,9400607173323356462515224576⟩,false,65,82⟩,
    ⟨⟨2429894140363949838093766450,7050455379992517346886418432⟩,true,80,79⟩,
    ⟨⟨359984317090955529384923698,1044511908147039606946136064⟩,false,81,83⟩,
    ⟨⟨13514654757120662088845362,39213424469105111281434624⟩,false,64,66⟩,
    ⟨⟨20271982135680993152558386,58820136703657666922151936⟩,false,65,55⟩,
    ⟨⟨16874264863638540456691762,48961495694392481575600128⟩,false,69,48⟩],17⟩

theorem testA : pathA.Valid := by decide +kernel

theorem ticketA_0 (n : ℕ) : Ticket (value ⟨3239858853818599784140866610,9400607173323356462515224576⟩ n) :=
  Row314FloorTable.interior (x:=⟨3239858853818599784140866610,9400607173323356462515224576⟩)
    (r:=Row314JointInterior.b13824_11442[12]'(by decide +kernel)) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketA_1 (n : ℕ) : Ticket (value ⟨2429894140363949838093766450,7050455379992517346886418432⟩ n) :=
  Row314FloorTable.interior (x:=⟨2429894140363949838093766450,7050455379992517346886418432⟩)
    (r:=Row314JointInterior.b41472_37042[0]'(by decide +kernel)) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketA_2 (n : ℕ) : Ticket (value ⟨359984317090955529384923698,1044511908147039606946136064⟩ n) :=
  Row314FloorTable.interior (x:=⟨359984317090955529384923698,1044511908147039606946136064⟩)
    (r:=Row314JointInterior.b41472_23140[0]'(by decide +kernel)) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketA_3 (n : ℕ) : Ticket (value ⟨13514654757120662088845362,39213424469105111281434624⟩ n) :=
  Row314FloorTable.interior (x:=⟨13514654757120662088845362,39213424469105111281434624⟩)
    (r:=Row314JointInterior.b41472_22194[0]'(by decide +kernel)) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketA_4 (n : ℕ) : Ticket (value ⟨20271982135680993152558386,58820136703657666922151936⟩ n) :=
  Row314FloorTable.interior (x:=⟨20271982135680993152558386,58820136703657666922151936⟩)
    (r:=Row314JointInterior.b41472_28338[0]'(by decide +kernel)) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketA_5 (n : ℕ) : Ticket (value ⟨16874264863638540456691762,48961495694392481575600128⟩ n) :=
  Row314FloorTable.interior (x:=⟨16874264863638540456691762,48961495694392481575600128⟩)
    (r:=Row314JointInterior.b41472_22194[0]'(by decide +kernel)) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem atA (inv : Inv P) (n : ℕ) (low : Below old P (B (5782158+16777216*n))) :
    Q P (B (5782158+16777216*n)) := by
  have price : L*B (5782158+16777216*n) ≤ old (B (5782158+16777216*n)) := (price29 _).ge
  have pay : Q P (value pathA.caller n) := by
    apply Chain.sound inv testA n
    intro h mem
    simp only [pathA,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cheap (c:=value ⟨3239858853818599784140866610,9400607173323356462515224576⟩ n) low (ticketA_0 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨2429894140363949838093766450,7050455379992517346886418432⟩ n) low (ticketA_1 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨359984317090955529384923698,1044511908147039606946136064⟩ n) low (ticketA_2 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨13514654757120662088845362,39213424469105111281434624⟩ n) low (ticketA_3 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨20271982135680993152558386,58820136703657666922151936⟩ n) low (ticketA_4 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨16874264863638540456691762,48961495694392481575600128⟩ n) low (ticketA_5 n) (by norm_num [B,value] <;> omega) price
  rw [show value pathA.caller n=B (5782158+16777216*n) by simp only [pathA,value,B];omega] at pay
  exact pay

theorem classA (inv : Inv P) (r : t%16777216=5782158) :
    Below old P (B t) → Q P (B t) := by
  have a := atA inv (t/16777216)
  rw [show 5782158+16777216*(t/16777216)=t by omega] at a
  exact a

def pathB : Chain :=
  ⟨⟨10291425834589109650,12465611924840644608⟩,46,[
    ⟨⟨242531343696953260502716978,293768974166354889453600768⟩,true,80,76⟩,
    ⟨⟨2182782093272579344525120306,2643920767497194005082406912⟩,true,76,70⟩,
    ⟨⟨26947927077439251162108466,32640997129594987717066752⟩,false,70,25⟩,
    ⟨⟨2910376124363439125507715634,3525227689996258673443209216⟩,true,27,25⟩,
    ⟨⟨10348003997736672446249656114,12534142897764475283353632768⟩,true,30,76⟩,
    ⟨⟨1455188062181719562701576498,1762613844998129336721604608⟩,true,70,81⟩,
    ⟨⟨862333666478056033808585266,1044511908147039606946136064⟩,false,85,83⟩,
    ⟨⟨17052985103692025984076082,20655630996071828164706304⟩,false,71,60⟩,
    ⟨⟨37469937971979549280306,45385907950353138057216⟩,true,48,42⟩,
    ⟨⟨10348003997736672360395851570,12534142897764475283353632768⟩,false,68,84⟩,
    ⟨⟨215583416619514007337395506,261127977036759901736534016⟩,false,80,80⟩,
    ⟨⟨10105472654039719094650930,12240373923598120393900032⟩,false,74,48⟩],17⟩

theorem testB : pathB.Valid := by decide +kernel

theorem ticketB_0 (n : ℕ) : Ticket (value ⟨242531343696953260502716978,293768974166354889453600768⟩ n) :=
  Row314FloorTable.interior (x:=⟨242531343696953260502716978,293768974166354889453600768⟩)
    (r:=Row314JointInterior.b41472_2404[0]'(by decide +kernel)) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_1 (n : ℕ) : Ticket (value ⟨2182782093272579344525120306,2643920767497194005082406912⟩ n) :=
  Row314FloorTable.interior (x:=⟨2182782093272579344525120306,2643920767497194005082406912⟩)
    (r:=Row314JointInterior.b41472_1714[1]'(by decide +kernel)) .b41472_1714Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_2 (n : ℕ) : Ticket (value ⟨26947927077439251162108466,32640997129594987717066752⟩ n) :=
  Row314FloorTable.interior (x:=⟨26947927077439251162108466,32640997129594987717066752⟩)
    (r:=Row314JointInterior.b41472_23140[0]'(by decide +kernel)) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_3 (n : ℕ) : Ticket (value ⟨2910376124363439125507715634,3525227689996258673443209216⟩ n) :=
  Row314FloorTable.interior (x:=⟨2910376124363439125507715634,3525227689996258673443209216⟩)
    (r:=Row314JointInterior.b13824_4274[1]'(by decide +kernel)) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_4 (n : ℕ) : Ticket (value ⟨10348003997736672446249656114,12534142897764475283353632768⟩ n) :=
  Row314FloorTable.interior (x:=⟨10348003997736672446249656114,12534142897764475283353632768⟩)
    (r:=Row314JointInterior.b13824_4274[2]'(by decide +kernel)) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_5 (n : ℕ) : Ticket (value ⟨1455188062181719562701576498,1762613844998129336721604608⟩ n) :=
  Row314FloorTable.interior (x:=⟨1455188062181719562701576498,1762613844998129336721604608⟩)
    (r:=Row314JointInterior.b4608_1202[3]'(by decide +kernel)) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_6 (n : ℕ) : Ticket (value ⟨862333666478056033808585266,1044511908147039606946136064⟩ n) :=
  Row314FloorTable.interior (x:=⟨862333666478056033808585266,1044511908147039606946136064⟩)
    (r:=Row314JointInterior.b41472_2404[0]'(by decide +kernel)) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_7 (n : ℕ) : Ticket (value ⟨17052985103692025984076082,20655630996071828164706304⟩ n) :=
  Row314FloorTable.interior (x:=⟨17052985103692025984076082,20655630996071828164706304⟩)
    (r:=Row314JointInterior.b41472_100[0]'(by decide +kernel)) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_8 (n : ℕ) : Ticket (value ⟨37469937971979549280306,45385907950353138057216⟩ n) :=
  Row314FloorTable.interior (x:=⟨37469937971979549280306,45385907950353138057216⟩)
    (r:=Row314JointInterior.b41472_22194[0]'(by decide +kernel)) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_9 (n : ℕ) : Ticket (value ⟨10348003997736672360395851570,12534142897764475283353632768⟩ n) :=
  Row314FloorTable.interior (x:=⟨10348003997736672360395851570,12534142897764475283353632768⟩)
    (r:=Row314JointInterior.b41472_19684[0]'(by decide +kernel)) .b41472_19684Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_10 (n : ℕ) : Ticket (value ⟨215583416619514007337395506,261127977036759901736534016⟩ n) :=
  Row314FloorTable.interior (x:=⟨215583416619514007337395506,261127977036759901736534016⟩)
    (r:=Row314JointInterior.b41472_28338[0]'(by decide +kernel)) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketB_11 (n : ℕ) : Ticket (value ⟨10105472654039719094650930,12240373923598120393900032⟩ n) :=
  Row314FloorTable.interior (x:=⟨10105472654039719094650930,12240373923598120393900032⟩)
    (r:=Row314JointInterior.b41472_22194[0]'(by decide +kernel)) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem atB (inv : Inv P) (n : ℕ) (low : Below old P (B (3462754+4194304*n))) :
    Q P (B (3462754+4194304*n)) := by
  have price : L*B (3462754+4194304*n) ≤ old (B (3462754+4194304*n)) := (price29 _).ge
  have pay : Q P (value pathB.caller n) := by
    apply Chain.sound inv testB n
    intro h mem
    simp only [pathB,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cheap (c:=value ⟨242531343696953260502716978,293768974166354889453600768⟩ n) low (ticketB_0 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨2182782093272579344525120306,2643920767497194005082406912⟩ n) low (ticketB_1 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨26947927077439251162108466,32640997129594987717066752⟩ n) low (ticketB_2 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨2910376124363439125507715634,3525227689996258673443209216⟩ n) low (ticketB_3 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨10348003997736672446249656114,12534142897764475283353632768⟩ n) low (ticketB_4 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨1455188062181719562701576498,1762613844998129336721604608⟩ n) low (ticketB_5 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨862333666478056033808585266,1044511908147039606946136064⟩ n) low (ticketB_6 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨17052985103692025984076082,20655630996071828164706304⟩ n) low (ticketB_7 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨37469937971979549280306,45385907950353138057216⟩ n) low (ticketB_8 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨10348003997736672360395851570,12534142897764475283353632768⟩ n) low (ticketB_9 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨215583416619514007337395506,261127977036759901736534016⟩ n) low (ticketB_10 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨10105472654039719094650930,12240373923598120393900032⟩ n) low (ticketB_11 n) (by norm_num [B,value] <;> omega) price
  rw [show value pathB.caller n=B (3462754+4194304*n) by simp only [pathB,value,B];omega] at pay
  exact pay

theorem classB (inv : Inv P) (r : t%4194304=3462754) :
    Below old P (B t) → Q P (B t) := by
  have a := atB inv (t/4194304)
  rw [show 3462754+4194304*(t/4194304)=t by omega] at a
  exact a

def pathC : Chain :=
  ⟨⟨89336282189227507090,797799163189801254912⟩,52,[
    ⟨⟨33685281566986835808676094770,300819429546347406800487186432⟩,false,90,88⟩,
    ⟨⟨2807106797248902958026755890,25068285795528950566707265536⟩,true,86,81⟩,
    ⟨⟨9473985440715047574971388466,84605464559910208162637021184⟩,true,78,78⟩,
    ⟨⟨49343674170390872788341298,440653461249532334180401152⟩,true,72,77⟩,
    ⟨⟨91052956752731582738067772210,813129569791363587531828363264⟩,false,72,74⟩,
    ⟨⟨701776699312225746402298162,6267071448882237641676816384⟩,true,86,77⟩,
    ⟨⟨14620347902338036392932146,130563988518379950868267008⟩,true,73,73⟩],43⟩

theorem testC : pathC.Valid := by decide +kernel

theorem ticketC_0 (n : ℕ) : Ticket (value ⟨33685281566986835808676094770,300819429546347406800487186432⟩ n) :=
  Row314FloorTable.direct (x:=⟨33685281566986835808676094770,300819429546347406800487186432⟩) (a:=⟨136054711090,77309411328⟩)
    (fun t => Row314DirectSupport.Donors.gate12 t)
    ⟨435720321605743060,3891110078048108544⟩ (by decide +kernel) (by decide +kernel) n

theorem ticketC_1 (n : ℕ) : Ticket (value ⟨2807106797248902958026755890,25068285795528950566707265536⟩ n) :=
  Row314FloorTable.paired (x:=⟨2807106797248902958026755890,25068285795528950566707265536⟩)
    (g:=Row314JointCheap.book729_600[0]'(by decide +kernel))
    (e:=Row314FootRank.b81_73[0]'(by decide +kernel))
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨24787644962460049505,221360928884514619392⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

theorem ticketC_2 (n : ℕ) : Ticket (value ⟨9473985440715047574971388466,84605464559910208162637021184⟩ n) :=
  Row314FloorTable.interior (x:=⟨9473985440715047574971388466,84605464559910208162637021184⟩)
    (r:=Row314JointInterior.b41472_33508[0]'(by decide +kernel)) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketC_3 (n : ℕ) : Ticket (value ⟨49343674170390872788341298,440653461249532334180401152⟩ n) :=
  Row314FloorTable.interior (x:=⟨49343674170390872788341298,440653461249532334180401152⟩)
    (r:=Row314JointInterior.b41472_2404[0]'(by decide +kernel)) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketC_4 (n : ℕ) : Ticket (value ⟨91052956752731582738067772210,813129569791363587531828363264⟩ n) :=
  Row314FloorTable.interior (x:=⟨91052956752731582738067772210,813129569791363587531828363264⟩)
    (r:=Row314JointInterior.b124416_42162[0]'(by decide +kernel)) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketC_5 (n : ℕ) : Ticket (value ⟨701776699312225746402298162,6267071448882237641676816384⟩ n) :=
  Row314FloorTable.interior (x:=⟨701776699312225746402298162,6267071448882237641676816384⟩)
    (r:=Row314JointInterior.b41472_100[0]'(by decide +kernel)) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem ticketC_6 (n : ℕ) : Ticket (value ⟨14620347902338036392932146,130563988518379950868267008⟩ n) :=
  Row314FloorTable.interior (x:=⟨14620347902338036392932146,130563988518379950868267008⟩)
    (r:=Row314JointInterior.b4608_1202[21]'(by decide +kernel)) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

theorem atC (inv : Inv P) (n : ℕ) (low : Below old P (B (30058974+268435456*n))) :
    Q P (B (30058974+268435456*n)) := by
  have price : L*B (30058974+268435456*n) ≤ old (B (30058974+268435456*n)) := (price29 _).ge
  have pay : Q P (value pathC.caller n) := by
    apply Chain.sound inv testC n
    intro h mem
    simp only [pathC,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cheap (c:=value ⟨33685281566986835808676094770,300819429546347406800487186432⟩ n) low (ticketC_0 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨2807106797248902958026755890,25068285795528950566707265536⟩ n) low (ticketC_1 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨9473985440715047574971388466,84605464559910208162637021184⟩ n) low (ticketC_2 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨49343674170390872788341298,440653461249532334180401152⟩ n) low (ticketC_3 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨91052956752731582738067772210,813129569791363587531828363264⟩ n) low (ticketC_4 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨701776699312225746402298162,6267071448882237641676816384⟩ n) low (ticketC_5 n) (by norm_num [B,value] <;> omega) price
    · exact cheap (c:=value ⟨14620347902338036392932146,130563988518379950868267008⟩ n) low (ticketC_6 n) (by norm_num [B,value] <;> omega) price
  rw [show value pathC.caller n=B (30058974+268435456*n) by simp only [pathC,value,B];omega] at pay
  exact pay

theorem classC (inv : Inv P) (r : t%268435456=30058974) :
    Below old P (B t) → Q P (B t) := by
  have a := atC inv (t/268435456)
  rw [show 30058974+268435456*(t/268435456)=t by omega] at a
  exact a


def Covered (t : ℕ) : Prop :=
  t%16777216=5782158 ∨ t%4194304=3462754 ∨ t%268435456=30058974

theorem exact_neighborhood :
    Covered t ↔ 2^24 ∣ Row314Ray29Periodic.X t+1 ∨
      2^22 ∣ Row314Ray29Periodic.X t+5 ∨ 2^28 ∣ Row314Ray29Periodic.X t+17 := by
  have align (a m r : ℕ) (ok : r < m ∧ m ∣ Row314Ray29Periodic.X r+a ∧
      Nat.Coprime m 847288609443) :
      t%m=r ↔ m ∣ Row314Ray29Periodic.X t+a := by
    obtain ⟨lt,dv,cop⟩ := ok
    have v := Nat.modEq_zero_iff_dvd.mpr dv
    have tr : Row314Ray29Periodic.X t+a=1426592066453+a+847288609443*t := by
      unfold Row314Ray29Periodic.X;omega
    have rr : Row314Ray29Periodic.X r+a=1426592066453+a+847288609443*r := by
      unfold Row314Ray29Periodic.X;omega
    rw [tr];rw [rr] at v
    constructor
    · intro eq
      have e : t ≡ r [MOD m] := eq.trans (Nat.mod_eq_of_lt lt).symm
      exact Nat.modEq_zero_iff_dvd.mp (((e.mul_left 847288609443).add_left (1426592066453+a)).trans v)
    intro h
    have s := (Nat.modEq_zero_iff_dvd.mpr h).trans v.symm
    have e : t ≡ r [MOD m] :=
      (Nat.ModEq.add_left_cancel' (1426592066453+a) s).cancel_left_of_coprime cop
    exact (show t%m=r%m from e).trans (Nat.mod_eq_of_lt lt)
  exact or_congr (align 1 (2^24) 5782158 (by decide +kernel))
    (or_congr (align 5 (2^22) 3462754 (by decide +kernel))
      (align 17 (2^28) 30058974 (by decide +kernel)))

theorem includes_deep (h : Row314Ray29Periodic.Deep t) : Covered t := by
  apply exact_neighborhood.mpr
  rcases h with a|a|a
  · exact .inl (dvd_trans (pow_dvd_pow 2 (by decide : 24 ≤ 1900)) a)
  · exact .inr (.inl (dvd_trans (pow_dvd_pow 2 (by decide : 22 ≤ 1900)) a))
  exact .inr (.inr (dvd_trans (pow_dvd_pow 2 (by decide : 28 ≤ 1900)) a))

theorem outside_table (h : Covered t) :
    ¬Row314DirectCrossedTable.Covered .row29 t := by
  have part {m r : ℕ} (hr : t%m=r)
      (chk : (Row314DirectCrossedTable.pages .row29).all (fun p =>
        decide (2^p.bits ∣ m ∧ r%2^p.bits ∉ p.residues))=true) :
      ¬Row314DirectCrossedTable.Covered .row29 t := by
    rintro ⟨p,mem,hit⟩
    obtain ⟨dv,ne⟩ := of_decide_eq_true (List.all_eq_true.mp chk p mem)
    apply ne
    rw [← hr,Nat.mod_mod_of_dvd _ dv]
    exact hit
  rcases h with h|h|h <;> exact part h (by decide +kernel)

theorem pay_old (inv : Inv P) (hit : Covered t) : Below old P (B t) → Q P (B t) := by
  rcases hit with r|r|r
  · exact classA inv r
  · exact classB inv r
  exact classC inv r

theorem pay (inv : Inv P) (hit : Covered t) : Below rank P (B t) → Q P (B t) :=
  (Row314CriticalHead.step inv _).mp (pay_old inv hit)

theorem sparse (hit : Covered t) : Row314CommonSparse.Paid (B t) :=
  fun _ inv => Row314CommonSparse.replay (b:=B t) (by unfold B;omega) inv (pay inv hit)

theorem outside (a : Row314CriticalTransfer.Active old (B t)) : ¬Covered t := by
  obtain ⟨_,P,inv,low,bad⟩ := a
  exact fun h => bad (pay_old inv h low)

def Remaining (P : ℕ → Prop) :=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t, parent h=B t → ¬Row314Ray29Starts.Covered t ∧ ¬Covered t) →
    Below rank P (parent h) → Q P (parent h)

theorem reduction (inv : Inv P) : Row314Ray29Periodic.Remaining P ↔ Remaining P := by
  refine ⟨fun prev h g no => prev h g (fun t e =>
    ⟨(no t e).1,fun d => (no t e).2 (includes_deep d)⟩),?_⟩
  intro rest h g before
  by_cases ex : ∃ t, parent h=B t ∧ Covered t
  · obtain ⟨v,e,a⟩ := ex
    rw [e]
    exact pay inv a
  exact rest h g (fun t e => ⟨(before t e).1,fun a => ex ⟨t,e,a⟩⟩)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray29Periodic.open_steps_iff.trans (reduction reachesOne_shortcut_invariant)

#print axioms classA
#print axioms classB
#print axioms classC
#print axioms exact_neighborhood
#print axioms includes_deep
#print axioms outside_table
#print axioms pay_old
#print axioms pay
#print axioms sparse
#print axioms outside
#print axioms reduction
#print axioms open_steps_iff
end CollatzConjecture.Row314Ray29Pivots
