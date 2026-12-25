import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 448..511 of the 515-row
last Middle cell-15 table (kelvinleung, n-277884a2ed; table SHA256
5593d1e7b0ed1250a80c5cf1c206ff30da0a092cfb29b1e9d9ae61afc757aa6e).
Each row: Shield (a+s*z) for all z, via LegacyH1 + CheapSix source + CarrySix Edge,
exactly the Row314MiddleTwoHelpers.Cell15Row3.D pattern. -/
namespace CollatzConjecture.Row314CrownShield515
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)

theorem shield_448 (z : ℕ) : Shield (1928833917081677169845266+2295070110674647573856256*z) := by
  have gate_mem : (Row314FootRank.b243_84[0]'(by decide)) ∈ Row314FootRank.b243_84 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_84[0]'(by decide)).form = ⟨203318290,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_168[4]'(by decide)) ∈ Row314IndependentOwnOne.replace243_168 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_168[4]'(by decide)).gate.form = ⟨16350401458,9663676416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14303791560389634773938+17019715481382426771456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_84, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_168, _, ticket_mem, 1480160442530+1761205026816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1507762,1119744⟩, _, .b243_84, _, gate_mem, 12774162273153179+15199648742375424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_449 (z : ℕ) : Shield (7715335668326714083010194+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_660[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_660 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_660[5]'(by decide)).gate.form = ⟨36829141426,19327352832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4339876313433776671693234+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_660, _, ticket_mem, 224545821207769+267181325549568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 11627326371296769631+13835058055282163712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_450 (z : ℕ) : Shield (23146007004980132903346322+27540841328095770886275072*z) := by
  have gate_mem : (Row314FootRank.b2187_20[5]'(by decide)) ∈ Row314FootRank.b2187_20 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_20[5]'(by decide)).form = ⟨2057265298,2038431744⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_81[43]'(by decide)) ∈ Row314IndependentOwnOne.replace243_81 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_81[43]'(by decide)).gate.form = ⟨75530674,56623104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨114430332483117112132018+136157723851059414171648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_20, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_81, _, ticket_mem, 2020912390869936+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨10170802,10077696⟩, _, .b2187_20, _, gate_mem, 11354810909469496+13510798882111488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_451 (z : ℕ) : Shield (15430671336653425351665298+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_315[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_315 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_315[5]'(by decide)).gate.form = ⟨110729913778,77309411328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨8679752626867551760311730+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_315, _, ticket_mem, 112272910603884+133590662774784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 7751550914197845006+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_452 (z : ℕ) : Shield (24716951816353307128118674+29410068351828833461075968*z) := by
  have gate_mem : (Row314FootRank.b729_459[12]'(by decide)) ∈ Row314FootRank.b729_459 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_459[12]'(by decide)).form = ⟨43802002,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_180[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_180 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_180[10]'(by decide)).gate.form = ⟨536233906,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3089618977044163391014834+3676258543978604182634496*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_459, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_180, _, ticket_mem, 7185466278648668+8549802417586176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5475250,3359232⟩, _, .b729_459, _, gate_mem, 919739683667029662+1094374709451030528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_453 (z : ℕ) : Shield (321472319513612886478738+382511685112441262309376*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_558[12]'(by decide)) ∈ Row314IndependentOwnOne.replace729_558 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_558[12]'(by decide)).gate.form = ⟨599851954,339738624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨76286888322078058021810+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_558, _, ticket_mem, 224545821207769+267181325549568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 68128865456816966+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_454 (z : ℕ) : Shield (23146007004980143104149650+27540841328095770886275072*z) := by
  have gate_mem : (Row314FootRank.b729_512[2]'(by decide)) ∈ Row314FootRank.b729_512 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_512[2]'(by decide)).form = ⟨1301498002,764411904⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_135[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_135 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_135[0]'(by decide)).gate.form = ⟨715945906,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨101715851096104144500658+121029087867608368152576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_512, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_135, _, ticket_mem, 168409365905827+200385994162176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5719474,3359232⟩, _, .b729_512, _, gate_mem, 30279495758585337+36028797018963968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_455 (z : ℕ) : Shield (20574228448871235658659538+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b243_169[15]'(by decide)) ∈ Row314FootRank.b243_169 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_169[15]'(by decide)).form = ⟨72038098,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_21[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_21 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_21[5]'(by decide)).gate.form = ⟨344665522,169869312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨542484539179222033968562+645488468627244630147072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_169, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_21, _, ticket_mem, 3193540568288295+3799912185593856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1899442,1119744⟩, _, .b243_169, _, gate_mem, 484471932137365355+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_456 (z : ℕ) : Shield (3575947890097427934610+8509857740691213385728*z) := by
  have gate_mem : (Row314FootRank.b729_251[11]'(by decide)) ∈ Row314FootRank.b729_251 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_251[11]'(by decide)).form = ⟨36134290,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨446993486262178491826+1063732217586401673216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_251, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 112272910603884+267181325549568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4516786,3359232⟩, _, .b729_251, _, gate_mem, 133064190345345+316659348799488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_457 (z : ℕ) : Shield (12714481387013077234450+30257271966902092038144*z) := by
  have gate_mem : (Row314FootRank.b2187_747[19]'(by decide)) ∈ Row314FootRank.b2187_747 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_747[19]'(by decide)).form = ⟨4748050,3538944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨36206472387236458218418+86162309624498535530496*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_747, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 20461737957558219+48693796581408768*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨13520818,10077696⟩, _, .b2187_747, _, gate_mem, 3592733139324350+8549802417586176*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_458 (z : ℕ) : Shield (101715851096104635190162+242058175735216736305152*z) := by
  have gate_mem : (Row314FootRank.b2187_2182[0]'(by decide)) ∈ Row314FootRank.b2187_2182 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_2182[0]'(by decide)).form = ⟨1206635410,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_632[11]'(by decide)) ∈ Row314IndependentOwnOne.replace729_632 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_632[11]'(by decide)).gate.form = ⟨802834354,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1697178393151709267890+4038858263648368852992*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_2182, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_632, _, ticket_mem, 3947094513416+9393093476352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨20133298,10077696⟩, _, .b2187_2182, _, gate_mem, 168409365905827+400771988324352*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_459 (z : ℕ) : Shield (180828179726408234321554+430325645751496420098048*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨101715851096104631805874+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 5389099708986527+12824703626379264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 272515461827269352+648518346341351424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_460 (z : ℕ) : Shield (1627453617537673826903314+3872930811763467780882432*z) := by
  have gate_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_376[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_376 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_376[0]'(by decide)).gate.form = ⟨5662868914,4831838208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1544809488522088827880882+3676258543978604182634496*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_376, _, ticket_mem, 319714655586846+760840571584512*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 1379609525500550864+3283124128353091584*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_461 (z : ℕ) : Shield (2169938156716898491917970+5163907749017957041176576*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1220590213153255401703858+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 129338393015676645+307792887033102336*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 1090061847309077253+2594073385365405696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_462 (z : ℕ) : Shield (13019628940301390335534738+30983446494107742247059456*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7323541278919532063738290+17428188652935605013970944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 776030358094059843+1846757322198614016*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 19621113251563389658+46693320936577302528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_463 (z : ℕ) : Shield (321472319513614594975378+765023370224882524618752*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨180828179726408209673650+430325645751496420098048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 45419243637878218+108086391056891904*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 484471932137367673+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_464 (z : ℕ) : Shield (964416958540843710776338+2295070110674647573856256*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_211[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_211 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_211[0]'(by decide)).gate.form = ⟨282194866,150994944⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨76286888322078457590706+181543631801412552228864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_211, _, ticket_mem, 505228097717485+1202315964973056*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 204386596370451970+486388759756013568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_465 (z : ℕ) : Shield (3857667834163375821241810+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b729_494[0]'(by decide)) ∈ Row314FootRank.b729_494 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_494[0]'(by decide)).form = ⟨31669714,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨686581994898706292403634+1633892686212712970059776*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_494, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 172451190687568893+410390516044136448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5636530,3359232⟩, _, .b729_494, _, gate_mem, 204386596370452022+486388759756013568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_466 (z : ℕ) : Shield (104157031522411125328463506+247867571952861937976475648*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_570[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_570 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_570[0]'(by decide)).gate.form = ⟨103329138610,57982058496⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨58588330231356257997260722+139425509223484840111767552*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_570, _, ticket_mem, 1010456195434972+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 156968906012507121262+373546567492618420224*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_467 (z : ℕ) : Shield (937413283701700180119382930+2230808147575757441788280832*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_196[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_196 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_196[0]'(by decide)).gate.form = ⟨409311154,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨37075427724530134076987314+88230205055486500383227904*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_196, _, ticket_mem, 163693903660465760+389550372651270144*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 33110628612013222732+78794979080474198016*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_468 (z : ℕ) : Shield (5143557112217834220698194+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b729_75[9]'(by decide)) ∈ Row314FootRank.b729_75 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_75[9]'(by decide)).form = ⟨1998862930,1811939328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9535861040259809231794+22692953975176569028608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_75, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 5389099708986527+12824703626379264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3705778,3359232⟩, _, .b729_75, _, gate_mem, 2838702727367388+6755399441055744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_469 (z : ℕ) : Shield (46292014009960499335284370+110163365312383083545100288*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[7]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[7]'(by decide)).gate.form = ⟨236603314,143327232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨26039257880602780876097458+61966892988215484494118912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 181676974551512867+432345564227567616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 69763958227780941560+166020696663385964544*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_470 (z : ℕ) : Shield (3429038074811888992415122+8160249282398746929266688*z) := by
  have gate_mem : (Row314FootRank.b27_13[23]'(by decide)) ∈ Row314FootRank.b27_13 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_13[23]'(by decide)).form = ⟨14052754,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_80[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_80 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_80[6]'(by decide)).gate.form = ⟨8044536754,7247757312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨45207044931602052146098+107581411437874105024512*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_13, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_80, _, ticket_mem, 6237383922437+14843406974976*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨185266,124416⟩, _, .b27_13, _, gate_mem, 363353949103025752+864691128455135232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_471 (z : ℕ) : Shield (30861342673306998897485458+73442243541588722363400192*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨17359505253735186879835570+41311261992143656329412608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 4360247389236308753+10376293541461622784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 46509305485187293379+110680464442257309696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_472 (z : ℕ) : Shield (22603522465801024877458+53790705718937052512256*z) := by
  have gate_mem : (Row314FootRank.b729_257[17]'(by decide)) ∈ Row314FootRank.b729_257 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_257[17]'(by decide)).form = ⟨3191698,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_462[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_462 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_462[0]'(by decide)).gate.form = ⟨34694578,21233664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨32183531010876849874354+76588719666220920471552*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_257, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_462, _, ticket_mem, 1515684293152459+3606947894919168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4544434,3359232⟩, _, .b729_257, _, gate_mem, 9580621704864935+22799473113563136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_473 (z : ℕ) : Shield (361656359452806867155026+860651291502992840196096*z) := by
  have gate_mem : (Row314FootRank.b243_212[29]'(by decide)) ∈ Row314FootRank.b243_212 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_212[29]'(by decide)).form = ⟨19888210,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_90[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_90 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_90[17]'(by decide)).gate.form = ⟨429466546,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨38143444161038224270258+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_212, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_90, _, ticket_mem, 99798142759006+237494511599616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2097586,1119744⟩, _, .b243_212, _, gate_mem, 34064432728407763+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_474 (z : ℕ) : Shield (207723532585877445953170+430325645751496420098048*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_588[14]'(by decide)) ∈ Row314IndependentOwnOne.replace729_588 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_588[14]'(by decide)).gate.form = ⟨4910663602,2717908992⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨116844487079556063348658+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_588, _, ticket_mem, 42990581150243+89060441849856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 313047858473604849+648518346341351424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_475 (z : ℕ) : Shield (1969526827480913336037394+4080124641199373464633344*z) := by
  have gate_mem : (Row314FootRank.b243_23[0]'(by decide)) ∈ Row314FootRank.b243_23 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_45[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_45 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_45[0]'(by decide)).gate.form = ⟨320690098,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨934755896636449102845874+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_23, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_45, _, ticket_mem, 3095321842817627+6412351813189632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1226674,1119744⟩, _, .b243_23, _, gate_mem, 834794289262946800+1729382256910270464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_476 (z : ℕ) : Shield (2626035769974551044208338+5440166188265831286177792*z) := by
  have gate_mem : (Row314FootRank.b243_55[0]'(by decide)) ∈ Row314FootRank.b243_55 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_55[0]'(by decide)).form = ⟨11581138,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_242[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_242 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_242[10]'(by decide)).gate.form = ⟨2413786546,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨311585298878816359249330+645488468627244630147072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_55, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_242, _, ticket_mem, 171962324600978+356241767399424*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1374130,1119744⟩, _, .b243_55, _, gate_mem, 278264763087648925+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_477 (z : ℕ) : Shield (23080392509541934704274+47813960639055157788672*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_437[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_437 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_437[0]'(by decide)).gate.form = ⟨241538482,150994944⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨12982720786617338271154+26895352859468526256128*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_437, _, ticket_mem, 85981162300488+178120883699712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 34783095385956087+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_478 (z : ℕ) : Shield (415447065171755358815890+860651291502992840196096*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_618[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_618 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_618[0]'(by decide)).gate.form = ⟨2232226738,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨233688974159112389333938+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_618, _, ticket_mem, 193457615176100+400771988324352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 626095716947210404+1297036692682702848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_479 (z : ℕ) : Shield (7878107309923648036574866+16320498564797493858533376*z) := by
  have gate_mem : (Row314FootRank.b729_269[0]'(by decide)) ∈ Row314FootRank.b729_269 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_269[0]'(by decide)).form = ⟨6461074,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5608535379818690838538162+11618792435290403342647296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_269, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 297150896910492093+615585774066204672*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4599730,3359232⟩, _, .b729_269, _, gate_mem, 1669588578525892476+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_480 (z : ℕ) : Shield (212708897367938740966079314+440653461249532334180401152*z) := by
  have gate_mem : (Row314FootRank.b243_48[5]'(by decide)) ∈ Row314FootRank.b243_48 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_48[5]'(by decide)).form = ⟨114506578,95551488⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_36[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_36 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_36[0]'(by decide)).gate.form = ⟨59430322,56623104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2492682391030532120696242+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_48, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_36, _, ticket_mem, 44022355097850730+91197892454252544*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1341874,1119744⟩, _, .b243_48, _, gate_mem, 2226118104701192522+4611686018427387904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_481 (z : ℕ) : Shield (48068265194047045150354+71720940958582736683008*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨27038399171651462897074+40343029289202789384192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2059, _, ticket_mem, 636687082635652+949978046398464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 72440841402101183+108086391056891904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_482 (z : ℕ) : Shield (4614553458628516330473106+6885210332023942721568768*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_27[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_27 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_27[17]'(by decide)).gate.form = ⟨778642354,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2595686320478540435891122+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_27, _, ticket_mem, 6791328881446984+10133099161583616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 2318106924867237899+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_483 (z : ℕ) : Shield (1025456324139670307448466+1530046740449765049237504*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨576819182328564547939762+860651291502992840196096*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 144881682804202369+216172782113783808*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 1545404616578158617+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_484 (z : ℕ) : Shield (27687320751771098832504466+41311261992143656329412608*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_657[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_657 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_657[6]'(by decide)).gate.form = ⟨1148425138,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨15574117922871243093283762+23237584870580806685294592*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_657, _, ticket_mem, 25785826846744024+38474110879137792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 41725924647610283492+62257761248769736704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_485 (z : ℕ) : Shield (498371773531879779180807826+743602715858585813929426944*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_73[8]'(by decide)) ∈ Row314IndependentOwnOne.replace243_73 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_73[8]'(by decide)).gate.form = ⟨6286234546,4831838208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨280334122611682375789204402+418276527670454520335302656*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_73, _, ticket_mem, 58018110405174057+86566749478060032*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 751066643656985103172+1120639702477855260672*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_486 (z : ℕ) : Shield (885994264056675138048074386+1321960383748597002541203456*z) := by
  have gate_mem : (Row314FootRank.b243_83[0]'(by decide)) ∈ Row314FootRank.b243_83 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_83[0]'(by decide)).form = ⟨810787474,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_81[43]'(by decide)) ∈ Row314IndependentOwnOne.replace243_81 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_81[43]'(by decide)).gate.form = ⟨75530674,56623104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1642582749677826374402482+2450839029319069455089664*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_83, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_81, _, ticket_mem, 29009055202587027+43283374739030016*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1503154,1119744⟩, _, .b243_83, _, gate_mem, 1466927038392548987+2188749418902061056*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_487 (z : ℕ) : Shield (166123924510626587374466770+247867571952861937976475648*z) := by
  have gate_mem : (Row314FootRank.b729_34[8]'(by decide)) ∈ Row314FootRank.b729_34 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_34[8]'(by decide)).form = ⟨133379794,127401984⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_21[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_21 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_21[5]'(by decide)).gate.form = ⟨344665522,169869312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4380220665807536971787698+6535570744850851880239104*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_34, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_21, _, ticket_mem, 25785826846744023+38474110879137792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3516850,3359232⟩, _, .b729_34, _, gate_mem, 1303935145237821314+1945555039024054272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_488 (z : ℕ) : Shield (10938200790823149829769362+16320498564797493858533376*z) := by
  have gate_mem : (Row314FootRank.b81_37[16]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[16]'(by decide)).form = ⟨220350610,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨27038399171651462897074+40343029289202789384192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2059, _, ticket_mem, 636687082635652+949978046398464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 72440841402101183+108086391056891904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_489 (z : ℕ) : Shield (295331421352225044696686290+440653461249532334180401152*z) := by
  have gate_mem : (Row314FootRank.b243_104[14]'(by decide)) ∈ Row314FootRank.b243_104 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_104[14]'(by decide)).form = ⟨3883425490,2717908992⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_618[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_618 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_618[0]'(by decide)).gate.form = ⟨2232226738,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨121672796272431582745522+181543631801412552228864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_104, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_618, _, ticket_mem, 100725886120092+150289495621632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1599922,1119744⟩, _, .b243_104, _, gate_mem, 108661262103151775+162129586585337856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_490 (z : ℕ) : Shield (6152737944838056281788114+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b243_126[0]'(by decide)) ∈ Row314FootRank.b243_126 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_126[0]'(by decide)).form = ⟨114708178,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨91254597204324199003570+136157723851059414171648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_126, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 19339370135058126+28855583159353344*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1701298,1119744⟩, _, .b243_126, _, gate_mem, 81495946577364288+121597189939003392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_491 (z : ℕ) : Shield (35433182375298044167438738+41311261992143656329412608*z) := by
  have gate_mem : (Row314FootRank.b729_488[0]'(by decide)) ∈ Row314FootRank.b729_488 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_488[0]'(by decide)).form = ⟨2016919954,1207959552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[0]'(by decide)).gate.form = ⟨498522034,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨98536643797272774498226+114883079499331380707328*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_488, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 326291202827534+380420285792256*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5608882,3359232⟩, _, .b729_488, _, gate_mem, 29333086788073217+34199209670344704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_492 (z : ℕ) : Shield (13998294271722683144497042+16320498564797493858533376*z) := by
  have gate_mem : (Row314FootRank.b81_25[0]'(by decide)) ∈ Row314FootRank.b81_25 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_25[0]'(by decide)).form = ⟨6186898,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_125[6]'(by decide)) ∈ Row314IndependentOwnOne.replace243_125 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_125[6]'(by decide)).gate.form = ⟨514700722,339738624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1107286949228063803422130+1290976937254489260294144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_25, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_125, _, ticket_mem, 3259231865341467+3799912185593856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨489394,373248⟩, _, .b81_25, _, gate_mem, 2966625271208590007+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_493 (z : ℕ) : Shield (125984648445504186336593554+146884487083177444726800384*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_234[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_234 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_234[0]'(by decide)).gate.form = ⟨1185943474,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨70866364750596104814333874+82622523984287312658825216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_234, _, ticket_mem, 117332347152292900+136796838681378816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 189864017357349817852+221360928884514619392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_494 (z : ℕ) : Shield (1133861836009537362461304466+1321960383748597002541203456*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨637797282755364766384483762+743602715858585813929426944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 160197764645263864369+186773283746309210112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 1708776156216147886617+1992248359960631574528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_495 (z : ℕ) : Shield (12976018936266372964498+15128635983451046019072*z) := by
  have gate_mem : (Row314FootRank.b2187_21[8]'(by decide)) ∈ Row314FootRank.b2187_21 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_21[8]'(by decide)).form = ⟨57172114,56623104⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_580[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_580 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_580[10]'(by decide)).gate.form = ⟨4338520498,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2309452588998580539826+2692572175765579235328*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_21, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_580, _, ticket_mem, 955931258282+1114512556032*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨10175410,10077696⟩, _, .b2187_21, _, gate_mem, 229164740531821+267181325549568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_496 (z : ℕ) : Shield (47244243167064069744938770+55081682656191541772550144*z) := by
  have gate_mem : (Row314FootRank.b243_205[18]'(by decide)) ∈ Row314FootRank.b243_205 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_205[18]'(by decide)).form = ⟨52219666,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_71[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_71 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_71[5]'(by decide)).gate.form = ⟨259647922,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1868546726822358227216818+2178523581616950626746368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_205, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_71, _, ticket_mem, 16499861318291187+19237055439568896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2065330,1119744⟩, _, .b243_205, _, gate_mem, 1668726715054832377+1945555039024054272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_497 (z : ℕ) : Shield (72508118152249944082+78794979080474198016*z) := by
  have gate_mem : (Row314FootRank.b729_14[17]'(by decide)) ∈ Row314FootRank.b729_14 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_14[17]'(by decide)).form = ⟨10823698,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_571[3]'(by decide)) ∈ Row314IndependentOwnOne.replace729_571 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_571[3]'(by decide)).gate.form = ⟨8179795378,4586471424⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨22942021759110333874+24931223849681289216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_14, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_571, _, ticket_mem, 5002107204+5435817984*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3424690,3359232⟩, _, .b729_14, _, gate_mem, 6829543704962+7421703487488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_498 (z : ℕ) : Shield (18562078246976153077906+20171514644601394692096*z) := by
  have gate_mem : (Row314FootRank.b81_37[16]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[16]'(by decide)).form = ⟨220350610,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_169[12]'(by decide)) ∈ Row314IndependentOwnOne.replace729_169 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_169[12]'(by decide)).gate.form = ⟨279042994,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨45884043518221081522+49862447699362578432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_169, _, ticket_mem, 202585341833+220150628352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 122931786689334+133590662774784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_499 (z : ℕ) : Shield (593986503903233774700178+645488468627244630147072*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_127[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_127 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_127[0]'(by decide)).gate.form = ⟨57499570,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨334117408445568998268850+363087263602825104457728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_127, _, ticket_mem, 8851088641632105+9618527719784448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 895161952496916253+972777519512027136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_500 (z : ℕ) : Shield (527988003469541185988242+573767527668661893464064*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨296993251951616917118386+322744234313622315073536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2059, _, ticket_mem, 6993452753882156+7599824371187712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 795699513330592305+864691128455135232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_501 (z : ℕ) : Shield (6335856041634497115252370+6885210332023942721568768*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_515[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_515 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_515[0]'(by decide)).gate.form = ⟨16105906,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3563919023419404627329458+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_515, _, ticket_mem, 377646448709636753+410390516044136448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 9548394159967112019+10376293541461622784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_502 (z : ℕ) : Shield (8447808055512647863748242+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_384[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_384 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_384[5]'(by decide)).gate.form = ⟨9337716658,6115295232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4751892031225864423358386+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_384, _, ticket_mem, 777050305986904+844424930131968*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 12731192213289460152+13835058055282163712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_503 (z : ℕ) : Shield (1877290679002815469719442+2040062320599686732316672*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_378[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_378 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_378[0]'(by decide)).gate.form = ⟨229318066,150994944⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨445489877927425936661938+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_378, _, ticket_mem, 2950362880544038+3206175906594816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 397849756665296653+432345564227567616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_504 (z : ℕ) : Shield (7509162716011255850444818+8160249282398746929266688*z) := by
  have gate_mem : (Row314FootRank.b729_335[17]'(by decide)) ∈ Row314FootRank.b729_335 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_335[17]'(by decide)).form = ⟨881698834,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨41764676055696148032946+45385907950353138057216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_335, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 10490179130823242+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4903858,3359232⟩, _, .b729_335, _, gate_mem, 12432804895790509+13510798882111488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_505 (z : ℕ) : Shield (22527488148033755042638354+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b729_297[0]'(by decide)) ∈ Row314FootRank.b729_297 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_297[0]'(by decide)).form = ⟨26569234,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_172[13]'(by decide)) ∈ Row314IndependentOwnOne.replace729_172 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_172[13]'(by decide)).gate.form = ⟨23075934130,10319560704⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4009408901346827984883634+4357047163233901253492736*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_297, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_172, _, ticket_mem, 388525152993451+422212465065984*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4728754,3359232⟩, _, .b729_297, _, gate_mem, 1193549269995888340+1297036692682702848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_506 (z : ℕ) : Shield (16038356592322336389296914+16320498564797493858533376*z) := by
  have gate_mem : (Row314FootRank.b243_224[5]'(by decide)) ∈ Row314FootRank.b243_224 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_224[5]'(by decide)).form = ⟨72577810,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨475747149894327117016498+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_224, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 119495068433302165+121597189939003392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2152882,1119744⟩, _, .b243_224, _, gate_mem, 424871354429518814+432345564227567616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_507 (z : ℕ) : Shield (251786207020014767195794+430325645751496420098048*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨141629741448758306547634+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 7503813714385472+12824703626379264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 126484036930546897+216172782113783808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_508 (z : ℕ) : Shield (11215708212961664560018+15128635983451046019072*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨443590022094675209650+598349372392350941184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 111418050656334+150289495621632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 396153069000301+534362651099136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_509 (z : ℕ) : Shield (35462199056980090224264850+44115102527743250191613952*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[7]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[7]'(by decide)).gate.form = ⟨236603314,143327232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19947486969551300751148978+24814745171855578232782848*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 139174438040855352+173133498956120064*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 53442984207688455800+66483263599150104576*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_510 (z : ℕ) : Shield (32429994565139541182098+40343029289202789384192*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨18241871942890991914930+22692953975176569028608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 966489153061494+1202315964973056*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 48873328036294880+60798594969501696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_511 (z : ℕ) : Shield (518879913042232774076050+645488468627244630147072*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨291869951086255935417778+363087263602825104457728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 73309992054442337+91197892454252544*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 781973248580718275+972777519512027136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
