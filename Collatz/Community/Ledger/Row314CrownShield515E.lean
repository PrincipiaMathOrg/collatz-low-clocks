import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 256..319 of the 515-row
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

theorem shield_256 (z : ℕ) : Shield (1216003910599801048978+1680959553716782891008*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨288563428003663725490+398899581594900627456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 163078832557770+225434243432448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 257704821819686+356241767399424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_257 (z : ℕ) : Shield (6485354189865611413138+8965117619822842085376*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_448[8]'(by decide)) ∈ Row314IndependentOwnOne.replace729_448 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_448[8]'(by decide)).gate.form = ⟨1462902706,905969664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3648011731799406419890+5042878661150348673024*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_448, _, ticket_mem, 4026637840931+5566277615616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 9773693983087400+13510798882111488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_258 (z : ℕ) : Shield (103765667037849952610194+143441881917165473366016*z) := by
  have gate_mem : (Row314FootRank.b81_25[0]'(by decide)) ∈ Row314FootRank.b81_25 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_25[0]'(by decide)).form = ⟨6186898,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_134[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_134 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_134[0]'(by decide)).gate.form = ⟨20838322,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨8208026396548677892018+11346476987588284514304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_25, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_134, _, ticket_mem, 217438443410361+300578991243264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨489394,373248⟩, _, .b81_25, _, gate_mem, 21990811461946688+30399297484750848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_259 (z : ℕ) : Shield (553416890868531062008210+765023370224882524618752*z) := by
  have gate_mem : (Row314FootRank.b243_178[0]'(by decide)) ∈ Row314FootRank.b243_178 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_178[0]'(by decide)).form = ⟨65431954,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_62[13]'(by decide)) ∈ Row314IndependentOwnOne.replace729_62 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_62[13]'(by decide)).gate.form = ⟨466634674,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16416052793097295906738+22692953975176569028608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_178, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_62, _, ticket_mem, 38178492121434+52776558133248*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1940914,1119744⟩, _, .b243_178, _, gate_mem, 14660540974631071+20266198323167232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_260 (z : ℕ) : Shield (1660250672605593128273554+2295070110674647573856256*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_270[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_270 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_270[10]'(by decide)).gate.form = ⟨523838386,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨933891003340646134653874+1290976937254489260294144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_270, _, ticket_mem, 2443423495771844+3377699720527872*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 2502065659670369658+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_261 (z : ℕ) : Shield (6641002690422372511988626+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_122[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_122 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_122[0]'(by decide)).gate.form = ⟨4534646194,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨787970534068670175983026+1089261790808475313373184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_122, _, ticket_mem, 434876886820719+601157982486528*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 703705966782291465+972777519512027136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_262 (z : ℕ) : Shield (39846016142534382849230482+55081682656191541772550144*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_270[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_270 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_270[10]'(by decide)).gate.form = ⟨523838386,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨22413384080175590352692146+30983446494107742247059456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_270, _, ticket_mem, 58642163898524505+81064793292668928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 60049575832089094522+83010348331692982272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_263 (z : ℕ) : Shield (8854670253896529720273298+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b243_178[0]'(by decide)) ∈ Row314FootRank.b243_178 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_178[0]'(by decide)).form = ⟨65431954,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_334[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_334 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_334[17]'(by decide)).gate.form = ⟨7927364530,5435817984⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨262656844689557705325490+363087263602825104457728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_178, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_334, _, ticket_mem, 48319654091190+66795331387392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1940914,1119744⟩, _, .b243_178, _, gate_mem, 234568655594098029+324259173170675712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_264 (z : ℕ) : Shield (26564010761689590878807698+36721121770794361181700096*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14942256053450394869329330+20655630996071828164706304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 3753098489505568733+5188146770730811392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 40033050554726066499+55340232221128654848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_265 (z : ℕ) : Shield (188899632083125320898708882+261127977036759901736534016*z) := by
  have gate_mem : (Row314FootRank.b243_240[11]'(by decide)) ∈ Row314FootRank.b243_240 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_240[11]'(by decide)).form = ⟨3603039634,1811939328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨116736375417580802862514+161372117156811157536768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_240, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 87963245847786459+121597189939003392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2226610,1119744⟩, _, .b243_240, _, gate_mem, 104252735819598766+144115188075855872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_266 (z : ℕ) : Shield (566698896249375807834007186+783383931110279705209602048*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨318768129140273891906629042+440653461249532334180401152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 80066101109451831934+110680464442257309696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 854038411834152873977+1180591620717411303424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_267 (z : ℕ) : Shield (755598528332503107948942994+1044511908147039606946136064*z) := by
  have gate_mem : (Row314FootRank.b729_269[0]'(by decide)) ∈ Row314FootRank.b729_269 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_269[0]'(by decide)).form = ⟨6461074,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_651[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_651 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_651[0]'(by decide)).gate.form = ⟨1715181490,905969664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨537921217924213638373808050+743602715858585813929426944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_269, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_651, _, ticket_mem, 593751909472560040+820781032088272896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4599730,3359232⟩, _, .b729_269, _, gate_mem, 160132202218904094260+221360928884514619392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_268 (z : ℕ) : Shield (4980752017816810523526802+6885210332023942721568768*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_618[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_618 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_618[0]'(by decide)).gate.form = ⟨2232226738,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2801673010021955919483826+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_618, _, ticket_mem, 2319343396377194+3206175906594816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 2502065659670385300+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_269 (z : ℕ) : Shield (29884512106900869550286482+41311261992143656329412608*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16810038060131739122036146+23237584870580806685294592*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 4222235800693776101+5836665117072162816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 45037181874066945091+62257761248769736704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_270 (z : ℕ) : Shield (491926125216475102026898+680020773533228910772224*z) := by
  have gate_mem : (Row314FootRank.b729_573[1]'(by decide)) ∈ Row314FootRank.b729_573 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_573[1]'(by decide)).form = ⟨269720722,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨10944035195398265056690+15128635983451046019072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_573, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 8246554298230028+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨6000562,3359232⟩, _, .b729_573, _, gate_mem, 3257897994362479+4503599627370496*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_271 (z : ℕ) : Shield (8854670253896552200357522+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b729_277[0]'(by decide)) ∈ Row314FootRank.b729_277 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_277[0]'(by decide)).form = ⟨2500937362,1811939328⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16416052793097398259634+22692953975176569028608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_277, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 869753773641447+1202315964973056*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4636594,3359232⟩, _, .b729_277, _, gate_mem, 4886846991543720+6755399441055744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_272 (z : ℕ) : Shield (3242677094932828271122+4482558809911421042688*z) := by
  have gate_mem : (Row314FootRank.b243_206[0]'(by decide)) ∈ Row314FootRank.b243_206 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_206[0]'(by decide)).form = ⟨17445394,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_117[6]'(by decide)) ∈ Row314IndependentOwnOne.replace243_117 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_117[6]'(by decide)).gate.form = ⟨188818354,127401984⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨384751237338221323186+531866108793200836608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_206, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_117, _, ticket_mem, 3019978380698+4174708211712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2069938,1119744⟩, _, .b243_206, _, gate_mem, 343606429092917+474989023199232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_273 (z : ℕ) : Shield (77824250278387755918994+107581411437874105024512*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨43776140781593112704434+60514543933804184076288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 9277373585508793+12824703626379264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 117284327797049447+162129586585337856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_274 (z : ℕ) : Shield (700418252505490115356306+968232702940866945220608*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨393985267034338189887922+544630895404237656686592*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 41748181134789591+57711166318706688*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 1055558950173445509+1459166279268040704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_275 (z : ℕ) : Shield (92236148478089236793746+127503895037480420769792*z) := by
  have gate_mem : (Row314FootRank.b729_255[0]'(by decide)) ∈ Row314FootRank.b729_255 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_255[0]'(by decide)).form = ⟨101927314,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4104013198274356300210+5673238493794142257152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_255, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 434876886820723+601157982486528*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4535218,3359232⟩, _, .b729_255, _, gate_mem, 1221711747885931+1688849860263936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_276 (z : ℕ) : Shield (7471128026725246526138002+10327815498035914082353152*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4202509515032951170952626+5809396217645201671323648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 1055558950173448141+1459166279268040704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 11259295468516780185+15564440312192434176*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_277 (z : ℕ) : Shield (59769024213801971246515858+82622523984287312658825216*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_78[14]'(by decide)) ∈ Row314IndependentOwnOne.replace243_78 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_78[14]'(by decide)).gate.form = ⟨15971743666,6879707136⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨33620076120263608826165170+46475169741161613370589184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_78, _, ticket_mem, 4886846991543739+6755399441055744*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 90074363748134240038+124515522497539473408*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_278 (z : ℕ) : Shield (4427335126948288488428242+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b243_39[0]'(by decide)) ∈ Row314FootRank.b243_39 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_39[0]'(by decide)).form = ⟨11222799058,9663676416⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_217[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_217 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_217[0]'(by decide)).gate.form = ⟨53610418,28311552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨513001649784295131058+709154811724267782144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_39, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_217, _, ticket_mem, 18119870284195+25048249270272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1300402,1119744⟩, _, .b243_39, _, gate_mem, 458141905457224+633318697598976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_279 (z : ℕ) : Shield (8854670253896559643051666+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_380[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_380 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_380[0]'(by decide)).gate.form = ⟨459464626,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4980752017816814799216562+6885210332023942721568768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_380, _, ticket_mem, 16493108596460072+22799473113563136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 13344350184908733064+18446744073709551616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_280 (z : ℕ) : Shield (318768129140276153978570386+440653461249532334180401152*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_721[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_721 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_721[5]'(by decide)).gate.form = ⟨450543538,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨179307072641405336612945842+247867571952861937976475648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_721, _, ticket_mem, 791669212630083544+1094374709451030528*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 160132202218904800214+221360928884514619392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_281 (z : ℕ) : Shield (7870818003463634183786386+10880332376531662572355584*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_542[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_542 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_542[0]'(by decide)).gate.form = ⟨39771068338,14495514624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1867782006681311627597746+2581953874508978520588288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_542, _, ticket_mem, 128852410909842+178120883699712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 1668043773113597060+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_282 (z : ℕ) : Shield (70837362031172707877078674+97922991388784963151200256*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_945[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_945 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_945[0]'(by decide)).gate.form = ⟨1946245042,1358954496⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨39846016142534648180856754+55081682656191541772550144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_945, _, ticket_mem, 29321081949262447+40532396646334464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 106754801479270212246+147573952589676412928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_283 (z : ℕ) : Shield (141674724062345010315544210+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_148[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_148 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_148[0]'(by decide)).gate.form = ⟨60762034,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨79692032285069068302493618+110163365312383083545100288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_148, _, ticket_mem, 2111117900346890244+2918332558536081408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 213509602958539813480+295147905179352825856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_284 (z : ℕ) : Shield (141674724062345413511194258+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨79692032285069295100046770+110163365312383083545100288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 20016525277363164478+27670116110564327424*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 213509602958540421113+295147905179352825856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_285 (z : ℕ) : Shield (283349448124690572380944018+391691965555139852604801024*z) := by
  have gate_mem : (Row314FootRank.b243_157[2]'(by decide)) ∈ Row314FootRank.b243_157 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_157[2]'(by decide)).form = ⟨69940882,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_125[9]'(by decide)) ∈ Row314IndependentOwnOne.replace243_125 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_125[9]'(by decide)).gate.form = ⟨7320186802,4831838208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7471128026725239701450674+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_157, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_125, _, ticket_mem, 1546228930918134+2137450604396544*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1844146,1119744⟩, _, .b243_157, _, gate_mem, 6672175092454382162+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_286 (z : ℕ) : Shield (125933088055418145058384594+174085318024506601157689344*z) := by
  have gate_mem : (Row314FootRank.b729_132[0]'(by decide)) ∈ Row314FootRank.b729_132 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_132[0]'(by decide)).form = ⟨89189074,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_693[11]'(by decide)) ∈ Row314IndependentOwnOne.replace729_693 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_693[11]'(by decide)).gate.form = ⟨745612210,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5603346020043934799045554+7745861623526935561764864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_132, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_693, _, ticket_mem, 14660540974631222+20266198323167232*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3968434,3359232⟩, _, .b729_132, _, gate_mem, 1668043773113597035+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_287 (z : ℕ) : Shield (377799264166254456863723410+522255954073519803473068032*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨89653536320702961931528114+123933785976430968988237824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 4750015275780516832+6566248256706183168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 80066101109452662332+110680464442257309696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_288 (z : ℕ) : Shield (755598528332507137046412178+1044511908147039606946136064*z) := by
  have gate_mem : (Row314FootRank.b729_565[0]'(by decide)) ∈ Row314FootRank.b729_565 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_565[0]'(by decide)).form = ⟨804191122,452984832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_236[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_236 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_236[0]'(by decide)).gate.form = ⟨18608050,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5603346020043921945259954+7745861623526935561764864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_565, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_236, _, ticket_mem, 593751909472563206+820781032088272896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5963698,3359232⟩, _, .b729_565, _, gate_mem, 1668043773113593208+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_289 (z : ℕ) : Shield (1475778375649384165240210+2040062320599686732316672*z) := by
  have gate_mem : (Row314FootRank.b243_217[1]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[1]'(by decide)).form = ⟨285961618,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_169[12]'(by decide)) ∈ Row314IndependentOwnOne.replace729_169 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_169[12]'(by decide)).gate.form = ⟨279042994,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨10944035195397959965618+15128635983451046019072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_169, _, ticket_mem, 48319654091189+66795331387392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 9773693983087168+13510798882111488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_290 (z : ℕ) : Shield (31483272013853828128444306+43521329506126650289422336*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[1]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[1]'(by decide)).gate.form = ⟨1800217522,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7471128026725078354699186+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 6184915723672407+8549802417586176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 6672175092454238070+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_291 (z : ℕ) : Shield (251866176110832770739104338+348170636049013202315378688*z) := by
  have gate_mem : (Row314FootRank.b729_328[0]'(by decide)) ∈ Row314FootRank.b729_328 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_328[0]'(by decide)).form = ⟨6842962,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_54[19]'(by decide)) ∈ Row314IndependentOwnOne.replace243_54 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_54[19]'(by decide)).gate.form = ⟨537994162,127401984⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨179307072641403408075006898+247867571952861937976475648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_328, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_54, _, ticket_mem, 1407411933564577829+1945555039024054272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4871602,3359232⟩, _, .b729_328, _, gate_mem, 53377400739634359303+73786976294838206464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_292 (z : ℕ) : Shield (79692032285068415844329938+110163365312383083545100288*z) := by
  have gate_mem : (Row314FootRank.b729_491[23]'(by decide)) ∈ Row314FootRank.b729_491 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_491[23]'(by decide)).form = ⟨12131346898,7247757312⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[5]'(by decide)).gate.form = ⟨569600434,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨36936118784468889332146+51059146444147280314368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_491, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 96639308182381+133590662774784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5622706,3359232⟩, _, .b729_491, _, gate_mem, 10995405730973295+15199648742375424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_293 (z : ℕ) : Shield (43776140781592951009426+60514543933804184076288*z) := by
  have gate_mem : (Row314FootRank.b243_189[25]'(by decide)) ∈ Row314FootRank.b243_189 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_189[25]'(by decide)).form = ⟨302133394,169869312⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_417[3]'(by decide)) ∈ Row314IndependentOwnOne.replace729_417 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_417[3]'(by decide)).gate.form = ⟨7210903474,4586471424⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨288563428003664471986+398899581594900627456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_189, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_417, _, ticket_mem, 62916216263+86973087744*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1991602,1119744⟩, _, .b243_189, _, gate_mem, 257704821819686+356241767399424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_294 (z : ℕ) : Shield (368944593912356352659218+510015580149921683079168*z) := by
  have gate_mem : (Row314FootRank.b729_383[0]'(by decide)) ∈ Row314FootRank.b729_383 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_383[0]'(by decide)).form = ⟨115183378,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_44[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_44 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_44[0]'(by decide)).gate.form = ⟨160138162,150994944⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16416052793097398748082+22692953975176569028608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_383, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_44, _, ticket_mem, 108719221705180+150289495621632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5125042,3359232⟩, _, .b729_383, _, gate_mem, 4886846991543720+6755399441055744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_295 (z : ℕ) : Shield (425024172187034574010137490+587537948332709778907201536*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨50430114180395215568585650+69712754611742420055883776*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 28500091654682987675+39397489540237099008*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 45037181874066943486+62257761248769736704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_296 (z : ℕ) : Shield (540446182488803905426+747093134985236840448*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨128250412446073583026+177288702931066945536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 27179805426294+37572373905408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 114535476364305+158329674399744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_297 (z : ℕ) : Shield (2951556751298862784147474+4080124641199373464633344*z) := by
  have gate_mem : (Row314FootRank.b243_23[0]'(by decide)) ∈ Row314FootRank.b243_23 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_236[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_236 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_236[0]'(by decide)).gate.form = ⟨18608050,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010983704194994+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_23, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_236, _, ticket_mem, 148437977368141141+205195258022068224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1226674,1119744⟩, _, .b243_23, _, gate_mem, 1251032829835197780+1729382256910270464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_298 (z : ℕ) : Shield (106256043046759061015181010+146884487083177444726800384*z) := by
  have gate_mem : (Row314FootRank.b243_169[15]'(by decide)) ∈ Row314FootRank.b243_169 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_169[15]'(by decide)).form = ⟨72038098,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_76[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_76 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_76[0]'(by decide)).gate.form = ⟨39062962,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2801673010021967429111218+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_169, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_76, _, ticket_mem, 74218988684070571+102597629011034112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1899442,1119744⟩, _, .b243_169, _, gate_mem, 2502065659670395579+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_299 (z : ℕ) : Shield (23612454010390874870828818+32640997129594987717066752*z) := by
  have gate_mem : (Row314FootRank.b243_205[18]'(by decide)) ∈ Row314FootRank.b243_205 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_205[18]'(by decide)).form = ⟨52219666,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_117[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_117 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_117[5]'(by decide)).gate.form = ⟨671354290,452984832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨933891003340654719012274+1290976937254489260294144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_205, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_117, _, ticket_mem, 2061638574557512+2849934139195392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2065330,1119744⟩, _, .b243_205, _, gate_mem, 834021886556797551+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_300 (z : ℕ) : Shield (152000488824974263954+420239888429195722752*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_627[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_627 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_627[0]'(by decide)).gate.form = ⟨210669490,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨85500274964048023474+236384937241422594048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_627, _, ticket_mem, 754994595173+2087354105856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 229070952728608+633318697598976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_301 (z : ℕ) : Shield (131328422344777812674194+363087263602825104457728*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨73872237568937519629234+204236585776589121257472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 15655567925545907+43283374739030016*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 65972434385839547+182395784908505088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_302 (z : ℕ) : Shield (393985267034333451495058+1089261790808475313373184*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨221616712706812566465970+612709757329767363772416*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 55664241513052120+153896443516551168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 197917303157518651+547187354725515264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_303 (z : ℕ) : Shield (155648500556773707261586+430325645751496420098048*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨87552281563185210334642+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2059, _, ticket_mem, 2061638574557483+5699868278390784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 234568655594096177+648518346341351424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_304 (z : ℕ) : Shield (2801673010021928542185106+7745861623526935561764864*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1575941068137334804979122+4357047163233901253492736*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2059, _, ticket_mem, 37109494342034768+102597629011034112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 4222235800693733937+11673330234144325632*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_305 (z : ℕ) : Shield (8405019030065783263094674+23237584870580806685294592*z) := by
  have gate_mem : (Row314FootRank.b81_25[0]'(by decide)) ∈ Row314FootRank.b81_25 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_25[0]'(by decide)).form = ⟨6186898,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨664850138120437933897138+1838129271989302091317248*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_25, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 140900111329913230+389550372651270144*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨489394,373248⟩, _, .b81_25, _, gate_mem, 1781255728417668503+4924686192529637376*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_306 (z : ℕ) : Shield (11206692040087711032100498+30983446494107742247059456*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace81_20[0]'(by decide)) ∈ Row314IndependentOwnOne.replace81_20 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace81_20[0]'(by decide)).gate.form = ⟨94271410,75497472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨6303764272549337455556530+17428188652935605013970944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace81_20, _, ticket_mem, 83496362269578210+230844665274826752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 16888943202774931024+46693320936577302528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_307 (z : ℕ) : Shield (276708445434264417224338+765023370224882524618752*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_148[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_148 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_148[0]'(by decide)).gate.form = ⟨60762034,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨155648500556773734688690+430325645751496420098048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_148, _, ticket_mem, 4123277149114971+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 417010943278393278+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_308 (z : ℕ) : Shield (22413384080175439807613650+61966892988215484494118912*z) := by
  have gate_mem : (Row314FootRank.b729_86[0]'(by decide)) ∈ Row314FootRank.b729_86 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_86[0]'(by decide)).form = ⟨15829714,14155776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_655[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_655 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_655[17]'(by decide)).gate.form = ⟨276974002,95551488⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5318801104963507688720818+14705034175914416730537984*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_86, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_655, _, ticket_mem, 55664241513052182+153896443516551168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3756466,3359232⟩, _, .b729_86, _, gate_mem, 1583338425260151036+4377498837804122112*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_309 (z : ℕ) : Shield (4980752017816763633698450+13770420664047885443137536*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_51[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_51 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_51[0]'(by decide)).gate.form = ⟨242381746,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2801673010021929543955378+7745861623526935561764864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_51, _, ticket_mem, 12369831447344927+34199209670344704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 7506196979011085239+20752587082923245568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_310 (z : ℕ) : Shield (1106833781737057376904850+3060093480899530098475008*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨622594002227094774508978+1721302583005985680392192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 156379103729397437+432345564227567616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 1668043773113572675+4611686018427387904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_311 (z : ℕ) : Shield (1106833781737057759479442+3060093480899530098475008*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_598[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_598 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_598[0]'(by decide)).gate.form = ⟨463869874,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨622594002227094989707186+1721302583005985680392192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_598, _, ticket_mem, 2443423495771834+6755399441055744*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 1668043773113573252+4611686018427387904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_312 (z : ℕ) : Shield (29884512106900559811683602+82622523984287312658825216*z) := by
  have gate_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_492[13]'(by decide)) ∈ Row314IndependentOwnOne.replace729_492 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_492[13]'(by decide)).gate.form = ⟨103404921778,38654705664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨28366939226472015758746546+78426848938210222562869248*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_492, _, ticket_mem, 733854746509962+2028908190892032*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 25333414804162394045+70039981404865953792*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_313 (z : ℕ) : Shield (89653536320701708247794066+247867571952861937976475648*z) := by
  have gate_mem : (Row314FootRank.b729_151[0]'(by decide)) ∈ Row314FootRank.b729_151 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_151[0]'(by decide)).form = ⟨11668062610,9663676416⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2158[4]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2158[4]'(by decide)).gate.form = ⟨569526706,286654464⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨31164850224395535141298+86162309624498535530496*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_151, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2158, _, ticket_mem, 108719221705178+300578991243264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4055986,3359232⟩, _, .b729_151, _, gate_mem, 9277373585508691+25649407252758528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_314 (z : ℕ) : Shield (245963062608235057385362+680020773533228910772224*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1351[11]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1351 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1351[11]'(by decide)).gate.form = ⟨296456626,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨58368187708790155219378+161372117156811157536768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1351, _, ticket_mem, 515409643639369+1424967069597696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 52126367909799163+144115188075855872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_315 (z : ℕ) : Shield (6641002690422349660879762+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b729_565[0]'(by decide)) ∈ Row314FootRank.b729_565 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_565[0]'(by decide)).form = ⟨804191122,452984832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_1[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_1 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_1[0]'(by decide)).gate.form = ⟨453695410,452984832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨49248158379291716540338+136157723851059414171648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_565, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_1, _, ticket_mem, 108719221705179+300578991243264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5963698,3359232⟩, _, .b729_565, _, gate_mem, 14660540974631020+40532396646334464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_316 (z : ℕ) : Shield (4427335126948228763329810+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4202509515032889021441970+11618792435290403342647296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 222656966052208424+615585774066204672*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 3753098489505537891+10376293541461622784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_317 (z : ℕ) : Shield (39846016142534058721330834+110163365312383083545100288*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_60[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_60 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_60[0]'(by decide)).gate.form = ⟨20124602290,9663676416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨22413384080175408030748594+61966892988215484494118912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_60, _, ticket_mem, 2319343396377169+6412351813189632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 60049575832088606048+166020696663385964544*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_318 (z : ℕ) : Shield (119538048427602229181040274+330490095937149250635300864*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨67240152240526253914335154+185900678964646453482356736*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 3562511456835336362+9849372385059274752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 180148727496265898046+498062089990157893632*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_319 (z : ℕ) : Shield (2951556751298823321776914+8160249282398746929266688*z) := by
  have gate_mem : (Row314FootRank.b243_224[5]'(by decide)) ∈ Row314FootRank.b243_224 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_224[5]'(by decide)).form = ⟨72577810,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨87552281563185310936498+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_224, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 21990811461946540+60798594969501696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2152882,1119744⟩, _, .b243_224, _, gate_mem, 78189551864698814+216172782113783808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
