import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 128..191 of the 515-row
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

theorem shield_128 (z : ℕ) : Shield (3242677094932705176466+4482558809911421042688*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_166[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_166 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_166[0]'(by decide)).gate.form = ⟨143005618,84934656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨128250412446068905906+177288702931066945536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_166, _, ticket_mem, 1509989190348+2087354105856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 114535476364300+158329674399744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_129 (z : ℕ) : Shield (29184093854394574141522+40343029289202789384192*z) := by
  have gate_mem : (Row314FootRank.b243_212[29]'(by decide)) ∈ Row314FootRank.b243_212 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_212[29]'(by decide)).form = ⟨19888210,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3078009898705677741490+4254928870345606692864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_212, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 773114465459043+1068725302198272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2097586,1119744⟩, _, .b243_212, _, gate_mem, 2748851432743266+3799912185593856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_130 (z : ℕ) : Shield (4323569459910272198290+5976745079881894723584*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2432007821199528111538+3361919107433565782016*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 610855873942942+844424930131968*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 6515795988724729+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_131 (z : ℕ) : Shield (12970708379730899150482+17930235239645684170752*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7296023463598630772146+10085757322300697346048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2059, _, ticket_mem, 171803214546451+237494511599616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 6515795988724770+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_132 (z : ℕ) : Shield (25941416759461821957778+35860470479291368341504*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[7]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[7]'(by decide)).gate.form = ⟨236603314,143327232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14592046927197274851250+20171514644601394692096*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 101809312323823+140737488355328*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 39094775932348664+54043195528445952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_133 (z : ℕ) : Shield (51882833518923729440530+71720940958582736683008*z) := by
  have gate_mem : (Row314FootRank.b729_383[0]'(by decide)) ∈ Row314FootRank.b729_383 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_383[0]'(by decide)).form = ⟨115183378,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_244[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_244 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_244[5]'(by decide)).gate.form = ⟨1612506034,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2308507424029260178354+3191196652759205019648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_383, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_244, _, ticket_mem, 1911080069035+2641807540224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5125042,3359232⟩, _, .b729_383, _, gate_mem, 687212858185816+949978046398464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_134 (z : ℕ) : Shield (2801673010021856686581394+3872930811763467780882432*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_70[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_70 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_70[6]'(by decide)).gate.form = ⟨248284594,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1575941068137294386202034+2178523581616950626746368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_70, _, ticket_mem, 6958030189131340+9618527719784448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 4222235800693625647+5836665117072162816*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_135 (z : ℕ) : Shield (207531334075692765932434+286883763834330946732032*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨8208026396548395527602+11346476987588284514304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 2061638574557430+2849934139195392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 7330270487315309+10133099161583616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_136 (z : ℕ) : Shield (207531334075693021676434+286883763834330946732032*z) := by
  have gate_mem : (Row314FootRank.b729_723[0]'(by decide)) ∈ Row314FootRank.b729_723 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_723[0]'(by decide)).form = ⟨225592210,113246208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_617[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_617 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_617[0]'(by decide)).gate.form = ⟨142756467634,77309411328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨6156019797411304231858+8509857740691213385728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_723, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_617, _, ticket_mem, 79628336208+110075314176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨6691762,3359232⟩, _, .b729_723, _, gate_mem, 1832567621828828+2533274790395904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_137 (z : ℕ) : Shield (3735564013362469731442066+5163907749017957041176576*z) := by
  have gate_mem : (Row314FootRank.b243_3[16]'(by decide)) ∈ Row314FootRank.b243_3 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_3[16]'(by decide)).form = ⟨9076114,8957952⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨466945501670308716430258+645488468627244630147072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_3, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 263889737543351189+364791569817010176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1134514,1119744⟩, _, .b243_3, _, gate_mem, 417010943278382126+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_138 (z : ℕ) : Shield (3735564013362506976245458+5163907749017957041176576*z) := by
  have gate_mem : (Row314FootRank.b243_55[0]'(by decide)) ∈ Row314FootRank.b243_55 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_55[0]'(by decide)).form = ⟨11581138,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_145[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_145 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_145[0]'(by decide)).gate.form = ⟨784356274,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨443233425413617771107250+612709757329767363772416*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_55, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_145, _, ticket_mem, 1467709493019902+2028908190892032*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1374130,1119744⟩, _, .b243_55, _, gate_mem, 395834606315030730+547187354725515264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_139 (z : ℕ) : Shield (302580685082363216209356178+418276527670454520335302656*z) := by
  have gate_mem : (Row314FootRank.b243_107[0]'(by decide)) ∈ Row314FootRank.b243_107 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_107[0]'(by decide)).form = ⟨10200466,7077888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1880 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)).gate.form = ⟨710784946,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨47869209944670743189370802+66172653791614875287420928*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_107, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1880, _, ticket_mem, 125244543404365253+173133498956120064*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1613746,1119744⟩, _, .b243_107, _, gate_mem, 42750137482023340324+59096234310355648512*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_140 (z : ℕ) : Shield (553416890868519258277522+765023370224882524618752*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_127[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_127 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_127[0]'(by decide)).gate.form = ⟨57499570,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨311297001113542082781106+430325645751496420098048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_127, _, ticket_mem, 8246554298229801+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 834021886556772125+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_141 (z : ℕ) : Shield (4980752017816670551771858+6885210332023942721568768*z) := by
  have gate_mem : (Row314FootRank.b729_86[0]'(by decide)) ∈ Row314FootRank.b729_86 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_86[0]'(by decide)).form = ⟨15829714,14155776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_655[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_655 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_655[17]'(by decide)).gate.form = ⟨276974002,95551488⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1181955801102979437578674+1633892686212712970059776*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_86, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_655, _, ticket_mem, 12369831447344694+17099604835172352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3756466,3359232⟩, _, .b729_86, _, gate_mem, 351852983391138044+486388759756013568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_142 (z : ℕ) : Shield (3320501345211119555626642+4590140221349295147712512*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_670[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_670 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_670[0]'(by decide)).gate.form = ⟨4636782514,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1867782006681254750039986+2581953874508978520588288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_670, _, ticket_mem, 773114465459043+1068725302198272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 5004131319340638796+6917529027641081856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_143 (z : ℕ) : Shield (89653536320700059589211282+123933785976430968988237824*z) := by
  have gate_mem : (Row314FootRank.b243_119[12]'(by decide)) ∈ Row314FootRank.b243_119 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_119[12]'(by decide)).form = ⟨32409580690,21743271936⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4617014848058512895410+6382393305518410039296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_119, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 1159671698188564+1603087953297408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1669042,1119744⟩, _, .b243_119, _, gate_mem, 4123277149114897+5699868278390784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_144 (z : ℕ) : Shield (89653536320700117575403154+123933785976430968988237824*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_27[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_27 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_27[17]'(by decide)).gate.form = ⟨778642354,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨50430114180393816136164274+69712754611742420055883776*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_27, _, ticket_mem, 131944868771676835+182395784908505088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 45037181874065693707+62257761248769736704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_145 (z : ℕ) : Shield (6641002690422237572023954+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3735564013362508634263474+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 197917303157515452+273593677362757632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 3336087546227091757+4611686018427387904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_146 (z : ℕ) : Shield (491926125216462050775826+680020773533228910772224*z) := by
  have gate_mem : (Row314FootRank.b729_452[0]'(by decide)) ∈ Row314FootRank.b729_452 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_452[0]'(by decide)).form = ⟨15291154,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_433[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_433 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_433[5]'(by decide)).gate.form = ⟨2888521138,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨175104563126367595222450+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_452, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_433, _, ticket_mem, 96639308182379+133590662774784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5442994,3359232⟩, _, .b729_452, _, gate_mem, 52126367909798308+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_147 (z : ℕ) : Shield (1475778375649372713249682+2040062320599686732316672*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace81_35[4]'(by decide)) ∈ Row314IndependentOwnOne.replace81_35 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace81_35[4]'(by decide)).gate.form = ⟨23382545842,16307453952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨58368187708788666881458+80686058578405578768384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace81_35, _, ticket_mem, 3579233636383+4947802324992*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 52126367909797833+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_148 (z : ℕ) : Shield (26564010761688716442388114+36721121770794361181700096*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_578[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_578 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_578[0]'(by decide)).gate.form = ⟨541487026,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14942256053449902998843314+20655630996071828164706304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_578, _, ticket_mem, 49479325789378426+68398419340689408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 40033050554724748688+55340232221128654848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_149 (z : ℕ) : Shield (79692032285066783988827794+110163365312383083545100288*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨44826768160350065993715634+61966892988215484494118912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 2375007637890183447+3283124128353091584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 120099151664175202528+166020696663385964544*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_150 (z : ℕ) : Shield (239076096855198058424240146+330490095937149250635300864*z) := by
  have gate_mem : (Row314FootRank.b6561_3408[4]'(by decide)) ∈ Row314FootRank.b6561_3408 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b6561_3408[4]'(by decide)).form = ⟨1161496594,764411904⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9455646408823751334161842+13071141489701703760478208*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of6561_3408, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 7125022913670481991+9849372385059274752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨45938098,30233088⟩, _, .b6561_3408, _, gate_mem, 312758207458786588+432345564227567616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_151 (z : ℕ) : Shield (1967704500865830912225298+2720083094132915643088896*z) := by
  have gate_mem : (Row314FootRank.b243_23[0]'(by decide)) ∈ Row314FootRank.b243_23 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1834[13]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1834 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1834[13]'(by decide)).gate.form = ⟨555255730,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨933891003340618968106930+1290976937254489260294144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_23, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1834, _, ticket_mem, 3092457861836150+4274901208793088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1226674,1119744⟩, _, .b243_23, _, gate_mem, 834021886556765624+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_152 (z : ℕ) : Shield (5903113502597479943368402+8160249282398746929266688*z) := by
  have gate_mem : (Row314FootRank.b729_435[0]'(by decide)) ∈ Row314FootRank.b729_435 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_435[0]'(by decide)).form = ⟨30142162,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_178[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_178 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_178[0]'(by decide)).gate.form = ⟨48100562866,38654705664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1050627378758194062186418+1452349054411300417830912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_435, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_178, _, ticket_mem, 27179805426293+37572373905408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5364658,3359232⟩, _, .b729_435, _, gate_mem, 312758207458786430+432345564227567616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_153 (z : ℕ) : Shield (5903113502597541584595346+8160249282398746929266688*z) := by
  have gate_mem : (Row314FootRank.b243_178[0]'(by decide)) ∈ Row314FootRank.b243_178 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_178[0]'(by decide)).form = ⟨65431954,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_62[13]'(by decide)) ∈ Row314IndependentOwnOne.replace729_62 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_62[13]'(by decide)).gate.form = ⟨466634674,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨175104563126367505500082+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_178, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_62, _, ticket_mem, 407237249295298+562949953421312*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1940914,1119744⟩, _, .b243_178, _, gate_mem, 156379103729394847+216172782113783808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_154 (z : ℕ) : Shield (17709340507792640559233938+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_519[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_519 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_519[0]'(by decide)).gate.form = ⟨1034091442,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2101254757516411941354418+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_519, _, ticket_mem, 3479015094565701+4809263859892224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 1876549244752739858+2594073385365405696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_155 (z : ℕ) : Shield (159384064570133706393929362+220326730624766167090200576*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_124[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_124 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_124[0]'(by decide)).gate.form = ⟨114067378,75497472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨89653536320700209846585266+123933785976430968988237824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_124, _, ticket_mem, 1187503818945092754+1641562064176545792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 240198303328350613656+332041393326771929088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_156 (z : ℕ) : Shield (478152193710396130244232850+660980191874298501270601728*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[1]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[1]'(by decide)).gate.form = ⟨29598880690,19327352832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨268960608962097823262380978+371801357929292906964713472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 13916060378262659+19237055439568896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 720594909985044322439+996124179980315787264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_157 (z : ℕ) : Shield (3935409001731655686870418+5440166188265831286177792*z) := by
  have gate_mem : (Row314FootRank.b243_33[0]'(by decide)) ∈ Row314FootRank.b243_33 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_33[0]'(by decide)).form = ⟨171627922,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨29184093854394297238450+40343029289202789384192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_33, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 16493108596459450+22799473113563136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1272754,1119744⟩, _, .b243_33, _, gate_mem, 26063183954898884+36028797018963968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_158 (z : ℕ) : Shield (35418681015585231628994194+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_185[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_185 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_185[0]'(by decide)).gate.form = ⟨1361351602,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19923008071266692791309234+27540841328095770886275072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_185, _, ticket_mem, 32986217192919207+45598946227126272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 53377400739633414756+73786976294838206464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_159 (z : ℕ) : Shield (35418681015585272413547410+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010940949949874+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 351852983391138636+486388759756013568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 1251032829835159597+1729382256910270464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_160 (z : ℕ) : Shield (35418681015585281563272850+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19923008071266720879340978+27540841328095770886275072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 5004131319340639687+6917529027641081856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 53377400739633490009+73786976294838206464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_161 (z : ℕ) : Shield (106256043046754752569542290+146884487083177444726800384*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨59769024213799548320367538+82622523984287312658825216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 12666707402080864019+17509995351216488448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 160132202218898824159+221360928884514619392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_162 (z : ℕ) : Shield (318768129140267434476784402+440653461249532334180401152*z) := by
  have gate_mem : (Row314FootRank.b729_386[9]'(by decide)) ∈ Row314FootRank.b729_386 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_386[9]'(by decide)).form = ⟨64965394,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨25215057090196935734980018+34856377305871210027941888*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_386, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 6333353701040495125+8754997675608244224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5138866,3359232⟩, _, .b729_386, _, gate_mem, 7506196979010957186+10376293541461622784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_163 (z : ℕ) : Shield (7870818003463310585195026+10880332376531662572355584*z) := by
  have gate_mem : (Row314FootRank.b729_297[0]'(by decide)) ∈ Row314FootRank.b729_297 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_297[0]'(by decide)).form = ⟨26569234,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_426[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_426 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_426[0]'(by decide)).gate.form = ⟨22969005490,14495514624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010926127101362+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_297, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_426, _, ticket_mem, 96639308182378+133590662774784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4728754,3359232⟩, _, .b729_297, _, gate_mem, 417010943278382119+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_164 (z : ℕ) : Shield (23612454010389967406517970+32640997129594987717066752*z) := by
  have gate_mem : (Row314FootRank.b243_126[0]'(by decide)) ∈ Row314FootRank.b243_126 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_126[0]'(by decide)).form = ⟨114708178,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_91[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_91 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_91[0]'(by decide)).gate.form = ⟨42468274,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨350209126252732060533682+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_126, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_91, _, ticket_mem, 9277373585508453+12824703626379264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1701298,1119744⟩, _, .b243_126, _, gate_mem, 312758207458787061+432345564227567616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_165 (z : ℕ) : Shield (23612454010390155816594322+32640997129594987717066752*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_492[14]'(by decide)) ∈ Row314IndependentOwnOne.replace729_492 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_492[14]'(by decide)).gate.form = ⟨4847105458,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨933891003340626279855538+1290976937254489260294144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_492, _, ticket_mem, 515409643639360+712483534798848*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 834021886556772153+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_166 (z : ℕ) : Shield (70837362031169795581887634+97922991388784963151200256*z) := by
  have gate_mem : (Row314FootRank.b243_22[1]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[1]'(by decide)).form = ⟨82396306,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_94[14]'(by decide)) ∈ Row314IndependentOwnOne.replace729_94 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_94[14]'(by decide)).gate.form = ⟨87293082034,77309411328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1050627378758194599999922+1452349054411300417830912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_94, _, ticket_mem, 13589902713146+18786186952704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 938274622376359774+1297036692682702848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_167 (z : ℕ) : Shield (70837362031170498601633426+97922991388784963151200256*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_598[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_598 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_598[0]'(by decide)).gate.form = ⟨463869874,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨39846016142533405463418802+55081682656191541772550144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_598, _, ticket_mem, 156379103729394846+216172782113783808*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 106754801479266882777+147573952589676412928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_168 (z : ℕ) : Shield (47224908020779958486979730+65281994259189975434133504*z) := by
  have gate_mem : (Row314FootRank.b729_536[23]'(by decide)) ∈ Row314FootRank.b729_536 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_536[23]'(by decide)).form = ⟨12578739346,7247757312⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨21888070390795764755890+30257271966902092038144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_536, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 5497702865486493+7599824371187712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5830066,3359232⟩, _, .b729_536, _, gate_mem, 6515795988724732+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_169 (z : ℕ) : Shield (47224908020780283104608978+65281994259189975434133504*z) := by
  have gate_mem : (Row314FootRank.b729_476[0]'(by decide)) ∈ Row314FootRank.b729_476 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_476[0]'(by decide)).form = ⟨62407378,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4202509515032815720612786+5809396217645201671323648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_476, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 890627864208818163+1231171548132409344*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5553586,3359232⟩, _, .b729_476, _, gate_mem, 1251032829835157475+1729382256910270464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_170 (z : ℕ) : Shield (47224908020780283808233874+65281994259189975434133504*z) := by
  have gate_mem : (Row314FootRank.b729_704[0]'(by decide)) ∈ Row314FootRank.b729_704 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_704[0]'(by decide)).form = ⟨18998671762,9663676416⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_81[43]'(by decide)) ∈ Row314IndependentOwnOne.replace243_81 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_81[43]'(by decide)).gate.form = ⟨75530674,56623104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16416052793096936653234+22692953975176569028608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_704, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_81, _, ticket_mem, 289917924547140+400771988324352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨6604210,3359232⟩, _, .b729_704, _, gate_mem, 4886846991543582+6755399441055744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_171 (z : ℕ) : Shield (141674724062339590950332050+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨79692032285066019909561778+110163365312383083545100288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 20016525277362341837+27670116110564327424*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 213509602958531646275+295147905179352825856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_172 (z : ℕ) : Shield (141674724062339891732481682+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_145[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_145 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_145[0]'(by decide)).gate.form = ⟨784356274,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨79692032285066189099520946+110163365312383083545100288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_145, _, ticket_mem, 263889737543351744+364791569817010176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 213509602958532099566+295147905179352825856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_173 (z : ℕ) : Shield (141674724062340936509040274+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨79692032285066776786335154+110163365312383083545100288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 16888943202774636328+23346660468288651264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 213509602958533674087+295147905179352825856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_174 (z : ℕ) : Shield (141674724062341065652553362+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_601[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_601 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_601[0]'(by decide)).gate.form = ⟨18479914930,14495514624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨79692032285066849429561266+110163365312383083545100288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_601, _, ticket_mem, 5497702865486539+7599824371187712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 213509602958533868712+295147905179352825856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_175 (z : ℕ) : Shield (31483272013853539402518418+43521329506126650289422336*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_152[4]'(by decide)) ∈ Row314IndependentOwnOne.replace243_152 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_152[4]'(by decide)).gate.form = ⟨552449458,339738624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7471128026725009838683570+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_152, _, ticket_mem, 21990811461946138+30399297484750848*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 6672175092454176881+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_176 (z : ℕ) : Shield (94449816041559945677813458+130563988518379950868267008*z) := by
  have gate_mem : (Row314FootRank.b729_329[0]'(by decide)) ∈ Row314FootRank.b729_329 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_329[0]'(by decide)).form = ⟨1315092178,905969664⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1876[5]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1876 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1876[5]'(by decide)).gate.form = ⟨199711666,107495424⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨350209126252732342524850+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_329, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1876, _, ticket_mem, 3257897994362366+4503599627370496*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4876210,3359232⟩, _, .b729_329, _, gate_mem, 104252735819595770+144115188075855872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_177 (z : ℕ) : Shield (283349448124682010283166482+391691965555139852604801024*z) := by
  have gate_mem : (Row314FootRank.b729_386[9]'(by decide)) ∈ Row314FootRank.b729_386 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_386[9]'(by decide)).form = ⟨64965394,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨22413384080175041829039538+30983446494107742247059456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_386, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 5629647734258214835+7782220156096217088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5138866,3359232⟩, _, .b729_386, _, gate_mem, 6672175092454180546+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_178 (z : ℕ) : Shield (62966544027706485381333394+87042659012253300578844672*z) := by
  have gate_mem : (Row314FootRank.b81_42[0]'(by decide)) ∈ Row314FootRank.b81_42 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_42[0]'(by decide)).form = ⟨459342226,301989888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨77824250278384785703858+107581411437874105024512*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_42, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 43981622923891864+60798594969501696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨567730,373248⟩, _, .b81_42, _, gate_mem, 208505471639191061+288230376151711744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_179 (z : ℕ) : Shield (62966544027707155996425106+87042659012253300578844672*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_99[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_99 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_99[0]'(by decide)).gate.form = ⟨425199538,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7471128026725018997622706+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_99, _, ticket_mem, 24739662894689436+34199209670344704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 6672175092454185060+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_180 (z : ℕ) : Shield (188899632083121266367441298+261127977036759901736534016*z) := by
  have gate_mem : (Row314FootRank.b729_417[19]'(by decide)) ∈ Row314FootRank.b729_417 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_417[19]'(by decide)).form = ⟨91165075858,57982058496⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨10944035195397965366194+15128635983451046019072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_417, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 6184915723672352+8549802417586176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5281714,3359232⟩, _, .b729_417, _, gate_mem, 3257897994362390+4503599627370496*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_181 (z : ℕ) : Shield (566698896249358381430032018+783383931110279705209602048*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_598[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_598 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_598[0]'(by decide)).gate.form = ⟨463869874,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨318768129140264089554393010+440653461249532334180401152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_598, _, ticket_mem, 1251032829835146402+1729382256910270464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 854038411834126611673+1180591620717411303424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_182 (z : ℕ) : Shield (566698896249363781240441618+783383931110279705209602048*z) := by
  have gate_mem : (Row314FootRank.b729_386[9]'(by decide)) ∈ Row314FootRank.b729_386 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_386[9]'(by decide)).form = ⟨64965394,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨44826768160350064727027122+61966892988215484494118912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_386, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 11259295468516424917+15564440312192434176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5138866,3359232⟩, _, .b729_386, _, gate_mem, 13344350184908355458+18446744073709551616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_183 (z : ℕ) : Shield (566698896249364568363443858+783383931110279705209602048*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_68[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_68 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_68[0]'(by decide)).gate.form = ⟨48334258,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨318768129140267569704437170+440653461249532334180401152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_68, _, ticket_mem, 8444471601387330417+11673330234144325632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 854038411834135935635+1180591620717411303424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_184 (z : ℕ) : Shield (125933088055414062307556242+174085318024506601157689344*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_503[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_503 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_503[10]'(by decide)).gate.form = ⟨7487148986290,2783138807808⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14942256053450008369500082+20655630996071828164706304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_503, _, ticket_mem, 5368850454574+7421703487488*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 13344350184908343664+18446744073709551616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_185 (z : ℕ) : Shield (377799264166242527302206610+522255954073519803473068032*z) := by
  have gate_mem : (Row314FootRank.b243_22[1]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[1]'(by decide)).form = ⟨82396306,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_71[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_71 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_71[5]'(by decide)).gate.form = ⟨259647922,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5603346020043758186916274+7745861623526935561764864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_71, _, ticket_mem, 49479325789378819+68398419340689408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 5004131319340633382+6917529027641081856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_186 (z : ℕ) : Shield (377799264166242532781824786+522255954073519803473068032*z) := by
  have gate_mem : (Row314FootRank.b2187_2097[0]'(by decide)) ∈ Row314FootRank.b2187_2097 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_2097[0]'(by decide)).form = ⟨1183161106,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨6303764272549228051710898+8714094326467802506985472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_2097, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 3562511456835275184+4924686192529637376*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨19741618,10077696⟩, _, .b2187_2097, _, gate_mem, 625516414917579180+864691128455135232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_187 (z : ℕ) : Shield (377799264166242673904085586+522255954073519803473068032*z) := by
  have gate_mem : (Row314FootRank.b729_328[0]'(by decide)) ∈ Row314FootRank.b729_328 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_328[0]'(by decide)).form = ⟨6842962,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_673[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_673 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_673[5]'(by decide)).gate.form = ⟨980168626,509607936⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨268960608962100497339920306+371801357929292906964713472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_328, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_673, _, ticket_mem, 527779475086707630+729583139634020352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4871602,3359232⟩, _, .b729_328, _, gate_mem, 80066101109450165197+110680464442257309696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_188 (z : ℕ) : Shield (8854670253896228310420754+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b729_72[0]'(by decide)) ∈ Row314FootRank.b729_72 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_72[0]'(by decide)).form = ⟨41487634,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_39[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_39 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_39[0]'(by decide)).gate.form = ⟨4207611826,3623878656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨787970534068646293737394+1089261790808475313373184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_72, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_39, _, ticket_mem, 217438443410353+300578991243264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3691954,3359232⟩, _, .b729_72, _, gate_mem, 234568655594090045+324259173170675712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_189 (z : ℕ) : Shield (51882833518923439984402+71720940958582736683008*z) := by
  have gate_mem : (Row314FootRank.b729_367[23]'(by decide)) ∈ Row314FootRank.b729_367 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_367[23]'(by decide)).form = ⟨127717138,84934656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_145[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_145 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_145[0]'(by decide)).gate.form = ⟨784356274,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2052006599137108710322+2836619246897071128576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_367, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_145, _, ticket_mem, 6794951356571+9393093476352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5051314,3359232⟩, _, .b729_367, _, gate_mem, 610855873942944+844424930131968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_190 (z : ℕ) : Shield (70837362031170128511077074+97922991388784963151200256*z) := by
  have gate_mem : (Row314FootRank.b729_86[0]'(by decide)) ∈ Row314FootRank.b729_86 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_86[0]'(by decide)).form = ⟨15829714,14155776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16810038060131192605655986+23237584870580806685294592*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_86, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 3562511456835257763+4924686192529637376*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3756466,3359232⟩, _, .b729_86, _, gate_mem, 5004131319340608985+6917529027641081856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_191 (z : ℕ) : Shield (87552281563183636114834+121029087867608368152576*z) := by
  have gate_mem : (Row314FootRank.b729_249[10]'(by decide)) ∈ Row314FootRank.b729_249 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_249[10]'(by decide)).form = ⟨36060562,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨10944035195397954514354+15128635983451046019072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_249, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 8246554298229794+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4507570,3359232⟩, _, .b729_249, _, gate_mem, 3257897994362387+4503599627370496*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
