import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 192..255 of the 515-row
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

theorem shield_192 (z : ℕ) : Shield (44826768160350042577313170+61966892988215484494118912*z) := by
  have gate_mem : (Row314FootRank.b729_168[10]'(by decide)) ∈ Row314FootRank.b729_168 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_168[10]'(by decide)).form = ⟨33074578,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5603346020043755322164146+7745861623526935561764864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_168, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 3166676850520242943+4377498837804122112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4134322,3359232⟩, _, .b729_168, _, gate_mem, 1668043773113543607+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_193 (z : ℕ) : Shield (283349448124681618587348370+391691965555139852604801024*z) := by
  have gate_mem : (Row314FootRank.b243_217[1]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[1]'(by decide)).form = ⟨285961618,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2101254757516407266745778+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2059, _, ticket_mem, 49479325789378770+68398419340689408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 1876549244752735683+2594073385365405696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_194 (z : ℕ) : Shield (29884512106900196790246802+41311261992143656329412608*z) := by
  have gate_mem : (Row314FootRank.b243_0[12]'(by decide)) ∈ Row314FootRank.b243_0 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_0[12]'(by decide)).form = ⟨8965522,8957952⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3735564013362524598780850+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_0, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 2111117900346840525+2918332558536081408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1120690,1119744⟩, _, .b243_0, _, gate_mem, 3336087546227106015+4611686018427387904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_195 (z : ℕ) : Shield (35418681015585369264055954+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19923008071266770211031474+27540841328095770886275072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 2111117900346837594+2918332558536081408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 53377400739633622177+73786976294838206464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_196 (z : ℕ) : Shield (141674724062341678051242130+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b243_189[25]'(by decide)) ∈ Row314FootRank.b243_189 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_189[25]'(by decide)).form = ⟨302133394,169869312⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨933891003340631178560434+1290976937254489260294144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_189, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 527779475086710147+729583139634020352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1991602,1119744⟩, _, .b243_189, _, gate_mem, 834021886556776528+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_197 (z : ℕ) : Shield (212512086093513268864445842+293768974166354889453600768*z) := by
  have gate_mem : (Row314FootRank.b243_217[1]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[1]'(by decide)).form = ⟨285961618,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1575941068137320688905650+2178523581616950626746368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 395834606315034010+547187354725515264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 1407411933564565371+1945555039024054272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_198 (z : ℕ) : Shield (15741636006926911420322578+21760664753063325144711168*z) := by
  have gate_mem : (Row314FootRank.b729_452[0]'(by decide)) ∈ Row314FootRank.b729_452 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_452[0]'(by decide)).form = ⟨15291154,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_73[13]'(by decide)) ∈ Row314IndependentOwnOne.replace243_73 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_73[13]'(by decide)).gate.form = ⟨1768002994,1358954496⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5603346020043807824909746+7745861623526935561764864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_452, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_73, _, ticket_mem, 4123277149114937+5699868278390784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5442994,3359232⟩, _, .b729_452, _, gate_mem, 1668043773113559236+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_199 (z : ℕ) : Shield (251866176110830541437728850+348170636049013202315378688*z) := by
  have gate_mem : (Row314FootRank.b243_11[26]'(by decide)) ∈ Row314FootRank.b243_11 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_11[26]'(by decide)).form = ⟨631830610,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨466945501670317242197938+645488468627244630147072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_11, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 24739662894689625+34199209670344704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1171378,1119744⟩, _, .b243_11, _, gate_mem, 417010943278389740+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_200 (z : ℕ) : Shield (6485354189865386981074+8965117619822842085376*z) := by
  have gate_mem : (Row314FootRank.b243_88[19]'(by decide)) ∈ Row314FootRank.b243_88 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_88[19]'(by decide)).form = ⟨57882322,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_76[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_76 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_76[0]'(by decide)).gate.form = ⟨39062962,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨171000549928091258290+236384937241422594048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_88, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_76, _, ticket_mem, 4529967571048+6262062317568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1526194,1119744⟩, _, .b243_88, _, gate_mem, 152713968485734+211106232532992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_201 (z : ℕ) : Shield (700418252505470437387666+968232702940866945220608*z) := by
  have gate_mem : (Row314FootRank.b243_217[1]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[1]'(by decide)).form = ⟨285961618,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5194141704065836068274+7180192468708211294208*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 1304630660462137+1803473947459584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 4638686792754267+6412351813189632*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_202 (z : ℕ) : Shield (276708445434259962947218+382511685112441262309376*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨155648500556771229157810+215162822875748210049024*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 16493108596459623+22799473113563136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 417010943278386565+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_203 (z : ℕ) : Shield (1660250672605542118903570+2295070110674647573856256*z) := by
  have gate_mem : (Row314FootRank.b243_43[20]'(by decide)) ∈ Row314FootRank.b243_43 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_43[20]'(by decide)).form = ⟨33345298,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨65664211172387163882418+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_43, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 13916060378262659+19237055439568896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1318834,1119744⟩, _, .b243_43, _, gate_mem, 58642163898522486+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_204 (z : ℕ) : Shield (737889187824692283116818+1020031160299843366158336*z) := by
  have gate_mem : (Row314FootRank.b729_72[0]'(by decide)) ∈ Row314FootRank.b729_72 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_72[0]'(by decide)).form = ⟨41487634,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[4]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[4]'(by decide)).gate.form = ⟨1012622770,679477248⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨65664211172387777635762+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_72, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 96639308182379+133590662774784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3691954,3359232⟩, _, .b729_72, _, gate_mem, 19547387966174344+27021597764222976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_205 (z : ℕ) : Shield (1967704500865846313971090+2720083094132915643088896*z) := by
  have gate_mem : (Row314FootRank.b243_217[1]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[1]'(by decide)).form = ⟨285961618,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14592046927197285592498+20171514644601394692096*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 3665135243657689+5066549580791808*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 13031591977449563+18014398509481984*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_206 (z : ℕ) : Shield (17709340507792448841115282+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_102[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_102 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_102[16]'(by decide)).gate.form = ⟨5508841906,4831838208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9961504035633252473127346+13770420664047885443137536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_102, _, ticket_mem, 2061638574557430+2849934139195392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 26688700369816455741+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_207 (z : ℕ) : Shield (53128021523377807559440018+73442243541588722363400192*z) := by
  have gate_mem : (Row314FootRank.b729_535[15]'(by decide)) ∈ Row314FootRank.b729_535 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_535[15]'(by decide)).form = ⟨220935826,127401984⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_134[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_134 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_134[0]'(by decide)).gate.form = ⟨20838322,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010938285258674+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_535, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_134, _, ticket_mem, 37109494342034082+51298814505517056*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5825458,3359232⟩, _, .b729_535, _, gate_mem, 417010943278385738+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_208 (z : ℕ) : Shield (53128021523377835261298322+73442243541588722363400192*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨29884512106900032334480306+41311261992143656329412608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 6333353701040486723+8754997675608244224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 80066101109450103775+110680464442257309696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_209 (z : ℕ) : Shield (106256043046754877044008594+146884487083177444726800384*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨59769024213799618337254834+82622523984287312658825216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 15012393958021782350+20752587082923245568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 160132202218899011747+221360928884514619392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_210 (z : ℕ) : Shield (70837362031169933934802642+97922991388784963151200256*z) := by
  have gate_mem : (Row314FootRank.b243_223[19]'(by decide)) ∈ Row314FootRank.b243_223 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_223[19]'(by decide)).form = ⟨81475282,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_289[1]'(by decide)) ∈ Row314IndependentOwnOne.replace729_289 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_289[1]'(by decide)).gate.form = ⟨10122436018,7247757312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1867782006681238492421554+2581953874508978520588288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_223, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_289, _, ticket_mem, 257704821819678+356241767399424*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2148274,1119744⟩, _, .b243_223, _, gate_mem, 1668043773113531745+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_211 (z : ℕ) : Shield (425024172187023427854345874+587537948332709778907201536*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_68[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_68 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_68[0]'(by decide)).gate.form = ⟨48334258,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨239076096855200678168069554+330490095937149250635300864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_68, _, ticket_mem, 6333353701040497836+8754997675608244224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 213509602958533984702+295147905179352825856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_212 (z : ℕ) : Shield (31483272013853587178732434+43521329506126650289422336*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3735564013362510588101554+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 2111117900346832607+2918332558536081408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 3336087546227093502+4611686018427387904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_213 (z : ℕ) : Shield (17709340507792479423710866+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b81_46[18]'(by decide)) ∈ Row314FootRank.b81_46 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_46[18]'(by decide)).form = ⟨1067075218,679477248⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9728031284798114917810+13447676429734263128064*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_46, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 2443423495771773+3377699720527872*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨586162,373248⟩, _, .b81_46, _, gate_mem, 26063183954898926+36028797018963968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_214 (z : ℕ) : Shield (737889187824685896921874+1020031160299843366158336*z) := by
  have gate_mem : (Row314FootRank.b243_224[5]'(by decide)) ∈ Row314FootRank.b243_224 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_224[5]'(by decide)).form = ⟨72577810,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨21888070390795736444338+30257271966902092038144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_224, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 5497702865486485+7599824371187712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2152882,1119744⟩, _, .b243_224, _, gate_mem, 19547387966174174+27021597764222976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_215 (z : ℕ) : Shield (23612454010389948908275090+32640997129594987717066752*z) := by
  have gate_mem : (Row314FootRank.b729_334[2]'(by decide)) ∈ Row314FootRank.b729_334 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_334[2]'(by decide)).form = ⟨1321305490,905969664⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1589[7]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1589 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1589[7]'(by decide)).gate.form = ⟨10558859698,6115295232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨87552281563182946544050+121029087867608368152576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_334, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1589, _, ticket_mem, 14316934545536+19791209299968*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4899250,3359232⟩, _, .b729_334, _, gate_mem, 26063183954898900+36028797018963968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_216 (z : ℕ) : Shield (34588555679282126866066+47813960639055157788672*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_598[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_598 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_598[0]'(by decide)).gate.form = ⟨463869874,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19456062569596196362162+26895352859468526256128*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_598, _, ticket_mem, 76356984242866+105553116266496*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 52126367909797764+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_217 (z : ℕ) : Shield (491926125216456915386770+680020773533228910772224*z) := by
  have gate_mem : (Row314FootRank.b27_9[0]'(by decide)) ∈ Row314FootRank.b27_9 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_9[0]'(by decide)).form = ⟨202473874,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨405334636866587424178+560319851238927630336*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_9, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 85901607273225+118747255799808*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨166834,124416⟩, _, .b27_9, _, gate_mem, 3257897994362359+4503599627370496*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_218 (z : ℕ) : Shield (17294277839641224932242+23906980319527578894336*z) := by
  have gate_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨684002199712372665778+945539748965690376192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 171803214546453+237494511599616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 610855873942947+844424930131968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_219 (z : ℕ) : Shield (2213667563474076791326354+3060093480899530098475008*z) := by
  have gate_mem : (Row314FootRank.b243_65[9]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[9]'(by decide)).form = ⟨4596287122,3623878656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨684002199712372665778+945539748965690376192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 171803214546453+237494511599616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 610855873942947+844424930131968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_220 (z : ℕ) : Shield (13282005380844458083563154+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b243_157[2]'(by decide)) ∈ Row314FootRank.b243_157 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_157[2]'(by decide)).form = ⟨69940882,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1511[3]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1511 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1511[3]'(by decide)).gate.form = ⟨2376821170,3439853568⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨350209126252734734625202+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_157, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1511, _, ticket_mem, 101809312323824+140737488355328*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1844146,1119744⟩, _, .b243_157, _, gate_mem, 312758207458789449+432345564227567616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_221 (z : ℕ) : Shield (6485354189865432097426+8965117619822842085376*z) := by
  have gate_mem : (Row314FootRank.b243_83[0]'(by decide)) ∈ Row314FootRank.b243_83 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_83[0]'(by decide)).form = ⟨810787474,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_466[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_466 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_466[0]'(by decide)).gate.form = ⟨31685816242,19327352832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨12023476166819000242+16620815899787526144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_83, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_466, _, ticket_mem, 622096375+859963392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1503154,1119744⟩, _, .b243_83, _, gate_mem, 10737700909152+14843406974976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_222 (z : ℕ) : Shield (30745382826028820819986+42501298345826806923264*z) := by
  have gate_mem : (Row314FootRank.b243_23[0]'(by decide)) ∈ Row314FootRank.b243_23 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_25[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_25 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_25[0]'(by decide)).gate.form = ⟨666474418,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14592046927197272381362+20171514644601394692096*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_23, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_25, _, ticket_mem, 24159827045594+33397665693696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1226674,1119744⟩, _, .b243_23, _, gate_mem, 13031591977449552+18014398509481984*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_223 (z : ℕ) : Shield (2490376008908346318075538+3442605166011971360784384*z) := by
  have gate_mem : (Row314FootRank.b243_130[8]'(by decide)) ∈ Row314FootRank.b243_130 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_130[8]'(by decide)).form = ⟨65222290,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_212[21]'(by decide)) ∈ Row314IndependentOwnOne.replace729_212 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_212[21]'(by decide)).gate.form = ⟨4670056882,2038431744⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨65664211172388037683634+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_130, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_212, _, ticket_mem, 32213102727458+44530220924928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1719730,1119744⟩, _, .b243_130, _, gate_mem, 58642163898523266+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_224 (z : ℕ) : Shield (119538048427600620810618514+165245047968574625317650432*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_355[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_355 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_355[0]'(by decide)).gate.form = ⟨378935218,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨67240152240525349205972914+92950339482323226741178368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_355, _, ticket_mem, 263889737543354697+364791569817010176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 180148727496263474166+249031044995078946816*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_225 (z : ℕ) : Shield (4323569459910340170322+5976745079881894723584*z) := by
  have gate_mem : (Row314FootRank.b2187_1403[9]'(by decide)) ∈ Row314FootRank.b2187_1403 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_1403[9]'(by decide)).form = ⟨743625298,452984832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_227[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_227 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_227[0]'(by decide)).gate.form = ⟨9203122,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨96187809334553161138+132966527198300209152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_1403, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_227, _, ticket_mem, 24159827045593+33397665693696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨16543666,10077696⟩, _, .b2187_1403, _, gate_mem, 9544623030357+13194139533312*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_226 (z : ℕ) : Shield (138354222717130884720274+191255842556220631154688*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_70[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_70 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_70[6]'(by decide)).gate.form = ⟨248284594,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨77824250278386122655154+107581411437874105024512*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_70, _, ticket_mem, 343606429092910+474989023199232*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 208505471639194643+288230376151711744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_227 (z : ℕ) : Shield (415062668151392484624850+573767527668661893464064*z) := by
  have gate_mem : (Row314FootRank.b243_157[0]'(by decide)) ∈ Row314FootRank.b243_157 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_157[0]'(by decide)).form = ⟨248678866,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[12]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[12]'(by decide)).gate.form = ⟨850610098,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3078009898705699882930+4254928870345606692864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_157, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 7158467272767+9895604649984*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1844146,1119744⟩, _, .b243_157, _, gate_mem, 2748851432743286+3799912185593856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_228 (z : ℕ) : Shield (276708445434261784250002+382511685112441262309376*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨155648500556772253640626+215162822875748210049024*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 8246554298229866+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 417010943278389310+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_229 (z : ℕ) : Shield (983852250432931747692946+1360041547066457821544448*z) := by
  have gate_mem : (Row314FootRank.b27_9[0]'(by decide)) ∈ Row314FootRank.b27_9 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_9[0]'(by decide)).form = ⟨202473874,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_565[18]'(by decide)) ∈ Row314IndependentOwnOne.replace729_565 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_565[18]'(by decide)).gate.form = ⟨904671154,509607936⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨810669273733189611442+1120639702477855260672*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_9, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_565, _, ticket_mem, 1590770505058+2199023255552*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨166834,124416⟩, _, .b27_9, _, gate_mem, 6515795988724838+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_230 (z : ℕ) : Shield (478152193710404439783316882+660980191874298501270601728*z) := by
  have gate_mem : (Row314FootRank.b243_81[14]'(by decide)) ∈ Row314FootRank.b243_81 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_81[14]'(by decide)).form = ⟨11951506,8957952⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_558[13]'(by decide)) ∈ Row314IndependentOwnOne.replace729_558 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_558[13]'(by decide)).gate.form = ⟨674833330,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨59769024213800554972914610+82622523984287312658825216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_81, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_558, _, ticket_mem, 156379103729396015+216172782113783808*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1493938,1119744⟩, _, .b243_81, _, gate_mem, 53377400739633840388+73786976294838206464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_231 (z : ℕ) : Shield (35418681015585560220501010+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_126[12]'(by decide)) ∈ Row314IndependentOwnOne.replace243_126 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_126[12]'(by decide)).gate.form = ⟨193536946,127401984⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2801673010021904665879474+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_126, _, ticket_mem, 21990811461946342+30399297484750848*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 7506196979011018586+10376293541461622784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_232 (z : ℕ) : Shield (70837362031171113485706898+97922991388784963151200256*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨39846016142533751335710130+55081682656191541772550144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 10008262638681357133+13835058055282163712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 106754801479267809433+147573952589676412928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_233 (z : ℕ) : Shield (283349448124684497155181970+391691965555139852604801024*z) := by
  have gate_mem : (Row314FootRank.b6561_1271[0]'(by decide)) ∈ Row314FootRank.b6561_1271 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b6561_1271[0]'(by decide)).form = ⟨135187858,113246208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_147[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_147 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_147[0]'(by decide)).gate.form = ⟨50357883826,19327352832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨75645171270591430087693234+104569131917613630083825664*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of6561_1271, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_147, _, ticket_mem, 3913891981386444+5410421842378752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨36090802,30233088⟩, _, .b6561_1271, _, gate_mem, 2502065659670339664+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_234 (z : ℕ) : Shield (456001466474920817170+630359832643793584128*z) := by
  have gate_mem : (Row314FootRank.b243_206[0]'(by decide)) ∈ Row314FootRank.b243_206 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_206[0]'(by decide)).form = ⟨17445394,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_23[7]'(by decide)) ∈ Row314IndependentOwnOne.replace729_23 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_23[7]'(by decide)).gate.form = ⟨15970739122,15479341056⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨54105642750686405554+74793671549043867648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_206, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_23, _, ticket_mem, 3495345347+4831838208*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2069938,1119744⟩, _, .b243_206, _, gate_mem, 48319654091189+66795331387392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_235 (z : ℕ) : Shield (8647138919820724830226+11953490159763789447168*z) := by
  have gate_mem : (Row314FootRank.b729_105[0]'(by decide)) ∈ Row314FootRank.b729_105 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_105[0]'(by decide)).form = ⟨172785682,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨192375618669107312050+265933054396600418304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_105, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 40769708139441+56358560858112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3844018,3359232⟩, _, .b729_105, _, gate_mem, 57267738182151+79164837199872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_236 (z : ℕ) : Shield (61490765652058463222674+85002596691653613846528*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7296023463598733673394+10085757322300697346048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 4123277149114952+5699868278390784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 6515795988724862+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_237 (z : ℕ) : Shield (106256043046757067017577490+146884487083177444726800384*z) := by
  have gate_mem : (Row314FootRank.b243_84[0]'(by decide)) ∈ Row314FootRank.b243_84 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_84[0]'(by decide)).form = ⟨203318290,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨787970534068663552406962+1089261790808475313373184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_84, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 166992724539155652+230844665274826752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1507762,1119744⟩, _, .b243_84, _, gate_mem, 703705966782285550+972777519512027136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_238 (z : ℕ) : Shield (7870818003463482180012946+10880332376531662572355584*z) := by
  have gate_mem : (Row314FootRank.b243_83[12]'(by decide)) ∈ Row314FootRank.b243_83 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_83[12]'(by decide)).form = ⟨3243150226,2415919104⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3648011731799366321074+5042878661150348673024*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_83, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 773114465459052+1068725302198272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1503154,1119744⟩, _, .b243_83, _, gate_mem, 3257897994362430+4503599627370496*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_239 (z : ℕ) : Shield (7870818003463483069662226+10880332376531662572355584*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨622594002227091922502578+860651291502992840196096*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 351852983391142624+486388759756013568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 1668043773113565034+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_240 (z : ℕ) : Shield (212512086093514077222848146+293768974166354889453600768*z) := by
  have gate_mem : (Row314FootRank.b243_65[9]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[9]'(by decide)).form = ⟨4596287122,3623878656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨65664211172388611812786+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 16493108596459812+22799473113563136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 58642163898523779+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_241 (z : ℕ) : Shield (684002199712381978258+945539748965690376192*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_627[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_627 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_627[0]'(by decide)).gate.form = ⟨210669490,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨384751237338214862770+531866108793200836608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_627, _, ticket_mem, 3397475678285+4696546738176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 1030819287278738+1424967069597696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_242 (z : ℕ) : Shield (131328422344777883526802+181543631801412552228864*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_538[9]'(by decide)) ∈ Row314IndependentOwnOne.replace729_538 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_538[9]'(by decide)).gate.form = ⟨2099668402,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨73872237568937559483826+102118292888294560628736*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_538, _, ticket_mem, 61154562209162+84537841287168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 197917303157518751+273593677362757632*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_243 (z : ℕ) : Shield (983852250432939240146578+1360041547066457821544448*z) := by
  have gate_mem : (Row314FootRank.b243_29[0]'(by decide)) ∈ Row314FootRank.b243_29 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_29[0]'(by decide)).form = ⟨1353139858,1207959552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_285[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_285 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_285[0]'(by decide)).gate.form = ⟨472625074,339738624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨912002932949845258162+1260719665287587168256*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_29, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_285, _, ticket_mem, 2684425227287+3710851743744*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1254322,1119744⟩, _, .b243_29, _, gate_mem, 814474498590610+1125899906842624*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_244 (z : ℕ) : Shield (8854670253896438150514322+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_329[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_329 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_329[0]'(by decide)).gate.form = ⟨7013404594,4831838208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4980752017816746459664306+6885210332023942721568768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_329, _, ticket_mem, 1030819287278739+1424967069597696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 13344350184908549970+18446744073709551616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_245 (z : ℕ) : Shield (717228290565613599665108626+991470287811447751905902592*z) := by
  have gate_mem : (Row314FootRank.b729_535[15]'(by decide)) ∈ Row314FootRank.b729_535 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_535[15]'(by decide)).form = ⟨220935826,127401984⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_71[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_71 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_71[5]'(by decide)).gate.form = ⟨259647922,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨18911292817648014834919858+26142282979403407520956416*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_535, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_71, _, ticket_mem, 166992724539156442+230844665274826752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5825458,3359232⟩, _, .b729_535, _, gate_mem, 5629647734258311075+7782220156096217088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_246 (z : ℕ) : Shield (159384064570136351815756690+220326730624766167090200576*z) := by
  have gate_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_125[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_125 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_125[0]'(by decide)).gate.form = ⟨772052914,509607936⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨6303764272549338133338034+8714094326467802506985472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_125, _, ticket_mem, 12369831447344920+17099604835172352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 5629647734258310946+7782220156096217088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_247 (z : ℕ) : Shield (7870818003463523429464978+10880332376531662572355584*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨933891003340642672539058+1290976937254489260294144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 197917303157518740+273593677362757632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 834021886556786793+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_248 (z : ℕ) : Shield (141674724062343422609696146+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b729_188[0]'(by decide)) ∈ Row314FootRank.b729_188 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_188[0]'(by decide)).form = ⟨26715538,21233664⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1880 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)).gate.form = ⟨710784946,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨22413384080175424280049586+30983446494107742247059456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_188, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1880, _, ticket_mem, 58642163898524070+81064793292668928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4226482,3359232⟩, _, .b729_188, _, gate_mem, 6672175092454294397+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_249 (z : ℕ) : Shield (31483272013854094834688530+43521329506126650289422336*z) := by
  have gate_mem : (Row314FootRank.b243_62[0]'(by decide)) ∈ Row314FootRank.b243_62 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_62[0]'(by decide)).form = ⟨1517183506,1207959552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_445[12]'(by decide)) ∈ Row314IndependentOwnOne.replace729_445 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_445[12]'(by decide)).gate.form = ⟨60798898,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨29184093854395084552114+40343029289202789384192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_62, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_445, _, ticket_mem, 773114465459056+1068725302198272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1406386,1119744⟩, _, .b243_62, _, gate_mem, 26063183954899587+36028797018963968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_250 (z : ℕ) : Shield (62966544027707918634603922+87042659012253300578844672*z) := by
  have gate_mem : (Row314FootRank.b729_402[0]'(by decide)) ∈ Row314FootRank.b729_402 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_402[0]'(by decide)).form = ⟨468604306,301989888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_213[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_213 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_213[0]'(by decide)).gate.form = ⟨177222289330,77309411328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨700418252505479014352818+968232702940866945220608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_402, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_213, _, ticket_mem, 9059935142096+12524124635136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5212594,3359232⟩, _, .b729_402, _, gate_mem, 208505471639195807+288230376151711744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_251 (z : ℕ) : Shield (503732352221663756257643410+696341272098026404630757376*z) := by
  have gate_mem : (Row314FootRank.b729_398[0]'(by decide)) ∈ Row314FootRank.b729_398 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_398[0]'(by decide)).form = ⟨7471156114,4831838208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_41[46]'(by decide)) ∈ Row314IndependentOwnOne.replace243_41 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_41[46]'(by decide)).gate.form = ⟨297945010,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨350209126252739790260146+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_398, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_41, _, ticket_mem, 1374425716371652+1899956092796928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5194162,3359232⟩, _, .b729_398, _, gate_mem, 104252735819597987+144115188075855872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_252 (z : ℕ) : Shield (228000733237462238866+315179916321896792064*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_678[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_678 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_678[0]'(by decide)).gate.form = ⟨1769804722,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨128250412446072509362+177288702931066945536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_678, _, ticket_mem, 212342229890+293534171136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 343606429092914+474989023199232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_253 (z : ℕ) : Shield (2490376008908387544413842+3442605166011971360784384*z) := by
  have gate_mem : (Row314FootRank.b2187_805[4]'(by decide)) ∈ Row314FootRank.b2187_805 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_805[4]'(by decide)).form = ⟨522925714,382205952⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_678[2]'(by decide)) ∈ Row314IndependentOwnOne.replace729_678 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_678[2]'(by decide)).gate.form = ⟨906139930546,309237645312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨65664211172389124706226+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_805, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_678, _, ticket_mem, 212342229890+293534171136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨13788082,10077696⟩, _, .b2187_805, _, gate_mem, 6515795988724914+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_254 (z : ℕ) : Shield (6641002690422369190167250+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b729_476[0]'(by decide)) ∈ Row314FootRank.b729_476 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_476[0]'(by decide)).form = ⟨62407378,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_642[3]'(by decide)) ∈ Row314IndependentOwnOne.replace729_642 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_642[3]'(by decide)).gate.form = ⟨15335968690,8153726976⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨590977900551502336380850+816946343106356485029888*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_476, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_642, _, ticket_mem, 72479481136785+100192997081088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5553586,3359232⟩, _, .b729_476, _, gate_mem, 175926491695572777+243194379878006784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_255 (z : ℕ) : Shield (4427335126948245508040338+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2490376008908388098272690+3442605166011971360784384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 625516414917592013+864691128455135232*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 6672175092454314819+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
