import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 320..383 of the 515-row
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

theorem shield_320 (z : ℕ) : Shield (239076096855204456917812882+660980191874298501270601728*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨134480304481052507016269746+371801357929292906964713472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 7125022913670672681+19698744770118549504*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 360297454992531793916+996124179980315787264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_321 (z : ℕ) : Shield (1967704500865880138632210+5440166188265831286177792*z) := by
  have gate_mem : (Row314FootRank.b729_179[0]'(by decide)) ∈ Row314FootRank.b729_179 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_179[0]'(by decide)).form = ⟨23514130,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_148[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_148 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_148[0]'(by decide)).gate.form = ⟨60762034,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨350209126252740874282930+968232702940866945220608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_179, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_148, _, ticket_mem, 9277373585508686+25649407252758528*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4185010,3359232⟩, _, .b729_179, _, gate_mem, 104252735819598310+288230376151711744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_322 (z : ℕ) : Shield (5903113502597642002108306+16320498564797493858533376*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010963873547186+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 791669212630074888+2188749418902061056*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 1251032829835180070+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_323 (z : ℕ) : Shield (155648500556773773545362+430325645751496420098048*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_450[2]'(by decide)) ∈ Row314JointOwnOne.tickets729_450 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_450[2]'(by decide)).gate.form = ⟨695486386,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨36936118784468776339378+102118292888294560628736*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_450, _, ticket_mem, 85901607273227+237494511599616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 32986217192919788+91197892454252544*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_324 (z : ℕ) : Shield (134480304481052567062322578+371801357929292906964713472*z) := by
  have gate_mem : (Row314FootRank.b243_3[16]'(by decide)) ∈ Row314FootRank.b243_3 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_3[16]'(by decide)).form = ⟨9076114,8957952⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16810038060131570882790322+46475169741161613370589184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_3, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 9500030551560901151+26264993026824732672*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1134514,1119744⟩, _, .b243_3, _, gate_mem, 15012393958022164782+41505174165846491136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_325 (z : ℕ) : Shield (3005869041704642194+8310407949893763072*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1690801335958861234+4674604471815241728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 358327512943+990677827584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 4529967571047+12524124635136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_326 (z : ℕ) : Shield (17294277839640194885266+47813960639055157788672*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2181[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2181 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2181[0]'(by decide)).gate.form = ⟨1357135282,679477248⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9728031284797609622962+26895352859468526256128*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2181, _, ticket_mem, 14316934545535+39582418599936*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 26063183954897572+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_327 (z : ℕ) : Shield (207531334075688763194962+573767527668661893464064*z) := by
  have gate_mem : (Row314FootRank.b729_155[10]'(by decide)) ∈ Row314FootRank.b729_155 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_155[10]'(by decide)).form = ⟨8584786,7077888⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨98496316758578846594482+272315447702118828343296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_155, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 20874090567393587+57711166318706688*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4074418,3359232⟩, _, .b729_155, _, gate_mem, 29321081949260677+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_328 (z : ℕ) : Shield (622594002227051877516946+1721302583005985680392192*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1834[13]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1834 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1834[13]'(by decide)).gate.form = ⟨555255730,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨350209126252716681103282+968232702940866945220608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1834, _, ticket_mem, 1159671698188504+3206175906594816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 938274622376319982+2594073385365405696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_329 (z : ℕ) : Shield (15372691413013561895506+42501298345826806923264*z) := by
  have gate_mem : (Row314FootRank.b729_328[0]'(by decide)) ∈ Row314FootRank.b729_328 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_328[0]'(by decide)).form = ⟨6842962,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_645[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_645 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_645[0]'(by decide)).gate.form = ⟨1707725746,905969664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨10944035195397350216626+30257271966902092038144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_328, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_645, _, ticket_mem, 12079913522795+33397665693696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4871602,3359232⟩, _, .b729_328, _, gate_mem, 3257897994362207+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_330 (z : ℕ) : Shield (3735564013362396415650706+10327815498035914082353152*z) := by
  have gate_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_294[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_294 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_294[0]'(by decide)).gate.form = ⟨317879218,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨147744475137868217611186+408473171553178242514944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_294, _, ticket_mem, 652315330231048+1803473947459584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 131944868771673004+364791569817010176*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_331 (z : ℕ) : Shield (11206692040087186271085970+30983446494107742247059456*z) := by
  have gate_mem : (Row314FootRank.b2187_674[0]'(by decide)) ∈ Row314FootRank.b2187_674 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_674[0]'(by decide)).form = ⟨83338642,63700992⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1880 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)).gate.form = ⟨710784946,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1772933701654418140542898+4901678058638138910179328*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_674, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1880, _, ticket_mem, 4638686792754126+12824703626379264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨13184434,10077696⟩, _, .b2187_674, _, gate_mem, 175926491695563959+486388759756013568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_332 (z : ℕ) : Shield (2490376008908264911488658+6885210332023942721568768*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_208[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_208 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_208[0]'(by decide)).gate.form = ⟨24845645746,19327352832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010899012712370+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_208, _, ticket_mem, 72479481136782+200385994162176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 3753098489505366438+10376293541461622784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_333 (z : ℕ) : Shield (67240152240523153399023634+185900678964646453482356736*z) := by
  have gate_mem : (Row314FootRank.b729_411[8]'(by decide)) ∈ Row314FootRank.b729_411 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_411[8]'(by decide)).form = ⟨132843538,84934656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2659400552481628625644978+7352517087957208365268992*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_411, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 2003912694469784300+5540271966595842048*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5254066,3359232⟩, _, .b729_411, _, gate_mem, 791669212630038241+2188749418902061056*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_334 (z : ℕ) : Shield (134480304481046305725488530+371801357929292906964713472*z) := by
  have gate_mem : (Row314FootRank.b243_81[14]'(by decide)) ∈ Row314FootRank.b243_81 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_81[14]'(by decide)).form = ⟨11951506,8957952⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_558[12]'(by decide)) ∈ Row314IndependentOwnOne.replace729_558 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_558[12]'(by decide)).gate.form = ⟨599851954,339738624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16810038060130788215686066+46475169741161613370589184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_81, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_558, _, ticket_mem, 49479325789377388+136796838681378816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1493938,1119744⟩, _, .b243_81, _, gate_mem, 15012393958021465812+41505174165846491136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_335 (z : ℕ) : Shield (2213667563474013211174546+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1245188004454132431285682+3442605166011971360784384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 312758207458780529+864691128455135232*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 3336087546226992323+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_336 (z : ℕ) : Shield (6641002690421946305726098+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_127[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_127 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_127[0]'(by decide)).gate.form = ⟨57499570,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3735564013362344796970930+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_127, _, ticket_mem, 98958651578753385+273593677362757632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 10008262638680836324+27670116110564327424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_337 (z : ℕ) : Shield (19923008071266119077807762+55081682656191541772550144*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_355[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_355 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_355[0]'(by decide)).gate.form = ⟨378935218,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨11206692040087191981266866+30983446494107742247059456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_355, _, ticket_mem, 43981622923891011+121597189939003392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 30024787916042931190+83010348331692982272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_338 (z : ℕ) : Shield (179307072641395074211661458+495735143905723875952951296*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[7]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[7]'(by decide)).gate.form = ⟨236603314,143327232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨100860228360784729244059570+278851018446969680223535104*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 703705966782256208+1945555039024054272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 270223091244386384504+747093134985236840448*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_339 (z : ℕ) : Shield (491926125216447389960722+1360041547066457821544448*z) := by
  have gate_mem : (Row314FootRank.b2187_114[0]'(by decide)) ∈ Row314FootRank.b2187_114 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_114[0]'(by decide)).form = ⟨19859986,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨262656844689543564903346+726174527205650208915456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_114, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 148437977368132168+410390516044136448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨10603954,10077696⟩, _, .b2187_114, _, gate_mem, 26063183954898377+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_340 (z : ℕ) : Shield (4427335126948026412828306+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_270[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_270 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_270[10]'(by decide)).gate.form = ⟨523838386,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2490376008908264857215922+6885210332023942721568768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_270, _, ticket_mem, 6515795988724593+18014398509481984*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 6672175092453984634+18446744073709551616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_341 (z : ℕ) : Shield (358614145282790148062006674+991470287811447751905902592*z) := by
  have gate_mem : (Row314FootRank.b729_572[6]'(by decide)) ∈ Row314FootRank.b729_572 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_572[6]'(by decide)).form = ⟨47967634,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[5]'(by decide)).gate.form = ⟨569600434,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨44826768160348768507750834+123933785976430968988237824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_572, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 117284327797042700+324259173170675712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5995954,3359232⟩, _, .b729_572, _, gate_mem, 13344350184907969590+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_342 (z : ℕ) : Shield (983852250432894769800466+2720083094132915643088896*z) := by
  have gate_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨933891003340599332271538+2581953874508978520588288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 197917303157509555+547187354725515264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 834021886556748088+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_343 (z : ℕ) : Shield (8854670253896053896317842+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b729_155[11]'(by decide)) ∈ Row314FootRank.b729_155 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_155[11]'(by decide)).form = ⟨366283666,301989888⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨98496316758578846594482+272315447702118828343296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_155, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 20874090567393587+57711166318706688*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4074418,3359232⟩, _, .b729_155, _, gate_mem, 29321081949260677+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_344 (z : ℕ) : Shield (53128021523375561305048210+146884487083177444726800384*z) := by
  have gate_mem : (Row314FootRank.b243_22[1]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[1]'(by decide)).form = ⟨82396306,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_71[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_71 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_71[5]'(by decide)).gate.form = ⟨259647922,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨787970534068619470039474+2178523581616950626746368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_71, _, ticket_mem, 6958030189131094+19237055439568896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 703705966782246182+1945555039024054272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_345 (z : ℕ) : Shield (478152193710386858841548434+1321960383748597002541203456*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_142[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_142 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_142[0]'(by decide)).gate.form = ⟨3829106098,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨268960608962092608098370994+743602715858585813929426944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_142, _, ticket_mem, 111328483026099124+307792887033102336*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 720594909985030350056+1992248359960631574528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_346 (z : ℕ) : Shield (51882833518921621171090+143441881917165473366016*z) := by
  have gate_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2052006599137036774834+5673238493794142257152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 515409643639341+1424967069597696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 1832567621828771+5066549580791808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_347 (z : ℕ) : Shield (8405019030065394172435858+23237584870580806685294592*z) := by
  have gate_mem : (Row314FootRank.b729_132[11]'(by decide)) ∈ Row314FootRank.b729_132 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_132[11]'(by decide)).form = ⟨31747474,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1050627378758174271554482+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_132, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 593751909472528681+1641562064176545792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3968434,3359232⟩, _, .b729_132, _, gate_mem, 312758207458780539+864691128455135232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_348 (z : ℕ) : Shield (2951556751298667498010066+8160249282398746929266688*z) := by
  have gate_mem : (Row314FootRank.b243_81[15]'(by decide)) ∈ Row314FootRank.b243_81 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_81[15]'(by decide)).form = ⟨151090642,113246208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨29184093854393562907570+80686058578405578768384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_81, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 16493108596459035+45598946227126272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1493938,1119744⟩, _, .b243_81, _, gate_mem, 26063183954898228+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_349 (z : ℕ) : Shield (243475392378091276306+1346286087882789617664*z) := by
  have gate_mem : (Row314FootRank.b729_411[8]'(by decide)) ∈ Row314FootRank.b729_411 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_411[8]'(by decide)).form = ⟨132843538,84934656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9629641983703805362+53246666561770487808*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_411, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 7256132137121+40122452017152*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5254066,3359232⟩, _, .b729_411, _, gate_mem, 2866620103553+15850845241344*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_350 (z : ℕ) : Shield (2014051785933301138+2337302235907620864*z) := by
  have gate_mem : (Row314FootRank.b2187_674[0]'(by decide)) ∈ Row314FootRank.b2187_674 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_674[0]'(by decide)).form = ⟨83338642,63700992⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1880 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)).gate.form = ⟨710784946,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨318629286446479282+369768517790072832*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_674, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1880, _, ticket_mem, 833658618+967458816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨13184434,10077696⟩, _, .b2187_674, _, gate_mem, 31617275063+36691771392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_351 (z : ℕ) : Shield (52145342357698821587986+60514543933804184076288*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_228[15]'(by decide)) ∈ Row314IndependentOwnOne.replace729_228 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_228[15]'(by decide)).gate.form = ⟨2007273394,1528823808⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4124778057591410692018+4786794979138807529472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_228, _, ticket_mem, 2698007472153+3131031158784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 11051038605944064+12824703626379264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_352 (z : ℕ) : Shield (286119848327565545362+332041393326771929088*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨67897581194920339378+78794979080474198016*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 3597343296205+4174708211712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 60636700169788+70368744177664*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_353 (z : ℕ) : Shield (7725235904844249278098+8965117619822842085376*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4345445196474890218930+5042878661150348673024*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 1091460603056200+1266637395197952*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 3880748810866491+4503599627370496*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_354 (z : ℕ) : Shield (82402516318338705835666+95627921278110315577344*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1078[13]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1078 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1078[13]'(by decide)).gate.form = ⟨2282500018,1528823808⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨46351415429065522032562+53790705718937052512256*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1078, _, ticket_mem, 30318350084893+35184372088832*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 124183961947727842+144115188075855872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_355 (z : ℕ) : Shield (6674603821785449690711698+7745861623526935561764864*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_707[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_707 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_707[10]'(by decide)).gate.form = ⟨847071154,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3754464649754315451025330+4357047163233901253492736*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_707, _, ticket_mem, 8731684824449631+10133099161583616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 10058900917765977180+11673330234144325632*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_356 (z : ℕ) : Shield (1483245293730103869392530+1721302583005985680392192*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_3[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_3 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_3[0]'(by decide)).gate.form = ⟨1213167538,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨834325477723183426533298+968232702940866945220608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_3, _, ticket_mem, 690689912871505+801543976648704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 2235311315059111974+2594073385365405696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_357 (z : ℕ) : Shield (5932981174920404896312210+6885210332023942721568768*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_125[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_125 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_125[0]'(by decide)).gate.form = ⟨772052914,509607936⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨234654040609644920215474+272315447702118828343296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_125, _, ticket_mem, 460459941914335+534362651099136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 209560435786791372+243194379878006784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_358 (z : ℕ) : Shield (17798943524761310664803986+20655630996071828164706304*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_355[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_355 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_355[0]'(by decide)).gate.form = ⟨378935218,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨10011905732678237248952242+11618792435290403342647296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_355, _, ticket_mem, 39292581710023593+45598946227126272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 26823735780709440502+31128880624384868352*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_359 (z : ℕ) : Shield (439480087031141037221266+510015580149921683079168*z) := by
  have gate_mem : (Row314FootRank.b243_107[0]'(by decide)) ∈ Row314FootRank.b243_107 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_107[0]'(by decide)).form = ⟨10200466,7077888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_54[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_54 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_54[0]'(by decide)).gate.form = ⟨1275246514,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨69527123143598484404146+80686058578405578768384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_107, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_54, _, ticket_mem, 230229970957164+267181325549568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1613746,1119744⟩, _, .b243_107, _, gate_mem, 62091980973864100+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_360 (z : ℕ) : Shield (1318440261093422249708434+1530046740449765049237504*z) := by
  have gate_mem : (Row314FootRank.b243_185[0]'(by decide)) ∈ Row314FootRank.b243_185 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_185[0]'(by decide)).form = ⟨34057915282,19327352832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_319[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_319 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_319[0]'(by decide)).gate.form = ⟨122117554,84934656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨76384778844285394354+88644351465533472768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_185, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_319, _, ticket_mem, 899335824050+1043677052928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1973170,1119744⟩, _, .b243_185, _, gate_mem, 68216287691011+79164837199872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_361 (z : ℕ) : Shield (1318440261093425596600210+1530046740449765049237504*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_718[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_718 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_718[0]'(by decide)).gate.form = ⟨2704417714,905969664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨312872054146193769505714+363087263602825104457728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_718, _, ticket_mem, 345344956435750+400771988324352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 279413914382388982+324259173170675712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_362 (z : ℕ) : Shield (878960174062281331632850+1020031160299843366158336*z) := by
  have gate_mem : (Row314FootRank.b729_132[0]'(by decide)) ∈ Row314FootRank.b729_132 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_132[0]'(by decide)).form = ⟨89189074,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_122[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_122 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_122[0]'(by decide)).gate.form = ⟨4534646194,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨39109006768274114426290+45385907950353138057216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_132, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_122, _, ticket_mem, 21584059777232+25048249270272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3968434,3359232⟩, _, .b729_132, _, gate_mem, 11642246432599508+13510798882111488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_363 (z : ℕ) : Shield (2636880522186844114339474+3060093480899530098475008*z) := by
  have gate_mem : (Row314FootRank.b729_520[0]'(by decide)) ∈ Row314FootRank.b729_520 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_520[0]'(by decide)).form = ⟨3104917138,1811939328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_124[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_124 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_124[0]'(by decide)).gate.form = ⟨114067378,75497472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4888625846034264524722+5673238493794142257152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_520, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_124, _, ticket_mem, 64752179331702+75144747810816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5756338,3359232⟩, _, .b729_520, _, gate_mem, 1455280804074937+1688849860263936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_364 (z : ℕ) : Shield (7910641566560559863426770+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b729_435[0]'(by decide)) ∈ Row314FootRank.b729_435 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_435[0]'(by decide)).form = ⟨30142162,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_244[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_244 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_244[0]'(by decide)).gate.form = ⟨604690354,452984832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1407924243657873081161650+1633892686212712970059776*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_435, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_244, _, ticket_mem, 3108104607921778+3606947894919168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5364658,3359232⟩, _, .b729_435, _, gate_mem, 419120871573583806+486388759756013568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_365 (z : ℕ) : Shield (23731924699681619743712530+27540841328095770886275072*z) := by
  have gate_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_234[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_234 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_234[0]'(by decide)).gate.form = ⟨1185943474,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨22526787898525912491102130+26142282979403407520956416*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_234, _, ticket_mem, 37297255295061256+43283374739030016*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 20117801835531972031+23346660468288651264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_366 (z : ℕ) : Shield (5273761044373700827235986+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b729_277[0]'(by decide)) ∈ Row314FootRank.b729_277 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_277[0]'(by decide)).form = ⟨2500937362,1811939328⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9777251692068552406450+11346476987588284514304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_277, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 2072069738614516+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4636594,3359232⟩, _, .b729_277, _, gate_mem, 2910561608149883+3377699720527872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_367 (z : ℕ) : Shield (15821283133121073500628370+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b243_107[0]'(by decide)) ∈ Row314FootRank.b243_107 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_107[0]'(by decide)).form = ⟨10200466,7077888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1880 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)).gate.form = ⟨710784946,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2502976433169544831154098+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_107, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1880, _, ticket_mem, 6548763618337226+7599824371187712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1613746,1119744⟩, _, .b243_107, _, gate_mem, 2235311315059107108+2594073385365405696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_368 (z : ℕ) : Shield (10547522088747378131698066+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b27_9[0]'(by decide)) ∈ Row314FootRank.b27_9 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_9[0]'(by decide)).form = ⟨202473874,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_244[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_244 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_244[6]'(by decide)).gate.form = ⟨2418758578,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨8690890392949804979122+10085757322300697346048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_9, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_244, _, ticket_mem, 4796457728273+5566277615616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨166834,124416⟩, _, .b27_9, _, gate_mem, 69853478595597068+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_369 (z : ℕ) : Shield (10547522088747378558569362+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b243_10[0]'(by decide)) ∈ Row314FootRank.b243_10 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_10[0]'(by decide)).form = ⟨629345170,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_27[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_27 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_27[16]'(by decide)).gate.form = ⟨74749677490,36691771392⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19554503384137061994418+22692953975176569028608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_10, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_27, _, ticket_mem, 532939747584+618475290624*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1166770,1119744⟩, _, .b243_10, _, gate_mem, 17463369648899267+20266198323167232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_370 (z : ℕ) : Shield (189855397597452828734113426+220326730624766167090200576*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_601[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_601 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_601[0]'(by decide)).gate.form = ⟨18479914930,14495514624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨106793661148567216162938802+123933785976430968988237824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_601, _, ticket_mem, 7367359070629378+8549802417586176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 286119848327565629722+332041393326771929088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_371 (z : ℕ) : Shield (4687787594998837725989266+5440166188265831286177792*z) := by
  have gate_mem : (Row314FootRank.b729_504[0]'(by decide)) ∈ Row314FootRank.b729_504 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_504[0]'(by decide)).form = ⟨255429010,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_689[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_689 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_689[0]'(by decide)).gate.form = ⟨50835134386,38654705664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨104290684715397726508978+121029087867608368152576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_504, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_689, _, ticket_mem, 2698007472153+3131031158784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5682610,3359232⟩, _, .b729_504, _, gate_mem, 31045990486932049+36028797018963968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_372 (z : ℕ) : Shield (611078230754281539730+709154811724267782144*z) := by
  have gate_mem : (Row314FootRank.b81_37[16]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[16]'(by decide)).form = ⟨220350610,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1880[5]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1880 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1880[5]'(by decide)).gate.form = ⟨3369647026,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1510538839449975730+1752976676930715648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1880, _, ticket_mem, 833658618+967458816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 4047011208230+4696546738176*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_373 (z : ℕ) : Shield (741622646865050193835666+860651291502992840196096*z) := by
  have gate_mem : (Row314FootRank.b2187_805[4]'(by decide)) ∈ Row314FootRank.b2187_805 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_805[4]'(by decide)).form = ⟨522925714,382205952⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19554503384137065657778+22692953975176569028608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_805, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 4144139477229025+4809263859892224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨13788082,10077696⟩, _, .b2187_805, _, gate_mem, 1940374405433251+2251799813685248*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_374 (z : ℕ) : Shield (494415097910034989155858+573767527668661893464064*z) := by
  have gate_mem : (Row314FootRank.b6561_3174[21]'(by decide)) ∈ Row314FootRank.b6561_3174 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b6561_3174[21]'(by decide)).form = ⟨7169476114,4831838208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3093583543193568767410+3590096234354105647104*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of6561_3174, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 2331078455941333+2705210921189376*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨44859826,30233088⟩, _, .b6561_3174, _, gate_mem, 102324431536518+118747255799808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_375 (z : ℕ) : Shield (7031681392498256718294418+8160249282398746929266688*z) := by
  have gate_mem : (Row314FootRank.b243_217[1]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[1]'(by decide)).form = ⟨285961618,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨52145342357698864213426+60514543933804184076288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 13097527236674458+15199648742375424*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 46568985730398075+54043195528445952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_376 (z : ℕ) : Shield (312872054146190919485074+726174527205650208915456*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[7]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[7]'(by decide)).gate.form = ⟨236603314,143327232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨175990530457232392210354+408473171553178242514944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 1227893178438220+2849934139195392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 471510980520277112+1094374709451030528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_377 (z : ℕ) : Shield (60071434396068656570803858+139425509223484840111767552*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨33790181847788619321077170+78426848938210222562869248*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 8487197649364988053+19698744770118549504*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 90530108259893205913+210119944214597861376*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_378 (z : ℕ) : Shield (1977660391640118814838674+4590140221349295147712512*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨469308081219286007818162+1089261790808475313373184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 24864836863373968+57711166318706688*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 419120871573579324+972777519512027136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_379 (z : ℕ) : Shield (23731924699681444566550162+55081682656191541772550144*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_320[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_320 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_320[6]'(by decide)).gate.form = ⟨618809266,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨13349207643570812568684466+30983446494107742247059456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_320, _, ticket_mem, 31045990486931825+72057594037927936*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 35764981040945464056+83010348331692982272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_380 (z : ℕ) : Shield (1281523933782798006565874386+2974410863434343255717707776*z) := by
  have gate_mem : (Row314FootRank.b81_46[8]'(by decide)) ∈ Row314FootRank.b81_46 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_46[8]'(by decide)).form = ⟨900344530,573308928⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨834325477723175785524658+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_46, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 209560435786789827+486388759756013568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨586162,373248⟩, _, .b81_46, _, gate_mem, 2235311315059091502+5188146770730811392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_381 (z : ℕ) : Shield (1281523933782798154211903122+2974410863434343255717707776*z) := by
  have gate_mem : (Row314FootRank.b243_65[9]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[9]'(by decide)).form = ⟨4596287122,3623878656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨395978693528772928204210+919064635994651045658624*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 99459347453495964+230844665274826752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 353633235390207875+820781032088272896*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_382 (z : ℕ) : Shield (21095044177494619815376978+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b243_77[14]'(by decide)) ∈ Row314FootRank.b243_77 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_77[14]'(by decide)).form = ⟨13989970,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2224867940595135683653042+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_77, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 558827828764772939+1297036692682702848*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1475506,1119744⟩, _, .b243_77, _, gate_mem, 1986943391163637119+4611686018427387904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_383 (z : ℕ) : Shield (189855397597451479822110610+440653461249532334180401152*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_710[19]'(by decide)) ∈ Row314IndependentOwnOne.replace729_710 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_710[19]'(by decide)).gate.form = ⟨167672242,84934656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨45053575797051474215598514+104569131917613630083825664*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_710, _, ticket_mem, 530449853085311537+1231171548132409344*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 40235603671063630807+93386641873154605056*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
