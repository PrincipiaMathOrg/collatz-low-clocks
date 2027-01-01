import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 0..63 of the 515-row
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

theorem shield_0 (z : ℕ) : Shield (1187503818945082642+1641562064176545792*z) := by
  have gate_mem : (Row314FootRank.b729_577[2]'(by decide)) ∈ Row314FootRank.b729_577 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_577[2]'(by decide)).form = ⟨175315891474,97844723712⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_782[8]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_782 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_782[8]'(by decide)).gate.form = ⟨27648369586,77309411328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨40769708139442+56358560858112*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_577, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_782, _, ticket_mem, 527+729*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨6018994,3359232⟩, _, .b729_577, _, gate_mem, 12136614+16777216*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_1 (z : ℕ) : Shield (2490376008908318984488594+3442605166011971360784384*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_721[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_721 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_721[5]'(by decide)).gate.form = ⟨450543538,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010929428774834+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_721, _, ticket_mem, 6184915723672306+8549802417586176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 3753098489505447928+5188146770730811392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_2 (z : ℕ) : Shield (3005869041704741266+4155203974946881536*z) := by
  have gate_mem : (Row314FootRank.b729_577[5]'(by decide)) ∈ Row314FootRank.b729_577 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_577[5]'(by decide)).form = ⟨443768351122,247669456896⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_782[8]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_782 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_782[8]'(by decide)).gate.form = ⟨27648369586,77309411328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨40769708139442+56358560858112*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_577, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_782, _, ticket_mem, 527+729*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨6018994,3359232⟩, _, .b729_577, _, gate_mem, 12136614+16777216*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_3 (z : ℕ) : Shield (47224908020780003331180946+65281994259189975434133504*z) := by
  have gate_mem : (Row314FootRank.b729_536[0]'(by decide)) ∈ Row314FootRank.b729_536 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_536[0]'(by decide)).form = ⟨67086616978,38654705664⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_41[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_41 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_41[0]'(by decide)).gate.form = ⟨353121202,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4104013198274209788850+5673238493794142257152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_536, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_41, _, ticket_mem, 13589902713146+18786186952704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5830066,3359232⟩, _, .b729_536, _, gate_mem, 1221711747885887+1688849860263936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_4 (z : ℕ) : Shield (46118074239042831568018+63751947518740210384896*z) := by
  have gate_mem : (Row314FootRank.b6561_3297[22]'(by decide)) ∈ Row314FootRank.b6561_3297 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b6561_3297[22]'(by decide)).form = ⟨340315282,226492416⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨6156019797411295937458+8509857740691213385728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of6561_3297, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 3479015094565664+4809263859892224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨45426610,30233088⟩, _, .b6561_3297, _, gate_mem, 203618624647646+281474976710656*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_5 (z : ℕ) : Shield (3935409001731658531421074+5440166188265831286177792*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨466945501670309093327794+645488468627244630147072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 263889737543351402+364791569817010176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 417010943278382462+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_6 (z : ℕ) : Shield (8854670253896266190209426+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b243_183[0]'(by decide)) ∈ Row314FootRank.b243_183 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_183[0]'(by decide)).form = ⟨1191756178,679477248⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14592046927197216011698+20171514644601394692096*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_183, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 3092457861836160+4274901208793088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1963954,1119744⟩, _, .b243_183, _, gate_mem, 13031591977449501+18014398509481984*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_7 (z : ℕ) : Shield (4104013198274191255186+5673238493794142257152*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2308507424029232581042+3191196652759205019648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 244618248836646+338151365148672*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 6184915723672282+8549802417586176*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_8 (z : ℕ) : Shield (608001955299860915602+840479776858391445504*z) := by
  have gate_mem : (Row314FootRank.b243_107[0]'(by decide)) ∈ Row314FootRank.b243_107 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_107[0]'(by decide)).form = ⟨10200466,7077888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_198[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_198 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_198[16]'(by decide)).gate.form = ⟨486089650,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨96187809334548308914+132966527198300209152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_107, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_198, _, ticket_mem, 251664865057+347892350976*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1613746,1119744⟩, _, .b243_107, _, gate_mem, 85901607273222+118747255799808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_9 (z : ℕ) : Shield (6485354189865386690194+8965117619822842085376*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_512[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_512 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_512[0]'(by decide)).gate.form = ⟨128536498,75497472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3648011731799280013234+5042878661150348673024*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_512, _, ticket_mem, 48319654091188+66795331387392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 9773693983087061+13510798882111488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_10 (z : ℕ) : Shield (12970708379730550668178+17930235239645684170752*z) := by
  have gate_mem : (Row314FootRank.b243_147[0]'(by decide)) ∈ Row314FootRank.b243_147 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_126[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_126 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_126[0]'(by decide)).gate.form = ⟨1835021746,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1539004949352794830258+2127464435172803346432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_147, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_126, _, ticket_mem, 1274053379356+1761205026816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1798066,1119744⟩, _, .b243_147, _, gate_mem, 1374425716371593+1899956092796928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_11 (z : ℕ) : Shield (276708445434251224121746+382511685112441262309376*z) := by
  have gate_mem : (Row314FootRank.b27_9[0]'(by decide)) ∈ Row314FootRank.b27_9 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_9[0]'(by decide)).form = ⟨202473874,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨228000733237450654642+315179916321896792064*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_9, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 128852410909836+178120883699712*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨166834,124416⟩, _, .b27_9, _, gate_mem, 1832567621828788+2533274790395904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_12 (z : ℕ) : Shield (2213667563474041917193810+3060093480899530098475008*z) := by
  have gate_mem : (Row314FootRank.b729_705[0]'(by decide)) ∈ Row314FootRank.b729_705 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_705[0]'(by decide)).form = ⟨4752981586,2415919104⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_666[18]'(by decide)) ∈ Row314IndependentOwnOne.replace729_666 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_666[18]'(by decide)).gate.form = ⟨1113662386,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3078009898705628505010+4254928870345606692864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_705, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_666, _, ticket_mem, 8053275681862+11132555231232*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨6608818,3359232⟩, _, .b729_705, _, gate_mem, 916283810914406+1266637395197952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_13 (z : ℕ) : Shield (13282005380844251775108754+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_27[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_27 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_27[17]'(by decide)).gate.form = ⟨778642354,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7471128026724891623498674+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_27, _, ticket_mem, 19547387966174035+27021597764222976*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 6672175092454071307+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_14 (z : ℕ) : Shield (983852250432883935250834+1360041547066457821544448*z) := by
  have gate_mem : (Row314FootRank.b729_504[0]'(by decide)) ∈ Row314FootRank.b729_504 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_504[0]'(by decide)).form = ⟨255429010,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_410[8]'(by decide)) ∈ Row314IndependentOwnOne.replace729_410 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_410[8]'(by decide)).gate.form = ⟨1194477490,764411904⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨21888070390795055810482+30257271966902092038144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_504, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_410, _, ticket_mem, 28633869091073+39582418599936*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5682610,3359232⟩, _, .b729_504, _, gate_mem, 6515795988724521+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_15 (z : ℕ) : Shield (17709340507792419873015442+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_130[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_130 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_130[0]'(by decide)).gate.form = ⟨3709800370,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9961504035633236178571186+13770420664047885443137536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_130, _, ticket_mem, 4123277149114854+5699868278390784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 26688700369816412085+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_16 (z : ℕ) : Shield (94449816041558940817190290+130563988518379950868267008*z) := by
  have gate_mem : (Row314FootRank.b27_13[23]'(by decide)) ∈ Row314FootRank.b27_13 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_13[23]'(by decide)).form = ⟨14052754,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_136[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_136 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_136[16]'(by decide)).gate.form = ⟨22936786354,19327352832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1245188004454146192414130+1721302583005985680392192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_13, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_136, _, ticket_mem, 64426205454918+89060441849856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨185266,124416⟩, _, .b27_13, _, gate_mem, 10008262638681087579+13835058055282163712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_17 (z : ℕ) : Shield (850048344374021066324395666+1175075896665419557814403072*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_598[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_598 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_598[0]'(by decide)).gate.form = ⟨463869874,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨478152193710386849807472562+660980191874298501270601728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_598, _, ticket_mem, 1876549244752683166+2594073385365405696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 1281057617751165042564+1770887431076116955136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_18 (z : ℕ) : Shield (62966544027705275597670034+87042659012253300578844672*z) := by
  have gate_mem : (Row314FootRank.b243_29[0]'(by decide)) ∈ Row314FootRank.b243_29 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_29[0]'(by decide)).form = ⟨1353139858,1207959552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨58368187708787467842994+80686058578405578768384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_29, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 12369831447344348+17099604835172352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1254322,1119744⟩, _, .b243_29, _, gate_mem, 52126367909796763+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_19 (z : ℕ) : Shield (83106267265053216949906+114883079499331380707328*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_598[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_598 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_598[0]'(by decide)).gate.form = ⟨463869874,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨46747275336592434534322+64621732218373901647872*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_598, _, ticket_mem, 183463686627486+253613523861504*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 125244543404365017+173133498956120064*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_20 (z : ℕ) : Shield (38912125139192726996626+53790705718937052512256*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_236[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_236 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_236[0]'(by decide)).gate.form = ⟨18608050,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨21888070390795908935602+30257271966902092038144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_236, _, ticket_mem, 2319343396377128+3206175906594816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 58642163898522988+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_21 (z : ℕ) : Shield (466945501670312815568530+645488468627244630147072*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_68[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_68 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_68[0]'(by decide)).gate.form = ⟨48334258,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨262656844689550958757298+363087263602825104457728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_68, _, ticket_mem, 6958030189131390+9618527719784448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 703705966782276015+972777519512027136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_22 (z : ℕ) : Shield (25215057090196892195704210+34856377305871210027941888*z) := by
  have gate_mem : (Row314FootRank.b243_223[17]'(by decide)) ∈ Row314FootRank.b243_223 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_223[17]'(by decide)).form = ⟨17186194,8957952⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_71[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_71 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_71[5]'(by decide)).gate.form = ⟨259647922,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3151882136274611524463026+4357047163233901253492736*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_223, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_71, _, ticket_mem, 27832120756525563+38474110879137792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2148274,1119744⟩, _, .b243_223, _, gate_mem, 2814823867129104083+3891110078048108544*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_23 (z : ℕ) : Shield (69177111358564836032914+95627921278110315577344*z) := by
  have gate_mem : (Row314FootRank.b2187_1830[0]'(by decide)) ∈ Row314FootRank.b2187_1830 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_1830[0]'(by decide)).form = ⟨8875393426,4831838208⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨144281714001828476338+199449790797450313728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_1830, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 30577281104580+42268920643584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨18511282,10077696⟩, _, .b2187_1830, _, gate_mem, 14316934545536+19791209299968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_24 (z : ℕ) : Shield (4427335126948151989155538+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b243_55[0]'(by decide)) ∈ Row314FootRank.b243_55 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_55[0]'(by decide)).form = ⟨11581138,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨525313689379102018244530+726174527205650208915456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_55, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 27832120756525569+38474110879137792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1374130,1119744⟩, _, .b243_55, _, gate_mem, 469137311188184100+648518346341351424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_25 (z : ℕ) : Shield (358614145282800340625917330+495735143905723875952951296*z) := by
  have gate_mem : (Row314FootRank.b243_240[11]'(by decide)) ∈ Row314FootRank.b243_240 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_240[11]'(by decide)).form = ⟨3603039634,1811939328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨221616712706808682180018+306354878664883681886208*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_240, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 166992724539153435+230844665274826752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2226610,1119744⟩, _, .b243_240, _, gate_mem, 197917303157515182+273593677362757632*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_26 (z : ℕ) : Shield (17709340507792597965264274+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b243_33[0]'(by decide)) ∈ Row314FootRank.b243_33 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_33[0]'(by decide)).form = ⟨171627922,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_578[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_578 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_578[0]'(by decide)).gate.form = ⟨541487026,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨131328422344775430467506+181543631801412552228864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_33, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_578, _, ticket_mem, 434876886820710+601157982486528*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1272754,1119744⟩, _, .b243_33, _, gate_mem, 117284327797045958+162129586585337856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_27 (z : ℕ) : Shield (3935409001731690359262994+5440166188265831286177792*z) := by
  have gate_mem : (Row314FootRank.b729_383[0]'(by decide)) ∈ Row314FootRank.b729_383 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_383[0]'(by decide)).form = ⟨115183378,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_412[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_412 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_412[16]'(by decide)).gate.form = ⟨354540466,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨175104563126367326165938+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_383, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_412, _, ticket_mem, 773114465459042+1068725302198272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5125042,3359232⟩, _, .b729_383, _, gate_mem, 52126367909798228+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_28 (z : ℕ) : Shield (11806227005195071926570898+16320498564797493858533376*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_148[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_148 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_148[0]'(by decide)).gate.form = ⟨60762034,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2801673010021877420074930+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_148, _, ticket_mem, 74218988684068186+102597629011034112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 2502065659670315196+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_29 (z : ℕ) : Shield (141674724062340837727014802+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_710[19]'(by decide)) ∈ Row314IndependentOwnOne.replace729_710 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_710[19]'(by decide)).gate.form = ⟨167672242,84934656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨33620076120262523015297458+46475169741161613370589184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_710, _, ticket_mem, 395834606315030261+547187354725515264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 30024787916043776983+41505174165846491136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_30 (z : ℕ) : Shield (425024172187022586740844178+587537948332709778907201536*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨239076096855200205041724850+330490095937149250635300864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 60049575832087564360+83010348331692982272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 213509602958533562171+295147905179352825856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_31 (z : ℕ) : Shield (283349448124681703423886226+391691965555139852604801024*z) := by
  have gate_mem : (Row314FootRank.b729_480[0]'(by decide)) ∈ Row314FootRank.b729_480 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_480[0]'(by decide)).form = ⟨187843474,113246208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_162[19]'(by decide)) ∈ Row314IndependentOwnOne.replace729_162 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_162[19]'(by decide)).gate.form = ⟨212634921394,173946175488⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨8405019030065631583496626+11618792435290403342647296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_480, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_162, _, ticket_mem, 48319654091189+66795331387392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5572018,3359232⟩, _, .b729_480, _, gate_mem, 2502065659670314994+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_32 (z : ℕ) : Shield (850048344374044980707846290+1175075896665419557814403072*z) := by
  have gate_mem : (Row314FootRank.b2187_1578[0]'(by decide)) ∈ Row314FootRank.b2187_1578 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_1578[0]'(by decide)).form = ⟨779872402,452984832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_217[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_217 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_217[0]'(by decide)).gate.form = ⟨53610418,28311552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨18911292817647668180420530+26142282979403407520956416*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_1578, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_217, _, ticket_mem, 667970898156613531+923378661099307008*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨17350066,10077696⟩, _, .b2187_1578, _, gate_mem, 1876549244752735959+2594073385365405696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_33 (z : ℕ) : Shield (850048344374045172471826066+1175075896665419557814403072*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_270[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_270 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_270[10]'(by decide)).gate.form = ⟨523838386,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨478152193710400409515402162+660980191874298501270601728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_270, _, ticket_mem, 1251032829835157588+1729382256910270464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 1281057617751201371514+1770887431076116955136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_34 (z : ℕ) : Shield (188899632083121103779916690+261127977036759901736534016*z) := by
  have gate_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_666[7]'(by decide)) ∈ Row314IndependentOwnOne.replace729_666 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_666[7]'(by decide)).gate.form = ⟨742441906,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7471128026725004592858034+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_666, _, ticket_mem, 29321081949261496+40532396646334464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 6672175092454172196+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_35 (z : ℕ) : Shield (32832105586194018346642+45385907950353138057216*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨18468059392234135319986+25529573222073640157184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 3913891981386424+5410421842378752*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 49479325789379005+68398419340689408*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_36 (z : ℕ) : Shield (207531334075695040448146+286883763834330946732032*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_157[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_157 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_157[0]'(by decide)).gate.form = ⟨3197077426,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨116736375417578460252082+161372117156811157536768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_157, _, ticket_mem, 96639308182378+133590662774784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 104252735819596674+144115188075855872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_37 (z : ℕ) : Shield (622594002227087424366226+860651291502992840196096*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_259[7]'(by decide)) ∈ Row314IndependentOwnOne.replace729_259 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_259[7]'(by decide)).gate.form = ⟨921015730,679477248⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨350209126252736676206002+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_259, _, ticket_mem, 515409643639364+712483534798848*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 938274622376373552+1297036692682702848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_38 (z : ℕ) : Shield (415062668151389771376274+573767527668661893464064*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨233472750835156746399154+322744234313622315073536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 58642163898523085+81064793292668928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 625516414917579587+864691128455135232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_39 (z : ℕ) : Shield (3735564013362510412859026+5163907749017957041176576*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_355[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_355 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_355[0]'(by decide)).gate.form = ⟨378935218,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2101254757516412107233202+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_355, _, ticket_mem, 8246554298229813+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 5629647734258220022+7782220156096217088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_40 (z : ℕ) : Shield (3735564013362511370364562+5163907749017957041176576*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2101254757516412645830066+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 527779475086708261+729583139634020352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 5629647734258221465+7782220156096217088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_41 (z : ℕ) : Shield (92236148478086572567954+127503895037480420769792*z) := by
  have gate_mem : (Row314FootRank.b27_13[23]'(by decide)) ∈ Row314FootRank.b27_13 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_13[23]'(by decide)).form = ⟨14052754,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_169[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_169 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_169[6]'(by decide)).gate.form = ⟨837131698,679477248⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1216003910599774150066+1680959553716782891008*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_13, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_169, _, ticket_mem, 1789616818191+2473901162496*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨185266,124416⟩, _, .b27_13, _, gate_mem, 9773693983087175+13510798882111488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_42 (z : ℕ) : Shield (830125336302783181942354+1147535055337323786928128*z) := by
  have gate_mem : (Row314FootRank.b243_201[6]'(by decide)) ∈ Row314FootRank.b243_201 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_201[6]'(by decide)).form = ⟨69004882,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨24624079189645546046386+34039430962764853542912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_201, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 13916060378262863+19237055439568896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2046898,1119744⟩, _, .b243_201, _, gate_mem, 21990811461946252+30399297484750848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_43 (z : ℕ) : Shield (553416890868519446357650+765023370224882524618752*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨311297001113542188576178+430325645751496420098048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 78189551864697412+108086391056891904*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 834021886556772409+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_44 (z : ℕ) : Shield (553416890868522124232338+765023370224882524618752*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨311297001113543694880690+430325645751496420098048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 16493108596459689+22799473113563136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 834021886556776444+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_45 (z : ℕ) : Shield (6641002690422241195902610+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3735564013362510672695218+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 197917303157515560+273593677362757632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 10008262638681280736+13835058055282163712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_46 (z : ℕ) : Shield (6641002690422265956640402+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3735564013362524600610226+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 938274622376373566+1297036692682702848*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 10008262638681318051+13835058055282163712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_47 (z : ℕ) : Shield (1475778375649392293056402+2040062320599686732316672*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_718[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_718 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_718[0]'(by decide)).gate.form = ⟨2704417714,905969664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨350209126252736647668658+484116351470433472610304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_718, _, ticket_mem, 386557232729521+534362651099136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 312758207458791158+432345564227567616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_48 (z : ℕ) : Shield (4427335126948156388361874+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_355[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_355 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_355[0]'(by decide)).gate.form = ⟨378935218,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2490376008908337968453554+3442605166011971360784384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_355, _, ticket_mem, 9773693983087177+13510798882111488*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 6672175092454180512+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_49 (z : ℕ) : Shield (4427335126948177083811474+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_509[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_509 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_509[0]'(by decide)).gate.form = ⟨1025806258,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2490376008908349609643954+3442605166011971360784384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_509, _, ticket_mem, 4123277149114921+5699868278390784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 6672175092454211701+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_50 (z : ℕ) : Shield (13282005380844472677599698+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b243_157[0]'(by decide)) ∈ Row314FootRank.b243_157 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_157[0]'(by decide)).form = ⟨248678866,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_71[25]'(by decide)) ∈ Row314IndependentOwnOne.replace243_71 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_71[25]'(by decide)).gate.form = ⟨1038588850,452984832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨98496316758581752339378+136157723851059414171648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_157, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_71, _, ticket_mem, 217438443410354+300578991243264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1844146,1119744⟩, _, .b243_157, _, gate_mem, 87963245847784628+121597189939003392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_51 (z : ℕ) : Shield (717228290565603729335191186+991470287811447751905902592*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_418[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_418 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_418[0]'(by decide)).gate.form = ⟨202347442,169869312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨403440913443152097751045042+557702036893939360447070208*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_418, _, ticket_mem, 2375007637890192300+3283124128353091584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 360297454992526950579+498062089990157893632*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_52 (z : ℕ) : Shield (1967704500865846806474130+2720083094132915643088896*z) := by
  have gate_mem : (Row314FootRank.b27_13[23]'(by decide)) ∈ Row314FootRank.b27_13 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_13[23]'(by decide)).form = ⟨14052754,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_571[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_571 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_571[16]'(by decide)).gate.form = ⟨2154346930,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨25941416759461847546290+35860470479291368341504*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_13, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_571, _, ticket_mem, 21475401818305+29686813949952*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨185266,124416⟩, _, .b27_13, _, gate_mem, 208505471639193089+288230376151711744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_53 (z : ℕ) : Shield (53128021523378041667141074+73442243541588722363400192*z) := by
  have gate_mem : (Row314FootRank.b729_494[0]'(by decide)) ∈ Row314FootRank.b729_494 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_494[0]'(by decide)).form = ⟨31669714,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_279[14]'(by decide)) ∈ Row314IndependentOwnOne.replace729_279 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_279[14]'(by decide)).gate.form = ⟨528556978,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9455646408823875091637170+13071141489701703760478208*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_494, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_279, _, ticket_mem, 24739662894689496+34199209670344704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5636530,3359232⟩, _, .b729_494, _, gate_mem, 2814823867129116145+3891110078048108544*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_54 (z : ℕ) : Shield (35418681015585246410389138+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b243_157[2]'(by decide)) ∈ Row314FootRank.b243_157 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_157[2]'(by decide)).form = ⟨69940882,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1880[5]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1880 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1880[5]'(by decide)).gate.form = ⟨3369647026,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨933891003340626614336434+1290976937254489260294144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_157, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1880, _, ticket_mem, 515409643639361+712483534798848*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1844146,1119744⟩, _, .b243_157, _, gate_mem, 834021886556772452+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_55 (z : ℕ) : Shield (35418681015585258245290066+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b243_77[14]'(by decide)) ∈ Row314FootRank.b243_77 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_77[14]'(by decide)).form = ⟨13989970,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_333[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_333 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_333[16]'(by decide)).gate.form = ⟨556868530,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3735564013362507705557938+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_77, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_333, _, ticket_mem, 9773693983087179+13510798882111488*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1475506,1119744⟩, _, .b243_77, _, gate_mem, 3336087546227090928+4611686018427387904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_56 (z : ℕ) : Shield (637536258280536626162792530+881306922499064668360802304*z) := by
  have gate_mem : (Row314FootRank.b243_212[29]'(by decide)) ∈ Row314FootRank.b243_212 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_212[29]'(by decide)).form = ⟨19888210,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨67240152240525347290607026+92950339482323226741178368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_212, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 16888943202774700221+23346660468288651264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2097586,1119744⟩, _, .b243_212, _, gate_mem, 60049575832087823010+83010348331692982272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_57 (z : ℕ) : Shield (141674724062340978475319698+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b243_210[0]'(by decide)) ∈ Row314FootRank.b243_210 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_210[0]'(by decide)).form = ⟨1267253650,679477248⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_415[14]'(by decide)) ∈ Row314IndependentOwnOne.replace729_415 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_415[14]'(by decide)).gate.form = ⟨8531344306,5435817984⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨233472750835156641774514+322744234313622315073536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_210, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_415, _, ticket_mem, 42950803636612+59373627899904*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2088370,1119744⟩, _, .b243_210, _, gate_mem, 208505471639193101+288230376151711744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_58 (z : ℕ) : Shield (425024172187023126860756434+587537948332709778907201536*z) := by
  have gate_mem : (Row314FootRank.b243_0[13]'(by decide)) ∈ Row314FootRank.b243_0 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_0[13]'(by decide)).form = ⟨113341906,113246208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_72[2]'(by decide)) ∈ Row314IndependentOwnOne.replace729_72 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_72[2]'(by decide)).gate.form = ⟨472532914,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4202509515032821444790194+5809396217645201671323648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_0, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_72, _, ticket_mem, 9773693983087180+13510798882111488*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1120690,1119744⟩, _, .b243_0, _, gate_mem, 3753098489505477541+5188146770730811392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_59 (z : ℕ) : Shield (425024172187024431889254034+587537948332709778907201536*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨239076096855201242937705394+330490095937149250635300864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 50666829608324102387+70039981404865953792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 640528808875603467231+885443715538058477568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_60 (z : ℕ) : Shield (425024172187025032269232210+587537948332709778907201536*z) := by
  have gate_mem : (Row314FootRank.b243_212[29]'(by decide)) ∈ Row314FootRank.b243_212 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_212[29]'(by decide)).form = ⟨19888210,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨44826768160350296372145586+61966892988215484494118912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_212, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 11259295468516483101+15564440312192434176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2097586,1119744⟩, _, .b243_212, _, gate_mem, 40033050554725273250+55340232221128654848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_61 (z : ℕ) : Shield (94449816041560654849745554+130563988518379950868267008*z) := by
  have gate_mem : (Row314FootRank.b243_83[0]'(by decide)) ∈ Row314FootRank.b243_83 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_83[0]'(by decide)).form = ⟨810787474,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_306[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_306 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_306[5]'(by decide)).gate.form = ⟨542712754,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨175104563126367486026674+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_83, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_306, _, ticket_mem, 458141905457210+633318697598976*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1503154,1119744⟩, _, .b243_83, _, gate_mem, 156379103729394830+216172782113783808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_62 (z : ℕ) : Shield (94449816041560976739274642+130563988518379950868267008*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_716[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_716 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_716[0]'(by decide)).gate.form = ⟨897980338,452984832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨22413384080175114597308338+30983446494107742247059456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_716, _, ticket_mem, 49479325789379000+68398419340689408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 20016525277362606628+27670116110564327424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_63 (z : ℕ) : Shield (283349448124683355075021714+391691965555139852604801024*z) := by
  have gate_mem : (Row314FootRank.b729_218[0]'(by decide)) ∈ Row314FootRank.b729_218 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_218[0]'(by decide)).form = ⟨784763794,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_285[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_285 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_285[0]'(by decide)).gate.form = ⟨472625074,339738624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1575941068137315108106162+2178523581616950626746368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_218, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_285, _, ticket_mem, 4638686792754287+6412351813189632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4364722,3359232⟩, _, .b729_218, _, gate_mem, 469137311188186795+648518346341351424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
