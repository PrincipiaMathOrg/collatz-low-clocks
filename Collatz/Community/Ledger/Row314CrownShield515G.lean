import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 384..447 of the 515-row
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

theorem shield_384 (z : ℕ) : Shield (1708698578377064203968685714+3965881151245791007623610368*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨961142950337098614732385714+2230808147575757441788280832*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 241413622026381909965+560319851238927630336*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 2575078634948073706307+5976745079881894723584*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_385 (z : ℕ) : Shield (395978693528773431270802+919064635994651045658624*z) := by
  have gate_mem : (Row314FootRank.b729_168[10]'(by decide)) ∈ Row314FootRank.b729_168 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_168[10]'(by decide)).form = ⟨33074578,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨49497336691096678908850+114883079499331380707328*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_168, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 27972941471295775+64925062108545024*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4134322,3359232⟩, _, .b729_168, _, gate_mem, 14734718141258679+34199209670344704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_386 (z : ℕ) : Shield (7910641566560482352023186+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_262[14]'(by decide)) ∈ Row314IndependentOwnOne.replace729_262 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_262[14]'(by decide)).gate.form = ⟨712572850,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4449735881190271323013042+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_262, _, ticket_mem, 14734718141258659+34199209670344704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 11921660346981822602+27670116110564327424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_387 (z : ℕ) : Shield (10547522088747296218625746+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b243_169[15]'(by decide)) ∈ Row314FootRank.b243_169 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_169[15]'(by decide)).form = ⟨72038098,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨278108492574391599514546+645488468627244630147072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_169, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 58938872565034568+136796838681378816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1899442,1119744⟩, _, .b243_169, _, gate_mem, 248367923895454316+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_388 (z : ℕ) : Shield (2502976433169536904296530+11618792435290403342647296*z) := by
  have gate_mem : (Row314FootRank.b243_77[14]'(by decide)) ∈ Row314FootRank.b243_77 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_77[14]'(by decide)).form = ⟨13989970,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨263985795685849595375026+1225419514659534727544832*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_77, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 66306231635664221+307792887033102336*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1475506,1119744⟩, _, .b243_77, _, gate_mem, 235755490260139455+1094374709451030528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_389 (z : ℕ) : Shield (2224867940595142403540626+10327815498035914082353152*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_127[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_127 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_127[0]'(by decide)).gate.form = ⟨57499570,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1251488216584767601991602+5809396217645201671323648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_127, _, ticket_mem, 33153115817832087+153896443516551168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 1117655657529549254+5188146770730811392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_390 (z : ℕ) : Shield (13349207643570883164423826+61966892988215484494118912*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2149[1]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2149 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2149[1]'(by decide)).gate.form = ⟨2395008946,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7508929299508621779988402+34856377305871210027941888*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2149, _, ticket_mem, 6216209215843528+28855583159353344*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 20117801835531929922+93386641873154605056*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_391 (z : ℕ) : Shield (5932981174920390120490642+27540841328095770886275072*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_164[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_164 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_164[0]'(by decide)).gate.form = ⟨252989362,150994944⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3337301910892719442775986+15491723247053871123529728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_164, _, ticket_mem, 22102077211888096+102597629011034112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 8941245260236409685+41505174165846491136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_392 (z : ℕ) : Shield (17798943524761151209055890+82622523984287312658825216*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨10011905732678147555093938+46475169741161613370589184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 2514725229441487517+11673330234144325632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 26823735780709200195+124515522497539473408*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_393 (z : ℕ) : Shield (47463849399363110305220242+220326730624766167090200576*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_355[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_355 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_355[0]'(by decide)).gate.form = ⟨378935218,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨26698415287141749546686386+123933785976430968988237824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_355, _, ticket_mem, 104780217893395401+486388759756013568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 71529962081891261430+332041393326771929088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_394 (z : ℕ) : Shield (3515840696249118142788754+16320498564797493858533376*z) := by
  have gate_mem : (Row314FootRank.b243_223[0]'(by decide)) ∈ Row314FootRank.b243_223 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_223[0]'(by decide)).form = ⟨18540164242,9663676416⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨407385487169521192882+1891079497931380752384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_223, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 21584059777233+100192997081088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2148274,1119744⟩, _, .b243_223, _, gate_mem, 363820201018732+1688849860263936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_395 (z : ℕ) : Shield (10547522088747354364581010+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b243_239[0]'(by decide)) ∈ Row314FootRank.b243_239 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_239[0]'(by decide)).form = ⟨1198527634,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_333[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_333 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_333[16]'(by decide)).gate.form = ⟨556868530,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19554503384137017140146+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_239, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_333, _, ticket_mem, 51162215768258+237494511599616*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2222002,1119744⟩, _, .b243_239, _, gate_mem, 17463369648899226+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_396 (z : ℕ) : Shield (208581369430794794835346+968232702940866945220608*z) := by
  have gate_mem : (Row314FootRank.b729_132[11]'(by decide)) ∈ Row314FootRank.b729_132 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_132[11]'(by decide)).form = ⟨31747474,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨26072671178849349354418+121029087867608368152576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_132, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 14734718141258719+68398419340689408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3968434,3359232⟩, _, .b729_132, _, gate_mem, 7761497621732987+36028797018963968*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_397 (z : ℕ) : Shield (1041731815659162069870226+1530046740449765049237504*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_76[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_76 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_76[0]'(by decide)).gate.form = ⟨39062962,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨585974146308278664302002+860651291502992840196096*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_76, _, ticket_mem, 15523013705896765+22799473113563136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 1569932447885263052+2305843009213693952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_398 (z : ℕ) : Shield (6250390893954967776151186+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_124[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_124 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_124[0]'(by decide)).gate.form = ⟨114067378,75497472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3515844877849669374085042+5163907749017957041176576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_124, _, ticket_mem, 46569041117690262+68398419340689408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 9419594687311571324+13835058055282163712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_399 (z : ℕ) : Shield (12500781787909937309599378+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7031689755699339736649650+10327815498035914082353152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 372552328941522159+547187354725515264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 18839189374623145298+27670116110564327424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_400 (z : ℕ) : Shield (8138529809837197895314+11953490159763789447168*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_437[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_437 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_437[0]'(by decide)).gate.form = ⟨241538482,150994944⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4577923018033423816114+6723838214867131564032*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_437, _, ticket_mem, 30318386144328+44530220924928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 12265097249103607+18014398509481984*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_401 (z : ℕ) : Shield (2777951508424431205783186+4080124641199373464633344*z) := by
  have gate_mem : (Row314FootRank.b729_269[0]'(by decide)) ∈ Row314FootRank.b729_269 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_269[0]'(by decide)).form = ⟨6461074,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1977662743790439793960882+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_269, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 104780342514803133+153896443516551168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4599730,3359232⟩, _, .b729_269, _, gate_mem, 588724667956973436+864691128455135232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_402 (z : ℕ) : Shield (494415685947603471713938+1452349054411300417830912*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[7]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[7]'(by decide)).gate.form = ⟨236603314,143327232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨278108823345526952839090+816946343106356485029888*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 1940376713237068+5699868278390784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 745104657883034744+2188749418902061056*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_403 (z : ℕ) : Shield (24415589429511282534034+71720940958582736683008*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨13733769054100096425394+40343029289202789384192*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_2059, _, ticket_mem, 323396118872842+949978046398464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 36795291747310356+108086391056891904*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_404 (z : ℕ) : Shield (439480609731203478896530+1290976937254489260294144*z) := by
  have gate_mem : (Row314FootRank.b6561_263[14]'(by decide)) ∈ Row314FootRank.b6561_263 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b6561_263[14]'(by decide)).form = ⟨16564114,15925248⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_225[15]'(by decide)) ∈ Row314IndependentOwnOne.replace729_225 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_225[15]'(by decide)).gate.form = ⟨882451378,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨834326470036581604467634+2450839029319069455089664*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of6561_263, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_225, _, ticket_mem, 2182923802391703+6412351813189632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨31445938,30233088⟩, _, .b6561_263, _, gate_mem, 27596468810482792+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_405 (z : ℕ) : Shield (71195858776454969309636242+209138263835227260167651328*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨40047670561755920236670386+117640273407315333844303872*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 10058912881420978871+29548117155177824256*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 107295070735157107971+315179916321896792064*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_406 (z : ℕ) : Shield (65108238478696732272274+191255842556220631154688*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨36623384144266911903154+107581411437874105024512*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 9198822936827585+27021597764222976*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 98120777992827587+288230376151711744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_407 (z : ℕ) : Shield (94927811701939866598745746+278851018446969680223535104*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨53396894082341174961794482+156853697876420445125738496*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 13411883841894625429+39397489540237099008*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 143060094313542671257+420239888429195722752*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_408 (z : ℕ) : Shield (7031689755699256231929490+20655630996071828164706304*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_406[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_406 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_406[0]'(by decide)).gate.form = ⟨7523763634,4831838208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3955325487580831630460338+11618792435290403342647296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_406, _, ticket_mem, 818596425896888+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 10597044023225393384+31128880624384868352*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_409 (z : ℕ) : Shield (1562597723488724465329810+4590140221349295147712512*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨878961219462407511748018+2581953874508978520588288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 220771750483862482+648518346341351424*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 2354898671827866489+6917529027641081856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_410 (z : ℕ) : Shield (3125195446977439396686226+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b243_178[0]'(by decide)) ∈ Row314FootRank.b243_178 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_178[0]'(by decide)).form = ⟨65431954,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_73[8]'(by decide)) ∈ Row314IndependentOwnOne.replace243_73 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_73[8]'(by decide)).gate.form = ⟨6286234546,4831838208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨92702941115175509447602+272315447702118828343296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_178, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_73, _, ticket_mem, 19185853731957+56358560858112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1940914,1119744⟩, _, .b243_178, _, gate_mem, 82789406431448177+243194379878006784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_411 (z : ℕ) : Shield (2083463631318294429632146+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_41[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_41 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_41[0]'(by decide)).gate.form = ⟨353121202,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1171948292616540616668082+3442605166011971360784384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_41, _, ticket_mem, 3880753426474135+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 3139864895770481332+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_412 (z : ℕ) : Shield (2083463631318297792882322+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace81_35[0]'(by decide)) ∈ Row314IndependentOwnOne.replace81_35 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace81_35[0]'(by decide)).gate.form = ⟨433010098,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1171948292616542508496306+3442605166011971360784384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace81_35, _, ticket_mem, 3880753426474141+11399736556781568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 3139864895770486400+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_413 (z : ℕ) : Shield (506281662410346743431434130+1487205431717171627858853888*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_110[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_110 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_110[0]'(by decide)).gate.form = ⟨109717426,75497472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨120143011685267830716639154+352920820221946001532911616*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_110, _, ticket_mem, 1591351451943554224+4674604471815241728*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 107295070735157170492+315179916321896792064*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_414 (z : ℕ) : Shield (12500781787909770352543378+36721121770794361181700096*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7031689755699245823305650+20655630996071828164706304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 372552328941517184+1094374709451030528*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 6279729791540964561+18446744073709551616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_415 (z : ℕ) : Shield (12500781787909795824387730+36721121770794361181700096*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_721[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_721 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_721[5]'(by decide)).gate.form = ⟨450543538,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨7031689755699260151218098+20655630996071828164706304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_721, _, ticket_mem, 31046027411793160+91197892454252544*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 18839189374622932074+55340232221128654848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_416 (z : ℕ) : Shield (37502345363729330009687698+110163365312383083545100288*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_320[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_320 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_320[6]'(by decide)).gate.form = ⟨618809266,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨21095069267097748130449330+61966892988215484494118912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_320, _, ticket_mem, 49060388996413809+144115188075855872*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 56517568123868709624+166020696663385964544*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_417 (z : ℕ) : Shield (37502345363729365250581906+110163365312383083545100288*z) := by
  have gate_mem : (Row314FootRank.b243_107[0]'(by decide)) ∈ Row314FootRank.b243_107 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_107[0]'(by decide)).form = ⟨10200466,7077888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_142[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_142 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_142[0]'(by decide)).gate.form = ⟨3829106098,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5932988231371247236908466+17428188652935605013970944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_107, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_142, _, ticket_mem, 2455789277690667+7213895789838336*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1613746,1119744⟩, _, .b243_107, _, gate_mem, 5298522011612696505+15564440312192434176*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_418 (z : ℕ) : Shield (1012563324820691910384510610+2974410863434343255717707776*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨569566870211639199591287218+1673106110681818081341210624*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 60353477288525814435+177288702931066945536*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 508658113114818386693+1494186269970473680896*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_419 (z : ℕ) : Shield (8333854525273184304473746+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4687793170466166171266482+13770420664047885443137536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 1177449335913931429+3458764513820540928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 12559459583081935257+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_420 (z : ℕ) : Shield (8333854525273190843662354+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b2187_1235[0]'(by decide)) ∈ Row314FootRank.b2187_1235 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_1235[0]'(by decide)).form = ⟨11341250578,7247757312⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_285[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_285 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_285[0]'(by decide)).gate.form = ⟨472625074,339738624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨11587867639396965265330+34039430962764853542912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_1235, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_285, _, ticket_mem, 34108184412369+100192997081088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨15769522,10077696⟩, _, .b2187_1235, _, gate_mem, 1149852867103448+3377699720527872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_421 (z : ℕ) : Shield (150009381454917318719491090+440653461249532334180401152*z) := by
  have gate_mem : (Row314FootRank.b729_179[0]'(by decide)) ∈ Row314FootRank.b729_179 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_179[0]'(by decide)).form = ⟨23514130,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_117[6]'(by decide)) ∈ Row314IndependentOwnOne.replace243_117 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_117[6]'(by decide)).gate.form = ⟨188818354,127401984⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨26698447041170587242800050+78426848938210222562869248*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_179, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_117, _, ticket_mem, 209560685029603519+615585774066204672*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4185010,3359232⟩, _, .b729_179, _, gate_mem, 7947783017419037220+23346660468288651264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_422 (z : ℕ) : Shield (625744852527436192685458+1838129271989302091317248*z) := by
  have gate_mem : (Row314FootRank.b729_168[10]'(by decide)) ∈ Row314FootRank.b729_168 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_168[10]'(by decide)).form = ⟨33074578,26873856⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨78218106565929524085682+229766158998662761414656*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_168, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 44204206998432031+129850124217090048*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4134322,3359232⟩, _, .b729_168, _, gate_mem, 23284520558844855+68398419340689408*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_423 (z : ℕ) : Shield (63285207801293338991945362+185900678964646453482356736*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_276[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_276 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_276[10]'(by decide)).gate.form = ⟨1665530290,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨35597929388227503182969266+104569131917613630083825664*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_276, _, ticket_mem, 29469471332288038+86566749478060032*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 31791132069676196685+93386641873154605056*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_424 (z : ℕ) : Shield (168760554136781979772571410+495735143905723875952951296*z) := by
  have gate_mem : (Row314FootRank.b243_43[20]'(by decide)) ∈ Row314FootRank.b243_43 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_43[20]'(by decide)).form = ⟨33345298,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_211[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_211 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_211[5]'(by decide)).gate.form = ⟨18060471730,9663676416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨6674611760292646660926898+19606712234552555640717312*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_43, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_211, _, ticket_mem, 690690734350498+2028908190892032*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1318834,1119744⟩, _, .b243_43, _, gate_mem, 5960837263064277781+17509995351216488448*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_425 (z : ℕ) : Shield (8333854525273173568299154+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b729_437[0]'(by decide)) ∈ Row314FootRank.b729_437 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_437[0]'(by decide)).form = ⟨67936402,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_190[4]'(by decide)) ∈ Row314IndependentOwnOne.replace729_190 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_190[4]'(by decide)).gate.form = ⟨123365330866,97844723712⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨659220914596803768586162+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_437, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_190, _, ticket_mem, 6737419143183+19791209299968*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5373874,3359232⟩, _, .b729_437, _, gate_mem, 196241555985654984+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_426 (z : ℕ) : Shield (20600653581150568542226+60514543933804184076288*z) := by
  have gate_mem : (Row314FootRank.b243_23[0]'(by decide)) ∈ Row314FootRank.b243_23 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_328[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_328 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_328[0]'(by decide)).gate.form = ⟨369498034,254803968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9777263320741383116722+28720769874832845176832*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_23, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_328, _, ticket_mem, 38371707463916+112717121716224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1226674,1119744⟩, _, .b243_23, _, gate_mem, 8731695209566992+25649407252758528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_427 (z : ℕ) : Shield (13411883841894295570+157589958160948396032*z) := by
  have gate_mem : (Row314FootRank.b729_14[17]'(by decide)) ∈ Row314FootRank.b729_14 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_14[17]'(by decide)).form = ⟨10823698,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_571[3]'(by decide)) ∈ Row314IndependentOwnOne.replace729_571 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_571[3]'(by decide)).gate.form = ⟨8179795378,4586471424⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4243603871849366962+49862447699362578432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_14, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_571, _, ticket_mem, 925243716+10871635968*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3424690,3359232⟩, _, .b729_14, _, gate_mem, 1263266089346+14843406974976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_428 (z : ℕ) : Shield (109870152432800302089874+1290976937254489260294144*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_127[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_127 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_127[0]'(by decide)).gate.form = ⟨57499570,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨61801960743450169925554+726174527205650208915456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_127, _, ticket_mem, 1637192851793769+19237055439568896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 165578812862895901+1945555039024054272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_429 (z : ℕ) : Shield (267045656394675210790546+286883763834330946732032*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨150213181722004806069682+161372117156811157536768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 37729567972066696+40532396646334464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 134149575011792699+144115188075855872*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_430 (z : ℕ) : Shield (1424243500771601477431954+1530046740449765049237504*z) := by
  have gate_mem : (Row314FootRank.b729_176[0]'(by decide)) ∈ Row314FootRank.b729_176 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_176[0]'(by decide)).form = ⟨93745810,75497472⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace81_35[0]'(by decide)) ∈ Row314IndependentOwnOne.replace81_35 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace81_35[0]'(by decide)).gate.form = ⟨433010098,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨63371186038970793276850+68078861925529707085824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_176, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace81_35, _, ticket_mem, 209845390713779+225434243432448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4171186,3359232⟩, _, .b729_176, _, gate_mem, 18864783986033352+20266198323167232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_431 (z : ℕ) : Shield (22557419249223367967122+48466299163780426235904*z) := by
  have gate_mem : (Row314FootRank.b243_210[0]'(by decide)) ∈ Row314FootRank.b243_210 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_210[0]'(by decide)).form = ⟨1267253650,679477248⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_24[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_24 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨37173481428773860786+79869999842655731712*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_210, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_24, _, ticket_mem, 7878087664449+16926659444736*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2088370,1119744⟩, _, .b243_210, _, gate_mem, 33198196577764+71328803586048*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_432 (z : ℕ) : Shield (1351918635498036070910866+2904698108822600835661824*z) := by
  have gate_mem : (Row314FootRank.b243_77[0]'(by decide)) ∈ Row314FootRank.b243_77 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_77[0]'(by decide)).form = ⟨447679378,339738624⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4455786518365109120434+9573589958277615058944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_77, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 1119175417140155+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1475506,1119744⟩, _, .b243_77, _, gate_mem, 3979290372053887+8549802417586176*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_433 (z : ℕ) : Shield (5407674541992143847540370+11618792435290403342647296*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_721[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_721 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_721[5]'(by decide)).gate.form = ⟨450543538,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3041816929870580914241458+6535570744850851880239104*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_721, _, ticket_mem, 13430105005681870+28855583159353344*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 8149586681966362616+17509995351216488448*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_434 (z : ℕ) : Shield (2403410907552063696774802+5163907749017957041176576*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1351918635498035829435826+2904698108822600835661824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 339566111748598408+729583139634020352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 1207346175106127675+2594073385365405696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_435 (z : ℕ) : Shield (4806821815104127026964114+10327815498035914082353152*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2703837270996071452667314+5809396217645201671323648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 679132223497196765+1459166279268040704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 7244077050636765507+15564440312192434176*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_436 (z : ℕ) : Shield (86522792671874308513932946+185900678964646453482356736*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_70[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_70 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_70[6]'(by decide)).gate.form = ⟨248284594,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨48669070877929298539087282+104569131917613630083825664*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_70, _, ticket_mem, 214881680090909968+461689330549653504*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 130393386911461812357+280159925619463815168*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_437 (z : ℕ) : Shield (4272730502314780967059666+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b729_334[0]'(by decide)) ∈ Row314FootRank.b729_334 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_334[0]'(by decide)).form = ⟨220217554,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_27[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_27 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_27[17]'(by decide)).gate.form = ⟨778642354,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨95056779058455667876786+204236585776589121257472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_334, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_27, _, ticket_mem, 248705648253366+534362651099136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4899250,3359232⟩, _, .b729_334, _, gate_mem, 28297175979049873+60798594969501696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_438 (z : ℕ) : Shield (4272730502314781052205138+9180280442698590295425024*z) := by
  have gate_mem : (Row314FootRank.b243_77[14]'(by decide)) ∈ Row314FootRank.b243_77 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_77[14]'(by decide)).form = ⟨13989970,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨450639545166012064099762+968232702940866945220608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_77, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 113188703916199499+243194379878006784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1475506,1119744⟩, _, .b243_77, _, gate_mem, 402448725035375999+864691128455135232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_439 (z : ℕ) : Shield (8545461004629562107774610+18360560885397180590850048*z) := by
  have gate_mem : (Row314FootRank.b243_1[16]'(by decide)) ∈ Row314FootRank.b243_1 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_1[16]'(by decide)).form = ⟨2048542354,2038431744⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_92 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4694161928812625669554+10085757322300697346048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_1, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 1179048999127077+2533274790395904*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1125298,1119744⟩, _, .b243_1, _, gate_mem, 4192174219118499+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_440 (z : ℕ) : Shield (153818298083332052793140626+330490095937149250635300864*z) := by
  have gate_mem : (Row314FootRank.b243_107[0]'(by decide)) ∈ Row314FootRank.b243_107 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_107[0]'(by decide)).form = ⟨10200466,7077888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1880 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)).gate.form = ⟨710784946,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨24334535438964641164539826+52284565958806815041912832*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_107, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1880, _, ticket_mem, 63668645952862190+136796838681378816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1613746,1119744⟩, _, .b243_107, _, gate_mem, 21732231151910294820+46693320936577302528*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_441 (z : ℕ) : Shield (3797982668724249482913682+8160249282398746929266688*z) := by
  have gate_mem : (Row314FootRank.b81_25[0]'(by decide)) ∈ Row314FootRank.b81_25 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_25[0]'(by decide)).form = ⟨6186898,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_125[6]'(by decide)) ∈ Row314IndependentOwnOne.replace243_125 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_125[6]'(by decide)).gate.form = ⟨514700722,339738624⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨300426363444008015738290+645488468627244630147072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_25, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_125, _, ticket_mem, 884286749345307+1899956092796928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨489394,373248⟩, _, .b81_25, _, gate_mem, 804897450070751927+1729382256910270464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_442 (z : ℕ) : Shield (22787896012345498528908946+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨12818191506944342922511282+27540841328095770886275072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 2716528893988787951+5836665117072162816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 34342291203018751398+73786976294838206464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_443 (z : ℕ) : Shield (68363688037036495163508370+146884487083177444726800384*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[7]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[7]'(by decide)).gate.form = ⟨236603314,143327232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨38454574520833028529473458+82622523984287312658825216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 268299150023583992+576460752303423488*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 103026873609056253560+221360928884514619392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_444 (z : ℕ) : Shield (3520621446609469202578+7564317991725523009536*z) := by
  have gate_mem : (Row314FootRank.b2187_21[8]'(by decide)) ∈ Row314FootRank.b2187_21 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_21[8]'(by decide)).form = ⟨57172114,56623104⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_580[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_580 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_580[10]'(by decide)).gate.form = ⟨4338520498,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨626594979145093517746+1346286087882789617664*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_21, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_580, _, ticket_mem, 259360910762+557256278016*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨10175410,10077696⟩, _, .b2187_21, _, gate_mem, 62176412063341+133590662774784*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_445 (z : ℕ) : Shield (3204547876736085650038930+6885210332023942721568768*z) := by
  have gate_mem : (Row314FootRank.b729_245[0]'(by decide)) ∈ Row314FootRank.b729_245 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_245[0]'(by decide)).form = ⟨807133330,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_196[21]'(by decide)) ∈ Row314IndependentOwnOne.replace243_196 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_196[21]'(by decide)).gate.form = ⟨1637241778,905969664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨17823146073460437308338+38294359833110460235776*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_245, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_196, _, ticket_mem, 19673005379415+42268920643584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4489138,3359232⟩, _, .b729_245, _, gate_mem, 5305720496071850+11399736556781568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_446 (z : ℕ) : Shield (90414089863203609659026+107581411437874105024512*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨50857925548052030433202+60514543933804184076288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 2694549854493248+3206175906594816*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 45419243637877969+54043195528445952*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_447 (z : ℕ) : Shield (361656359452814558045842+430325645751496420098048*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_68[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_68 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_68[0]'(by decide)).gate.form = ⟨48334258,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨203431702192208188900786+242058175735216736305152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_68, _, ticket_mem, 5389099708986498+6412351813189632*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 545030923654535827+648518346341351424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
