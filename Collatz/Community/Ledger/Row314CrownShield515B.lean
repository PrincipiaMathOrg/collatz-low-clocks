import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 64..127 of the 515-row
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

theorem shield_64 (z : ℕ) : Shield (188899632083122182802527634+261127977036759901736534016*z) := by
  have gate_mem : (Row314FootRank.b243_16[0]'(by decide)) ∈ Row314FootRank.b243_16 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_16[0]'(by decide)).form = ⟨41232520594,38654705664⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace81_35[0]'(by decide)) ∈ Row314IndependentOwnOne.replace81_35 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace81_35[0]'(by decide)).gate.form = ⟨433010098,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5472017597699009230258+7564317991725523009536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_16, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace81_35, _, ticket_mem, 18119870284195+25048249270272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1194418,1119744⟩, _, .b243_16, _, gate_mem, 4886846991543610+6755399441055744*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_65 (z : ℕ) : Shield (377799264166244458338930898+522255954073519803473068032*z) := by
  have gate_mem : (Row314FootRank.b729_216[16]'(by decide)) ∈ Row314FootRank.b729_216 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_216[16]'(by decide)).form = ⟨195776722,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨8405019030065680240755634+11618792435290403342647296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_216, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 4750015275780391122+6566248256706183168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4355506,3359232⟩, _, .b729_216, _, gate_mem, 2502065659670329479+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_66 (z : ℕ) : Shield (49248158379291274426066+68078861925529707085824*z) := by
  have gate_mem : (Row314FootRank.b243_55[0]'(by decide)) ∈ Row314FootRank.b243_55 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_55[0]'(by decide)).form = ⟨11581138,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_43[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_43 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_43[0]'(by decide)).gate.form = ⟨92120307634,86973087744⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5843409417074111174578+8077716527296737705984*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_55, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_43, _, ticket_mem, 67186408676+92876046336*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1374130,1119744⟩, _, .b243_55, _, gate_mem, 5218522641848592+7213895789838336*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_67 (z : ℕ) : Shield (590977900551495394207378+816946343106356485029888*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_70[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_70 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_70[6]'(by decide)).gate.form = ⟨248284594,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨332425069060216159241650+459532317997325522829312*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_70, _, ticket_mem, 1467709493019916+2028908190892032*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 890627864208826728+1231171548132409344*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_68 (z : ℕ) : Shield (1621338547466379490066+2241279404955710521344*z) := by
  have gate_mem : (Row314FootRank.b2187_747[19]'(by decide)) ∈ Row314FootRank.b2187_747 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_747[19]'(by decide)).form = ⟨4748050,3538944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4617014848058557219762+6382393305518410039296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_747, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 2609261320924296+3606947894919168*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨13520818,10077696⟩, _, .b2187_747, _, gate_mem, 458141905457214+633318697598976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_69 (z : ℕ) : Shield (6485354189865514829458+8965117619822842085376*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_156[18]'(by decide)) ∈ Row314IndependentOwnOne.replace729_156 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_156[18]'(by decide)).gate.form = ⟨187736335282,154618822656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3648011731799352091570+5042878661150348673024*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_156, _, ticket_mem, 23593581098+32614907904*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 9773693983087254+13510798882111488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_70 (z : ℕ) : Shield (6303764272549282743076498+8714094326467802506985472*z) := by
  have gate_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3545867403308971542980530+4901678058638138910179328*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_172, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 187866815106549344+259700248434180096*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate_mem, 3166676850520272081+4377498837804122112*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_71 (z : ℕ) : Shield (69177111358565532854674+95627921278110315577344*z) := by
  have gate_mem : (Row314FootRank.b2187_2104[0]'(by decide)) ∈ Row314FootRank.b2187_2104 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_2104[0]'(by decide)).form = ⟨4740376978,2415919104⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_571[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_571 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_571[17]'(by decide)).gate.form = ⟨807880114,452984832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨288563428003659859378+398899581594900627456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_2104, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_571, _, ticket_mem, 637026689677+880602513408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨19773874,10077696⟩, _, .b2187_2104, _, gate_mem, 28633869091074+39582418599936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_72 (z : ℕ) : Shield (5603346020043806630734738+7745861623526935561764864*z) := by
  have gate_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨221616712706810711469490+306354878664883681886208*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 55664241513051654+76948221758275584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 197917303157516995+273593677362757632*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_73 (z : ℕ) : Shield (415062668151392971359250+573767527668661893464064*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_126[12]'(by decide)) ∈ Row314IndependentOwnOne.replace243_126 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_126[12]'(by decide)).gate.form = ⟨193536946,127401984⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨32832105586194170586034+45385907950353138057216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_126, _, ticket_mem, 257704821819682+356241767399424*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 87963245847785306+121597189939003392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_74 (z : ℕ) : Shield (1245188004454178942610322+1721302583005985680392192*z) := by
  have gate_mem : (Row314FootRank.b243_227[0]'(by decide)) ∈ Row314FootRank.b243_227 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_227[0]'(by decide)).form = ⟨54782866,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨49248158379291257007538+68078861925529707085824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_227, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_146, _, ticket_mem, 12369831447344808+17099604835172352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2166706,1119744⟩, _, .b243_227, _, gate_mem, 43981622923892653+60798594969501696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_75 (z : ℕ) : Shield (7471128026725075798668946+10327815498035914082353152*z) := by
  have gate_mem : (Row314FootRank.b729_535[15]'(by decide)) ∈ Row314FootRank.b729_535 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_535[15]'(by decide)).form = ⟨220935826,127401984⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_71[5]'(by decide)) ∈ Row314IndependentOwnOne.replace243_71 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_71[5]'(by decide)).gate.form = ⟨259647922,113246208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨196992633517165084535218+272315447702118828343296*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_535, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_71, _, ticket_mem, 1739507547282862+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5825458,3359232⟩, _, .b729_535, _, gate_mem, 58642163898523555+81064793292668928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_76 (z : ℕ) : Shield (9961504035633434398227346+13770420664047885443137536*z) := by
  have gate_mem : (Row314FootRank.b729_565[0]'(by decide)) ∈ Row314FootRank.b729_565 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_565[0]'(by decide)).form = ⟨804191122,452984832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_71[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_71 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_71[0]'(by decide)).gate.form = ⟨97367986,42467328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨73872237568936906700722+102118292888294560628736*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_565, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_71, _, ticket_mem, 1739507547282862+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5963698,3359232⟩, _, .b729_565, _, gate_mem, 21990811461946332+30399297484750848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_77 (z : ℕ) : Shield (29884512106900306298816146+41311261992143656329412608*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_158[7]'(by decide)) ∈ Row314IndependentOwnOne.replace243_158 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_158[7]'(by decide)).gate.form = ⟨236603314,143327232⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨16810038060131422293084082+23237584870580806685294592*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_158, _, ticket_mem, 117284327797047124+162129586585337856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 45037181874066096248+62257761248769736704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_78 (z : ℕ) : Shield (268960608962102648363814802+371801357929292906964713472*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets729_450[2]'(by decide)) ∈ Row314JointOwnOne.tickets729_450 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets729_450[2]'(by decide)).gate.form = ⟨695486386,429981696⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨63825613259561468312897458+88230205055486500383227904*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets729_450, _, ticket_mem, 148437977368137707+205195258022068224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 57000183309364880108+78794979080474198016*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_79 (z : ℕ) : Shield (245963062608232984762258+340010386766614455386112*z) := by
  have gate_mem : (Row314FootRank.b2187_1330[0]'(by decide)) ∈ Row314FootRank.b2187_1330 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_1330[0]'(by decide)).form = ⟨60708754,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_134[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_134 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_134[0]'(by decide)).gate.form = ⟨20838322,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨65664211172388371298226+90771815900706276114432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_1330, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_134, _, ticket_mem, 1739507547282864+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨16207282,10077696⟩, _, .b2187_1330, _, gate_mem, 6515795988724839+9007199254740992*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_80 (z : ℕ) : Shield (2213667563474096534100754+3060093480899530098475008*z) := by
  have gate_mem : (Row314FootRank.b729_434[0]'(by decide)) ∈ Row314FootRank.b729_434 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_434[0]'(by decide)).form = ⟨481860370,301989888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_40[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_40 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_40[0]'(by decide)).gate.form = ⟨79654834,75497472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨24624079189645635579826+34039430962764853542912*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_434, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_40, _, ticket_mem, 326157665115536+450868486864896*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5360050,3359232⟩, _, .b729_434, _, gate_mem, 7330270487315443+10133099161583616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_81 (z : ℕ) : Shield (59769024213800615303366290+82622523984287312658825216*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨33620076120262846108143538+46475169741161613370589184*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 1781255728417653300+2462343096264818688*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 90074363748132196576+124515522497539473408*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_82 (z : ℕ) : Shield (537921217924205439625890706+743602715858585813929426944*z) := by
  have gate_mem : (Row314FootRank.b729_218[0]'(by decide)) ∈ Row314FootRank.b729_218 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_218[0]'(by decide)).form = ⟨784763794,603979776⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[5]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[5]'(by decide)).gate.form = ⟨69683122,47775744⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2991825621541944621942706+4135790861975929705463808*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_218, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 62622271702183111+86566749478060032*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4364722,3359232⟩, _, .b729_218, _, gate_mem, 890627864208826487+1231171548132409344*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_83 (z : ℕ) : Shield (4427335126948191787755154+6120186961799060196950016*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_68[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_68 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_68[0]'(by decide)).gate.form = ⟨48334258,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2490376008908357880612274+3442605166011971360784384*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_68, _, ticket_mem, 65972434385838981+91197892454252544*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 6672175092454233861+9223372036854775808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_84 (z : ℕ) : Shield (39846016142533737915811858+55081682656191541772550144*z) := by
  have gate_mem : (Row314FootRank.b6561_3408[4]'(by decide)) ∈ Row314FootRank.b6561_3408 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b6561_3408[4]'(by decide)).form = ⟨1161496594,764411904⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1575941068137320689053106+2178523581616950626746368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of6561_3408, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 1187503818945102032+1641562064176545792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨45938098,30233088⟩, _, .b6561_3408, _, gate_mem, 52126367909798716+72057594037927936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_85 (z : ℕ) : Shield (358614145282803641334787474+495735143905723875952951296*z) := by
  have gate_mem : (Row314FootRank.b27_13[23]'(by decide)) ∈ Row314FootRank.b27_13 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_13[23]'(by decide)).form = ⟨14052754,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_621[17]'(by decide)) ∈ Row314IndependentOwnOne.replace729_621 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_621[17]'(by decide)).gate.form = ⟨1090069426,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4727823204411962068378546+6535570744850851880239104*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_13, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_621, _, ticket_mem, 12369831447344810+17099604835172352*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨185266,124416⟩, _, .b27_13, _, gate_mem, 38000122206243265080+52529986053649465344*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_86 (z : ℕ) : Shield (8854670253896383500145810+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b729_50[17]'(by decide)) ∈ Row314FootRank.b729_50 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_50[17]'(by decide)).form = ⟨7746901138,7247757312⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4104013198274271374770+5673238493794142257152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_50, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 1030819287278733+1424967069597696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3590578,3359232⟩, _, .b729_50, _, gate_mem, 1221711747885906+1688849860263936*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_87 (z : ℕ) : Shield (8854670253896386136713234+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b729_14[17]'(by decide)) ∈ Row314FootRank.b729_14 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_14[17]'(by decide)).form = ⟨10823698,10616832⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_214[6]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_214 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_214[6]'(by decide)).gate.form = ⟨5304951730,4831838208⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2801673010021903426069426+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_14, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_214, _, ticket_mem, 579835849094287+801543976648704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨3424690,3359232⟩, _, .b729_14, _, gate_mem, 834021886556779473+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_88 (z : ℕ) : Shield (8854670253896388234815122+12240373923598120393900032*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4980752017816718382083506+6885210332023942721568768*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 1251032829835169506+1729382256910270464*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 13344350184908474745+18446744073709551616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_89 (z : ℕ) : Shield (1967704500865863814507090+2720083094132915643088896*z) := by
  have gate_mem : (Row314FootRank.b729_328[0]'(by decide)) ∈ Row314FootRank.b729_328 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_328[0]'(by decide)).form = ⟨6842962,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_70[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_70 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_70[6]'(by decide)).gate.form = ⟨248284594,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010951875757490+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_328, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_70, _, ticket_mem, 6184915723672406+8549802417586176*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4871602,3359232⟩, _, .b729_328, _, gate_mem, 417010943278389784+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_90 (z : ℕ) : Shield (17709340507792775347848850+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_99[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_99 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_99[0]'(by decide)).gate.form = ⟨425199538,301989888⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9961504035633436133164978+13770420664047885443137536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_99, _, ticket_mem, 32986217192919505+45598946227126272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 26688700369816947800+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_91 (z : ℕ) : Shield (17709340507792776617592466+24480747847196240787800064*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_398[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_398 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_398[0]'(by decide)).gate.form = ⟨233460658,150994944⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨9961504035633436847395762+13770420664047885443137536*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_398, _, ticket_mem, 65972434385839016+91197892454252544*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 26688700369816949714+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_92 (z : ℕ) : Shield (159384064570134944975735698+220326730624766167090200576*z) := by
  have gate_mem : (Row314FootRank.b729_398[0]'(by decide)) ∈ Row314FootRank.b729_398 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_398[0]'(by decide)).form = ⟨7471156114,4831838208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_205[4]'(by decide)) ∈ Row314IndependentOwnOne.replace729_205 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_205[4]'(by decide)).gate.form = ⟨125378450866,97844723712⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨110808356353405356299698+153177439332441840943104*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_398, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_205, _, ticket_mem, 1132491892761+1565515579392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5194162,3359232⟩, _, .b729_398, _, gate_mem, 32986217192919498+45598946227126272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_93 (z : ℕ) : Shield (159384064570134944990709394+220326730624766167090200576*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_134[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_134 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_134[0]'(by decide)).gate.form = ⟨20838322,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨89653536320700906557274034+123933785976430968988237824*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_134, _, ticket_mem, 2375007637890203967+3283124128353091584*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 240198303328352480272+332041393326771929088*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_94 (z : ℕ) : Shield (478152193710404967527082898+660980191874298501270601728*z) := by
  have gate_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_166[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_166 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_166[0]'(by decide)).gate.form = ⟨143005618,84934656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨18911292817647852719577010+26142282979403407520956416*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_166, _, ticket_mem, 222656966052206682+307792887033102336*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 16888943202774788450+23346660468288651264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_95 (z : ℕ) : Shield (3935409001731725968436626+5440166188265831286177792*z) := by
  have gate_mem : (Row314FootRank.b27_13[23]'(by decide)) ∈ Row314FootRank.b27_13 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_13[23]'(by decide)).form = ⟨14052754,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨51882833518924121654194+71720940958582736683008*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_13, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 10995405730973162+15199648742375424*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨185266,124416⟩, _, .b27_13, _, gate_mem, 417010943278389608+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_96 (z : ℕ) : Shield (35418681015585533059877650+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b729_386[9]'(by decide)) ∈ Row314FootRank.b729_386 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_386[9]'(by decide)).form = ⟨64965394,42467328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2801673010021902517431730+3872930811763467780882432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_386, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 703705966782282451+972777519512027136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5138866,3359232⟩, _, .b729_386, _, gate_mem, 834021886556779202+1152921504606846976*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_97 (z : ℕ) : Shield (35418681015585552844564114+48961495694392481575600128*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨19923008071266873475067314+27540841328095770886275072*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 5004131319340678015+6917529027641081856*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 53377400739633898841+73786976294838206464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_98 (z : ℕ) : Shield (7870818003463454620597714+10880332376531662572355584*z) := by
  have gate_mem : (Row314FootRank.b729_494[0]'(by decide)) ∈ Row314FootRank.b729_494 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_494[0]'(by decide)).form = ⟨31669714,18874368⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_713[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_713 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1400836505010951762308530+1936465405881733890441216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_494, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_713, _, ticket_mem, 351852983391141351+486388759756013568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5636530,3359232⟩, _, .b729_494, _, gate_mem, 417010943278389750+576460752303423488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_99 (z : ℕ) : Shield (23612454010390362029655058+32640997129594987717066752*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_1542[10]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1542 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_1542[10]'(by decide)).gate.form = ⟨1544805298,905969664⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1867782006681268871486386+2581953874508978520588288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_1542, _, ticket_mem, 2061638574557467+2849934139195392*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 5004131319340676630+6917529027641081856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_100 (z : ℕ) : Shield (70837362031171076931659410+97922991388784963151200256*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_70[6]'(by decide)) ∈ Row314IndependentOwnOne.replace729_70 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_70[6]'(by decide)).gate.form = ⟨248284594,226492416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨39846016142533730774058418+55081682656191541772550144*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_70, _, ticket_mem, 175926491695570639+243194379878006784*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 106754801479267754344+147573952589676412928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_101 (z : ℕ) : Shield (70837362031171102350607378+97922991388784963151200256*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_168[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_168 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_168[0]'(by decide)).gate.form = ⟨31934386,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨5603346020043807900780466+7745861623526935561764864*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_168, _, ticket_mem, 296875954736275560+410390516044136448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 15012393958022033340+20752587082923245568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_102 (z : ℕ) : Shield (637536258280539654537573010+881306922499064668360802304*z) := by
  have gate_mem : (Row314FootRank.b243_201[0]'(by decide)) ∈ Row314FootRank.b243_201 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_201[0]'(by decide)).form = ⟨552039058,301989888⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_719[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_719 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_719[10]'(by decide)).gate.form = ⟨21596268466,10871635968⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨2363911602205980469553074+3267785372425425940119552*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_201, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_719, _, ticket_mem, 217438443410356+300578991243264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2046898,1119744⟩, _, .b243_201, _, gate_mem, 2111117900346847554+2918332558536081408*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_103 (z : ℕ) : Shield (637536258280539952934684050+881306922499064668360802304*z) := by
  have gate_mem : (Row314FootRank.b243_240[11]'(by decide)) ∈ Row314FootRank.b243_240 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_240[11]'(by decide)).form = ⟨3603039634,1811939328⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨393985267034330262662578+544630895404237656686592*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_240, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 296875954736275575+410390516044136448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2226610,1119744⟩, _, .b243_240, _, gate_mem, 351852983391141422+486388759756013568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_104 (z : ℕ) : Shield (141674724062342178460364818+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b243_23[0]'(by decide)) ∈ Row314FootRank.b243_23 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨67240152240525682355212210+92950339482323226741178368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_23, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets81_37, _, ticket_mem, 3562511456835306079+4924686192529637376*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1226674,1119744⟩, _, .b243_23, _, gate_mem, 60049575832088122244+83010348331692982272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_105 (z : ℕ) : Shield (141674724062342212434050962+195845982777569926302400512*z) := by
  have gate_mem : (Row314FootRank.b2187_20[12]'(by decide)) ∈ Row314FootRank.b2187_20 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_20[12]'(by decide)).form = ⟨5357458,5308416⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_225[15]'(by decide)) ∈ Row314IndependentOwnOne.replace729_225 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_225[15]'(by decide)).gate.form = ⟨882451378,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨268960608962102793917768626+371801357929292906964713472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_20, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_225, _, ticket_mem, 703705966782282849+972777519512027136*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨10170802,10077696⟩, _, .b2187_20, _, gate_mem, 26688700369816949619+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_106 (z : ℕ) : Shield (425024172187026517133789842+587537948332709778907201536*z) := by
  have gate_mem : (Row314FootRank.b729_396[9]'(by decide)) ∈ Row314FootRank.b729_396 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_396[9]'(by decide)).form = ⟨7457901202,4831838208⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_162[20]'(by decide)) ∈ Row314IndependentOwnOne.replace729_162 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_162[20]'(by decide)).gate.form = ⟨207651250,169869312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨295488950275747614851506+408473171553178242514944*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_396, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_162, _, ticket_mem, 1739507547282863+2404631929946112*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨5184946,3359232⟩, _, .b729_396, _, gate_mem, 87963245847785330+121597189939003392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_107 (z : ℕ) : Shield (283349448124684381661120146+391691965555139852604801024*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_1[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_1 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_1[0]'(by decide)).gate.form = ⟨453695410,452984832⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨159384064570134964684380082+220326730624766167090200576*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_1, _, ticket_mem, 351852983391141371+486388759756013568*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 427019205917071128804+590295810358705651712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_108 (z : ℕ) : Shield (850048344374053076341466770+1175075896665419557814403072*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨478152193710404855442075058+660980191874298501270601728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 120099151664176245277+166020696663385964544*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 1281057617751213282969+1770887431076116955136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_109 (z : ℕ) : Shield (62966544027707616126791698+87042659012253300578844672*z) := by
  have gate_mem : (Row314FootRank.b243_23[0]'(by decide)) ∈ Row314FootRank.b243_23 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_47[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_47 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_47[0]'(by decide)).gate.form = ⟨1442304946,1207959552⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨29884512106900294372676530+41311261992143656329412608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_23, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_47, _, ticket_mem, 24739662894689617+34199209670344704*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1226674,1119744⟩, _, .b243_23, _, gate_mem, 26688700369816935274+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_110 (z : ℕ) : Shield (62966544027707622159394066+87042659012253300578844672*z) := by
  have gate_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_40[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_40 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_40[0]'(by decide)).gate.form = ⟨79654834,75497472⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨59769024213800594471612338+82622523984287312658825216*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_40, _, ticket_mem, 791669212630067857+1094374709451030528*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 53377400739633875663+73786976294838206464*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_111 (z : ℕ) : Shield (188899632083122851354338962+261127977036759901736534016*z) := by
  have gate_mem : (Row314FootRank.b2187_1289[0]'(by decide)) ∈ Row314FootRank.b2187_1289 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_1289[0]'(by decide)).form = ⟨1920034450,1207959552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_676[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_676 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_676[0]'(by decide)).gate.form = ⟨4656670642,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1575941068137320235870130+2178523581616950626746368*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_1289, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_676, _, ticket_mem, 652315330231072+901736973729792*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨16018354,10077696⟩, _, .b2187_1289, _, gate_mem, 156379103729396106+216172782113783808*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_112 (z : ℕ) : Shield (188899632083122904277812242+261127977036759901736534016*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14942256053450151607912882+20655630996071828164706304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 1583338425260136031+2188749418902061056*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 40033050554725414757+55340232221128654848*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_113 (z : ℕ) : Shield (566698896249368771726780050+783383931110279705209602048*z) := by
  have gate_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨318768129140269934096313778+440653461249532334180401152*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_73, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_335, _, ticket_mem, 80066101109450837837+110680464442257309696*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_mem, 854038411834142270275+1180591620717411303424*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_114 (z : ℕ) : Shield (566698896249368848779445138+783383931110279705209602048*z) := by
  have gate_mem : (Row314FootRank.b729_663[0]'(by decide)) ∈ Row314FootRank.b729_663 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_663[0]'(by decide)).form = ⟨72090514,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_130[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_130 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_130[0]'(by decide)).gate.form = ⟨3709800370,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨50430114180394273774440370+69712754611742420055883776*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of729_663, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_130, _, ticket_mem, 20874090567394375+28855583159353344*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨6415282,3359232⟩, _, .b729_663, _, gate_mem, 15012393958022034134+20752587082923245568*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_115 (z : ℕ) : Shield (125933088055415270190720274+174085318024506601157689344*z) := by
  have gate_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_31[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_31 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_31[0]'(by decide)).gate.form = ⟨95819698,84934656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨119538048427601213501347762+165245047968574625317650432*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_22, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_31, _, ticket_mem, 1407411933564565369+1945555039024054272*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mem, 106754801479267773259+147573952589676412928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_116 (z : ℕ) : Shield (377799264166245854444880274+522255954073519803473068032*z) := by
  have gate_mem : (Row314FootRank.b27_9[0]'(by decide)) ∈ Row314FootRank.b27_9 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_9[0]'(by decide)).form = ⟨202473874,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_190[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_190 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_190[0]'(by decide)).gate.form = ⟨761514418,603979776⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨311297001113544862976434+430325645751496420098048*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_9, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_190, _, ticket_mem, 515409643639366+712483534798848*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨166834,124416⟩, _, .b27_9, _, gate_mem, 2502065659670338725+3458764513820540928*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_117 (z : ℕ) : Shield (755598528332491623246326674+1044511908147039606946136064*z) := by
  have gate_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_228[16]'(by decide)) ∈ Row314IndependentOwnOne.replace729_228 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_228[16]'(by decide)).gate.form = ⟨2676364210,2038431744⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨29884512106900303458472882+41311261992143656329412608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_65, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_228, _, ticket_mem, 14660540974630888+20266198323167232*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate_mem, 26688700369816943388+36893488147419103232*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_118 (z : ℕ) : Shield (503732352221661060733825810+696341272098026404630757376*z) := by
  have gate_mem : (Row314FootRank.b243_224[5]'(by decide)) ∈ Row314FootRank.b243_224 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_224[5]'(by decide)).form = ⟨72577810,37748736⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_148[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_148 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_148[0]'(by decide)).gate.form = ⟨60762034,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨14942256053450151093544882+20655630996071828164706304*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_224, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_148, _, ticket_mem, 395834606315033993+547187354725515264*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2152882,1119744⟩, _, .b243_224, _, gate_mem, 13344350184908471125+18446744073709551616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_119 (z : ℕ) : Shield (525313689379108260317650+726174527205650208915456*z) := by
  have gate_mem : (Row314FootRank.b243_157[0]'(by decide)) ∈ Row314FootRank.b243_157 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_157[0]'(by decide)).form = ⟨248678866,150994944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_103[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_103 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_103[0]'(by decide)).gate.form = ⟨3441365938,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3895606278049417335730+5385144351531158470656*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_157, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_103, _, ticket_mem, 1612473808248+2229025112064*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1844146,1119744⟩, _, .b243_157, _, gate_mem, 3479015094565736+4809263859892224*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_120 (z : ℕ) : Shield (53128021523378457849579154+73442243541588722363400192*z) := by
  have gate_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace2187_870[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_870 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace2187_870[0]'(by decide)).gate.form = ⟨13508564914,9663676416⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨29884512106900382540388274+41311261992143656329412608*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace2187_870, _, ticket_mem, 3092457861836210+4274901208793088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 80066101109451042041+110680464442257309696*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_121 (z : ℕ) : Shield (850048344374055413942150866+1175075896665419557814403072*z) := by
  have gate_mem : (Row314FootRank.b243_184[12]'(by decide)) ∈ Row314FootRank.b243_184 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_184[12]'(by decide)).form = ⟨9332434,5308416⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨179307072641402313878422450+247867571952861937976475648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_184, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_129, _, ticket_mem, 38000122206243369605+52529986053649465344*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1968562,1119744⟩, _, .b243_184, _, gate_mem, 160132202218902100727+221360928884514619392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_122 (z : ℕ) : Shield (755598528332493526985625298+1044511908147039606946136064*z) := by
  have gate_mem : (Row314FootRank.b27_9[23]'(by decide)) ∈ Row314FootRank.b27_9 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b27_9[23]'(by decide)).form = ⟨3239595730,2415919104⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_639[7]'(by decide)) ∈ Row314IndependentOwnOne.replace729_639 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_639[7]'(by decide)).gate.form = ⟨717300658,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨38912125139193201501106+53790705718937052512256*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of27_9, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_639, _, ticket_mem, 101809312323824+140737488355328*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨166834,124416⟩, _, .b27_9, _, gate_mem, 312758207458793092+432345564227567616*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_123 (z : ℕ) : Shield (755598528332493618255237010+1044511908147039606946136064*z) := by
  have gate_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[31]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938,18874368⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨179307072641402294175803314+247867571952861937976475648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_27, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 9500030551560841357+13132496513412366336*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mem, 160132202218902083132+221360928884514619392*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_124 (z : ℕ) : Shield (342001099856183010706+472769874482845188096*z) := by
  have gate_mem : (Row314FootRank.b2187_1403[0]'(by decide)) ∈ Row314FootRank.b2187_1403 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_1403[0]'(by decide)).form = ⟨104572306,63700992⟩ := by
    decide +kernel
  have ticket_mem : (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
    List.getElem_mem _
  have ticket_form : (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨54105642750685202866+74793671549043867648*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_1403, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .btickets243_229, _, ticket_mem, 5733240207107+7925422620672*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨16543666,10077696⟩, _, .b2187_1403, _, gate_mem, 5368850454575+7421703487488*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_125 (z : ℕ) : Shield (1824005865899663115922+2521439330575174336512*z) := by
  have gate_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_134[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_134 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_134[0]'(by decide)).gate.form = ⟨20838322,37748736⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨1026003299568560502706+1418309623448535564288*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_19, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_134, _, ticket_mem, 27179805426294+37572373905408*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_mem, 2748851432743270+3799912185593856*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_126 (z : ℕ) : Shield (10944035195397957633682+15128635983451046019072*z) := by
  have gate_mem : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_296[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_296 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_296[0]'(by decide)).gate.form = ⟨1472137138,3623878656⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨6156019797411351168946+8509857740691213385728*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_217, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_296, _, ticket_mem, 1698737839143+2348273369088*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mem, 5497702865486530+7599824371187712*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_127 (z : ℕ) : Shield (43776140781591874339858+60514543933804184076288*z) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_81[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_81 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_81[0]'(by decide)).gate.form = ⟨2416989106,1811939328⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨3462761136043888497586+4786794979138807529472*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_81, _, ticket_mem, 1911080069035+2641807540224*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 9277373585508530+12824703626379264*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
