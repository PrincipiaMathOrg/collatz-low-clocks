import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! Shield certificates for base rows 512..514 of the 515-row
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

theorem shield_512 (z : ℕ) : Shield (1037759826084465538631314+1290976937254489260294144*z) := by
  have gate_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_270[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_270 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_270[10]'(by decide)).gate.form = ⟨523838386,382205952⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨583739902172511865480114+726174527205650208915456*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of81_37, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_270, _, ticket_mem, 1527291501134214+1899956092796928*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_mem, 1563946497161436538+1945555039024054272*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_513 (z : ℕ) : Shield (9339838434760188368980882+11618792435290403342647296*z) := by
  have gate_mem : (Row314FootRank.b243_77[0]'(by decide)) ∈ Row314FootRank.b243_77 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_77[0]'(by decide)).form = ⟨447679378,339738624⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_65 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074,3981312⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨30783158903628550532530+38294359833110460235776*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of243_77, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 7731913224491963+9618527719784448*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1475506,1119744⟩, _, .b243_77, _, gate_mem, 27491247020415871+34199209670344704*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

theorem shield_514 (z : ℕ) : Shield (24322495923854657478802+30257271966902092038144*z) := by
  have gate_mem : (Row314FootRank.b2187_21[8]'(by decide)) ∈ Row314FootRank.b2187_21 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_21[8]'(by decide)).form = ⟨57172114,56623104⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_580[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_580 :=
    List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_580[10]'(by decide)).gate.form = ⟨4338520498,2415919104⟩ := by
    decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨4328881720822764966322+5385144351531158470656*z, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by omega, _, .of2187_21, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_580, _, ticket_mem, 1791815675306+2229025112064*z, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨10175410,10077696⟩, _, .b2187_21, _, gate_mem, 429550734693997+534362651099136*z, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value; ring

end CollatzConjecture.Row314CrownShield515
