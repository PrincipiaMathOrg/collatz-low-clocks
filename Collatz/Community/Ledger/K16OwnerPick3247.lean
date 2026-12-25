import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.K16aOwnerMerge

/-! # k16 owner pick is node 3247 on both Foot lines

Part lean-eb13168db166. Owner node first line `305561767 + 4076863488 * s`
(t = 306 + 4096 * s), second line `9733308583 + 32614907904 * u`
(t = 9778 + 32768 * u). `Row314CompFiveLocate.pick (h / 8)` selects node
3247 with parameter `471545 + 6291456 * s` resp. `15020537 + 50331648 * u`.
Locate path: three (r=0) -> prior/take44 -> three (r=1) -> three (r=2)
-> three (r=2) -> leaf 3247; residues constant along each progression.
Parameter formula follows from `pick_spec` and node 3247's header form.
Terminal conclusion (3247 terminals miss buyer line) NOT proved here. -/

namespace CollatzConjecture.K16OwnerPick3247

open Row314CompFiveLocate (pick pick_spec)
open ThreeHeightSixGateCertificates (value)
open private tree46 prior46 tree44 prior44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices46 choices44 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
open private parameter from Collatz.Community.Ledger.Row314EnvelopeLocate
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

theorem header3247 :
    Row314CompFiveData.header 3247 =
      some ⟨⟨174898, 186624⟩, 22283256476504596343729088608⟩ := rfl

private theorem pick_index_of_path {p q : ℕ} (hp : p % 3 = 2) (hq : q % 3 = 0) (s : ℕ) :
    (pick (81 * (p + q * s) + 75)).map (·.index) = some 3247 := by
  have e0 : (81 * (p + q * s) + 75) % 3 = 0 := by omega
  have d0 : (81 * (p + q * s) + 75) / 3 = 27 * (p + q * s) + 25 := by omega
  have e1 : (27 * (p + q * s) + 25) % 3 = 1 := by omega
  have d1 : (27 * (p + q * s) + 25) / 3 = 9 * (p + q * s) + 8 := by omega
  have e2 : (9 * (p + q * s) + 8) % 3 = 2 := by omega
  have d2 : (9 * (p + q * s) + 8) / 3 = 3 * (p + q * s) + 2 := by omega
  have e3 : (3 * (p + q * s) + 2) % 3 = 2 := by omega
  unfold pick Row314CompFiveLocate.take46 Row314EnvelopeLocate.locate
    tree46 prior46 choices46
  dsimp only
  rw [if_pos e0, d0]
  show (Row314CompFiveLocate.take44 (parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (27 * (p + q * s) + 25))).map (·.index) = some 3247
  have hpar : parameter Row314CompFiveSelector.root44
      (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (27 * (p + q * s) + 25)
      = 27 * (p + q * s) + 25 := by
    unfold parameter offset stride Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root44
      Row314CompFiveSelector.root46
    norm_num
  rw [hpar]
  unfold Row314CompFiveLocate.take44 Row314EnvelopeLocate.locate
    tree44 prior44 choices44
  dsimp only
  rw [if_neg (by omega : ¬ (27 * (p + q * s) + 25) % 3 = 0), if_pos e1, d1]
  unfold Row314EnvelopeLocate.locate
  try dsimp only
  rw [if_neg (by omega : ¬ (9 * (p + q * s) + 8) % 3 = 0),
    if_neg (by omega : ¬ (9 * (p + q * s) + 8) % 3 = 1), d2]
  unfold Row314EnvelopeLocate.locate
  try dsimp only
  rw [if_neg (by omega : ¬ (3 * (p + q * s) + 2) % 3 = 0),
    if_neg (by omega : ¬ (3 * (p + q * s) + 2) % 3 = 1)]
  simp only [Row314EnvelopeLocate.locate, header3247, Option.map_some]

theorem pick_owner_index (s : ℕ) :
    (pick ((305561767 + 4076863488 * s) / 8)).map (·.index) = some 3247 := by
  have h : (305561767 + 4076863488 * s) / 8 = 81 * (471545 + 6291456 * s) + 75 := by omega
  rw [h]
  exact pick_index_of_path (by norm_num) (by norm_num) s

theorem pick_owner_index_second (u : ℕ) :
    (pick ((9733308583 + 32614907904 * u) / 8)).map (·.index) = some 3247 := by
  have h : (9733308583 + 32614907904 * u) / 8 = 81 * (15020537 + 50331648 * u) + 75 := by omega
  rw [h]
  exact pick_index_of_path (by norm_num) (by norm_num) u

private theorem parameter_of_index {t pa pb s : ℕ}
    (hindex : (pick t).map (·.index) = some 3247)
    (hvalue : value ⟨2098, 2304⟩ t = 174898 + 186624 * pa + (186624 * pb) * s) :
    ∃ z, pick t = some z ∧ z.index = 3247 ∧ z.parameter = pa + pb * s := by
  obtain ⟨z, hpick, hheader, hval, _⟩ := pick_spec t
  have hz : z.index = 3247 := by rw [hpick] at hindex; simpa using hindex
  rw [hz, header3247] at hheader
  have hclaim : z.claim = ⟨⟨174898, 186624⟩, 22283256476504596343729088608⟩ :=
    Option.some.inj hheader.symm
  refine ⟨z, hpick, hz, ?_⟩
  rw [hclaim] at hval
  simp only [value] at hval hvalue
  have hmul : (186624 * pb) * s = 186624 * (pb * s) := by ring
  rw [hmul] at hvalue
  have heq : 186624 * z.parameter = 186624 * (pa + pb * s) := by omega
  exact Nat.mul_left_cancel (by norm_num) heq

theorem pick_owner_parameter (s : ℕ) :
    ∃ z, pick ((305561767 + 4076863488 * s) / 8) = some z ∧
      z.index = 3247 ∧ z.parameter = 471545 + 6291456 * s := by
  have h : (305561767 + 4076863488 * s) / 8 = 81 * (471545 + 6291456 * s) + 75 := by omega
  rw [h]
  exact parameter_of_index (pick_index_of_path (by norm_num) (by norm_num) s)
    (by simp only [value]; ring)

theorem pick_owner_parameter_second (u : ℕ) :
    ∃ z, pick ((9733308583 + 32614907904 * u) / 8) = some z ∧
      z.index = 3247 ∧ z.parameter = 15020537 + 50331648 * u := by
  have h : (9733308583 + 32614907904 * u) / 8 = 81 * (15020537 + 50331648 * u) + 75 := by omega
  rw [h]
  exact parameter_of_index (pick_index_of_path (by norm_num) (by norm_num) u)
    (by simp only [value]; ring)

#print axioms pick_owner_index
#print axioms pick_owner_index_second
#print axioms pick_owner_parameter
#print axioms pick_owner_parameter_second

end CollatzConjecture.K16OwnerPick3247
