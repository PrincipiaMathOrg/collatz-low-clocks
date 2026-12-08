import Collatz.Ledger.TriplingTwoOddPositivePair

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 700

/-- Exact positive reference clocks and a precision at which both parities fit. -/
structure TriplingTwoOddG5PositiveRow where
  lowerClock : ℕ
  lowerOdds : ℕ
  upperClock : ℕ
  upperOdds : ℕ
  precision : ℕ

private def twoOddG5RowsDepthTwo : List TriplingTwoOddG5PositiveRow :=
  [⟨4, 1, 7, 2, 103⟩,
   ⟨11, 4, 52, 28, 138⟩,
   ⟨13, 5, 73, 40, 153⟩,
   ⟨67, 39, 54, 27, 136⟩,
   ⟨9, 2, 104, 57, 170⟩,
   ⟨23, 11, 37, 14, 99⟩,
   ⟨7, 2, 37, 14, 103⟩,
   ⟨66, 38, 53, 22, 113⟩,
   ⟨15, 6, 132, 71, 180⟩,
   ⟨71, 41, 131, 69, 171⟩,
   ⟨14, 5, 147, 78, 183⟩,
   ⟨68, 39, 71, 29, 101⟩,
   ⟨6, 1, 71, 29, 103⟩,
   ⟨11, 5, 71, 29, 107⟩,
   ⟨12, 4, 164, 85, 182⟩,
   ⟨12, 5, 164, 85, 184⟩,
   ⟨4, 1, 164, 85, 188⟩,
   ⟨11, 4, 152, 75, 163⟩,
   ⟨13, 5, 157, 77, 168⟩,
   ⟨67, 39, 154, 74, 165⟩,
   ⟨9, 2, 169, 82, 180⟩,
   ⟨23, 11, 140, 63, 151⟩,
   ⟨7, 2, 140, 63, 151⟩,
   ⟨66, 38, 294, 158, 305⟩,
   ⟨15, 6, 140, 60, 151⟩,
   ⟨71, 41, 210, 103, 221⟩,
   ⟨14, 5, 334, 180, 345⟩,
   ⟨68, 39, 212, 102, 223⟩,
   ⟨6, 1, 212, 102, 223⟩,
   ⟨11, 5, 212, 102, 223⟩,
   ⟨12, 4, 275, 139, 286⟩,
   ⟨12, 5, 275, 139, 286⟩,
   ⟨4, 1, 275, 139, 286⟩,
   ⟨11, 4, 377, 201, 388⟩,
   ⟨13, 5, 287, 143, 298⟩,
   ⟨67, 39, 192, 82, 203⟩,
   ⟨9, 2, 329, 167, 340⟩,
   ⟨23, 11, 373, 194, 384⟩,
   ⟨7, 2, 373, 194, 384⟩,
   ⟨66, 38, 294, 142, 305⟩,
   ⟨15, 6, 468, 251, 479⟩]

private def twoOddG5RowsDepthThree : List TriplingTwoOddG5PositiveRow :=
  [⟨17, 7, 69, 39, 149⟩,
   ⟨22, 10, 74, 41, 154⟩,
   ⟨69, 40, 83, 46, 159⟩,
   ⟨10, 3, 48, 23, 120⟩,
   ⟨18, 8, 97, 53, 165⟩,
   ⟨10, 4, 97, 53, 169⟩,
   ⟨16, 7, 95, 50, 155⟩,
   ⟨17, 7, 58, 25, 108⟩,
   ⟨9, 3, 58, 25, 112⟩,
   ⟨70, 41, 84, 40, 130⟩,
   ⟨13, 6, 84, 40, 132⟩,
   ⟨5, 2, 84, 40, 136⟩,
   ⟨0, 0, 84, 40, 138⟩,
   ⟨20, 9, 137, 69, 161⟩,
   ⟨22, 10, 196, 105, 212⟩,
   ⟨14, 6, 196, 105, 216⟩,
   ⟨17, 7, 218, 117, 229⟩,
   ⟨22, 10, 177, 90, 188⟩,
   ⟨69, 40, 194, 100, 205⟩,
   ⟨10, 3, 246, 132, 257⟩,
   ⟨18, 8, 200, 102, 211⟩,
   ⟨10, 4, 200, 102, 211⟩,
   ⟨16, 7, 190, 94, 201⟩,
   ⟨17, 7, 329, 180, 340⟩,
   ⟨9, 3, 329, 180, 340⟩,
   ⟨70, 41, 252, 130, 263⟩,
   ⟨13, 6, 252, 130, 263⟩,
   ⟨5, 2, 252, 130, 263⟩,
   ⟨0, 0, 252, 130, 263⟩,
   ⟨20, 9, 202, 94, 213⟩,
   ⟨22, 10, 288, 147, 299⟩,
   ⟨14, 6, 288, 147, 299⟩,
   ⟨17, 7, 248, 120, 259⟩,
   ⟨22, 10, 204, 91, 215⟩,
   ⟨69, 40, 308, 156, 319⟩,
   ⟨10, 3, 319, 162, 330⟩,
   ⟨18, 8, 322, 163, 333⟩,
   ⟨10, 4, 322, 163, 333⟩,
   ⟨16, 7, 393, 206, 404⟩,
   ⟨17, 7, 253, 116, 264⟩,
   ⟨9, 3, 253, 116, 264⟩]

/-- The positive profile at upper phase D and initial depth g.
The references themselves are recovered by exact congruence at total depth five. -/
def triplingTwoOddG5PositiveRow (D g : ℕ) : Option TriplingTwoOddG5PositiveRow :=
  if D < 2 then none
  else if g = 2 then (twoOddG5RowsDepthTwo[D - 2]?)
  else if g = 3 then (twoOddG5RowsDepthThree[D - 2]?)
  else none

private abbrev twoOddG5RowBudget (D : ℕ) (p : TriplingTwoOddG5PositiveRow) (s : ℕ) : Prop :=
  let left := (s - p.lowerClock) / 2 - 2 + p.lowerOdds
  let right := (s - 5 - p.upperClock) / 2 - 2 + (D + 2 + p.upperOdds)
  1048576 * 25 * 3 ^ (max left right) < 2 ^ (D - 3 + s)

private abbrev twoOddG5Valid (D g : ℕ) (p : TriplingTwoOddG5PositiveRow) : Prop :=
  let r := triplingTwoOddPositiveReference D g 5
  let R := triplingTwoOddPositiveEndpoint D g 5
  shortcutStep^[p.lowerClock] r = 1 ∧ shortcutSlope p.lowerClock r = 3 ^ p.lowerOdds ∧
    shortcutStep^[p.upperClock] R = 1 ∧ shortcutSlope p.upperClock R = 3 ^ p.upperOdds ∧
    p.lowerClock + 6 ≤ p.precision ∧ 5 + p.upperClock + 6 ≤ p.precision ∧
    twoOddG5RowBudget D p p.precision ∧ twoOddG5RowBudget D p (p.precision + 1)

private def twoOddG5Certified (D g : ℕ) : Prop :=
  match triplingTwoOddG5PositiveRow D g with
  | some p => twoOddG5Valid D g p
  | none => False

private instance (D g : ℕ) : Decidable (twoOddG5Certified D g) := by
  unfold twoOddG5Certified
  split <;> infer_instance

private theorem twoOddG5DepthTwo_certified : ∀ D : Fin 43, 2 ≤ D.val → twoOddG5Certified D 2 := by
  decide

private theorem twoOddG5DepthThree_certified : ∀ D : Fin 43, 2 ≤ D.val → twoOddG5Certified D 3 := by
  decide

private theorem twoOddG5Rows_valid {D g : ℕ} (hD : 2 ≤ D) (hD' : D ≤ 42) (hg : g = 2 ∨ g = 3) :
    twoOddG5Certified D g := by
  let i : Fin 43 := ⟨D, by omega⟩
  rcases hg with rfl | rfl
  · exact twoOddG5DepthTwo_certified i hD
  · exact twoOddG5DepthThree_certified i hD

/-- At total depth five, a whole positive neighborhood at the canonical
reference is available for every admissible shallow phase and initial depth. -/
def TriplingTwoOddG5PositiveCovered (b : ℕ) : Prop :=
  ∃ d D u g : ℕ, ∃ p : TriplingTwoOddG5PositiveRow,
    d ≤ 39 ∧ (D = d + 2 ∨ D = d + 3) ∧ (g = 2 ∨ g = 3) ∧ b = 2 ^ d * u ∧
    triplingTwoOddG5PositiveRow D g = some p ∧ u % 2 ^ p.precision = triplingTwoOddPositiveReference D g 5

theorem triplingAgreement_of_twoOddG5PositiveCovered {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingTwoOddG5PositiveCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, data, hsmall, hphase, hg, rfl, hfind, hmod⟩ := h
  have hvalid := twoOddG5Rows_valid (show 2 ≤ D by omega) (show D ≤ 42 by omega) hg
  unfold twoOddG5Certified at hvalid
  rw [hfind] at hvalid
  obtain ⟨hL, hLo, hR, hRo, hcl, hcr, h0, h1⟩ := hvalid
  have hgmin : 2 ≤ g := by omega
  have hgmax : g + 2 ≤ 5 := by omega
  let p := TriplingTwoOddPositivePair.ofClocks hgmin hgmax
    data.lowerClock data.lowerOdds data.upperClock data.upperOdds hL hLo hR hRo
  have hD : D - 3 ≤ d := by omega
  have hbudget (s : ℕ) (hs : twoOddG5RowBudget D data s) : p.Budget d s :=
    hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  exact triplingAgreement_of_twoOddPositivePairNearReference hp hW (S := data.precision) p hgmin hgmax
    hphase ⟨hcl, hcr⟩ (hbudget _ h0) (hbudget _ h1) hmod hbelow

#print axioms triplingAgreement_of_twoOddG5PositiveCovered

end CollatzConjecture

