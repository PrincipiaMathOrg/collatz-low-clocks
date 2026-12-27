/- Catalogue Family certificates, following n-99b185836b.
   Four ternary catalogue cells (27, 30, 31, 32) are proved outright:
   landed no-Used-endpoint graph closure gives not-Mark, and landed
   Foot/T22-Shield exclusions give not-Shield; hence not-Stalled, and
   Row314BoardGuardScreen.outside gives Required for every cofactor.
   The other eleven catalogue cells are reduced to explicit not-Mark /
   not-Stalled hypotheses, with landed not-Shield where available
   (25 via T12, 24/26/29/33 via Foot).  No census, no callback
   discharged.  Attribution: kolpakovalexander board/catalogue,
   anton guard screen/ranks, kelvinleung transports, mali accounting. -/
import Collatz.Community.Ledger.Row314BoardGuardScreen
import Collatz.Community.Ledger.Row314BoardT12Shield
import Collatz.Community.Ledger.Row314BoardT22Shield
import Collatz.Community.Ledger.Row314BoardTernaryFoot
import Collatz.Community.Ledger.Row314BoardTernaryGraphClosed

namespace CollatzConjecture.Row314CatalogueFamilyCertificates

open Row314BoardChargePartition (cell)
open Row314BoardOriginalRemaining (Catalogued Family Required)
open Row314BoardGuardScreen (MayOwe)
open Row314CommonRank (parent)
open Row314FloorSourceJointFrontier (Stalled)
open Row314NestedSiblingRule (Mark)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeHeightSixGateCertificates (Form value)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- A catalogue cell whose buyers are neither Marked nor Shielded is
    not Stalled, hence Required for every cofactor. -/
theorem family_of_not_mark_not_shield {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {i : Fin 34} {f : Form}
    (addr : ∀ j, parent (2 * ((cell i.castSucc).residue +
      (cell i.castSucc).stride * j)) = value f j)
    (nomark : ∀ j, ¬ Mark Extra (value f j))
    (noshield : ∀ j, ¬ Shield (value f j)) :
    Family P i := by
  intro j
  apply Row314BoardGuardScreen.outside inv
  rintro ⟨_own, stalled⟩
  rw [addr j] at stalled
  rcases stalled with ⟨notmark, shield⟩ | ⟨mark, _⟩
  · exact noshield j shield
  · exact nomark j mark

/-- Mark implies a Used endpoint at the buyer, via the terminal field. -/
theorem not_mark_of_no_endpoint {f : Form}
    (mem : f ∈ Row314BoardTernaryPrimitives.buyers) (j : ℕ) :
    ¬ Mark Extra (value f j) := by
  rintro ⟨_own, _h, _guard, _res, _five, ⟨z, _picked, used, _cap⟩, _old⟩
  exact Row314BoardTernaryGraphClosed.no_endpoint used mem j rfl

/-- Shield implies Foot, so the landed Foot exclusion gives not-Shield. -/
theorem not_shield_of_foot_outside {f : Form}
    (mem : f ∈ Row314BoardTernaryFoot.buyers) (j : ℕ) :
    ¬ Shield (value f j) := by
  intro shield
  exact Row314BoardTernaryFoot.outside mem j
    (Row314RebookedFootprints.shield_foot
      (Row314CarrySixShield.subset shield))

/-- Cell 27 (T2.2): not-Mark by graph closure, not-Shield by T22. -/
theorem family27 {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Family P ⟨27, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨33121660690, 86973087744⟩)
  · intro j
    change 82 + 288 * (2 * (57502883 + 150994944 * j)) =
      33121660690 + 86973087744 * j
    ring
  · intro j
    apply not_mark_of_no_endpoint _ j
    decide
  · intro j
    exact Row314BoardT22Shield.outside j

/-- Cell 30: not-Mark by graph closure, not-Shield by Foot exclusion. -/
theorem family30 {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Family P ⟨30, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨670924304146, 782757789696⟩)
  · intro j
    change 82 + 288 * (2 * (1164799139 + 1358954496 * j)) =
      670924304146 + 782757789696 * j
    ring
  · intro j
    apply not_mark_of_no_endpoint _ j
    decide
  · intro j
    apply not_shield_of_foot_outside _ j
    decide

/-- Cell 31: not-Mark by graph closure, not-Shield by Foot exclusion. -/
theorem family31 {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Family P ⟨31, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨149085777682, 782757789696⟩)
  · intro j
    change 82 + 288 * (2 * (258829475 + 1358954496 * j)) =
      149085777682 + 782757789696 * j
    ring
  · intro j
    apply not_mark_of_no_endpoint _ j
    decide
  · intro j
    apply not_shield_of_foot_outside _ j
    decide

/-- Cell 32: not-Mark by graph closure, not-Shield by Foot exclusion. -/
theorem family32 {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Family P ⟨32, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨1975520620306, 2348273369088⟩)
  · intro j
    change 82 + 288 * (2 * (3429723299 + 4076863488 * j)) =
      1975520620306 + 2348273369088 * j
    ring
  · intro j
    apply not_mark_of_no_endpoint _ j
    decide
  · intro j
    apply not_shield_of_foot_outside _ j
    decide

/-- Cell 25 (T1.2): landed not-Shield; Family follows from not-Mark. -/
theorem family25_of_not_mark {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra
      (value ⟨23457984274, 28991029248⟩ j)) :
    Family P ⟨25, by decide⟩ := by
  refine family_of_not_mark_not_shield inv
    (f := ⟨23457984274, 28991029248⟩) ?_ nomark ?_
  · intro j
    change 82 + 288 * (2 * (40725667 + 50331648 * j)) =
      23457984274 + 28991029248 * j
    ring
  · intro j
    exact Row314BoardT12Shield.outside j

/-- Cells 24, 26, 29, 33: landed Foot exclusion gives not-Shield;
    Family follows from not-Mark at the buyer form. -/
theorem family24_of_not_mark {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra
      (value ⟨13794307858, 28991029248⟩ j)) :
    Family P ⟨24, by decide⟩ := by
  refine family_of_not_mark_not_shield inv
    (f := ⟨13794307858, 28991029248⟩) ?_ nomark ?_
  · intro j
    change 82 + 288 * (2 * (23948451 + 50331648 * j)) =
      13794307858 + 28991029248 * j
    ring
  · intro j
    apply not_shield_of_foot_outside _ j
    decide

theorem family26_of_not_mark {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra
      (value ⟨4130631442, 86973087744⟩ j)) :
    Family P ⟨26, by decide⟩ := by
  refine family_of_not_mark_not_shield inv
    (f := ⟨4130631442, 86973087744⟩) ?_ nomark ?_
  · intro j
    change 82 + 288 * (2 * (7171235 + 150994944 * j)) =
      4130631442 + 86973087744 * j
    ring
  · intro j
    apply not_shield_of_foot_outside _ j
    decide

theorem family29_of_not_mark {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra
      (value ⟨62112689938, 260919263232⟩ j)) :
    Family P ⟨29, by decide⟩ := by
  refine family_of_not_mark_not_shield inv
    (f := ⟨62112689938, 260919263232⟩) ?_ nomark ?_
  · intro j
    change 82 + 288 * (2 * (107834531 + 452984832 * j)) =
      62112689938 + 260919263232 * j
    ring
  · intro j
    apply not_shield_of_foot_outside _ j
    decide

theorem family33_of_not_mark {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra
      (value ⟨410005040914, 2348273369088⟩ j)) :
    Family P ⟨33, by decide⟩ := by
  refine family_of_not_mark_not_shield inv
    (f := ⟨410005040914, 2348273369088⟩) ?_ nomark ?_
  · intro j
    change 82 + 288 * (2 * (711814307 + 4076863488 * j)) =
      410005040914 + 2348273369088 * j
    ring
  · intro j
    apply not_shield_of_foot_outside _ j
    decide

/-- Binary catalogue cells 15, 19-23: exact buyer forms; Family
    follows from not-Mark and not-Shield at those forms.  No landed
    exclusion for these six is claimed here. -/
theorem family15_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra (value ⟨34893586, 37748736⟩ j))
    (noshield : ∀ j, ¬ Shield (value ⟨34893586, 37748736⟩ j)) :
    Family P ⟨15, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨34893586, 37748736⟩) _ nomark noshield
  intro j
  change 82 + 288 * (2 * (60579 + 65536 * j)) = 34893586 + 37748736 * j
  ring

theorem family19_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra (value ⟨204762898, 603979776⟩ j))
    (noshield : ∀ j, ¬ Shield (value ⟨204762898, 603979776⟩ j)) :
    Family P ⟨19, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨204762898, 603979776⟩) _ nomark noshield
  intro j
  change 82 + 288 * (2 * (355491 + 1048576 * j)) =
    204762898 + 603979776 * j
  ring

theorem family20_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra (value ⟨1110732562, 1207959552⟩ j))
    (noshield : ∀ j, ¬ Shield (value ⟨1110732562, 1207959552⟩ j)) :
    Family P ⟨20, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨1110732562, 1207959552⟩) _ nomark noshield
  intro j
  change 82 + 288 * (2 * (1928355 + 2097152 * j)) =
    1110732562 + 1207959552 * j
  ring

theorem family21_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra (value ⟨506752786, 2415919104⟩ j))
    (noshield : ∀ j, ¬ Shield (value ⟨506752786, 2415919104⟩ j)) :
    Family P ⟨21, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨506752786, 2415919104⟩) _ nomark noshield
  intro j
  change 82 + 288 * (2 * (879779 + 4194304 * j)) =
    506752786 + 2415919104 * j
  ring

theorem family22_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra (value ⟨1714712338, 4831838208⟩ j))
    (noshield : ∀ j, ¬ Shield (value ⟨1714712338, 4831838208⟩ j)) :
    Family P ⟨22, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨1714712338, 4831838208⟩) _ nomark noshield
  intro j
  change 82 + 288 * (2 * (2976931 + 8388608 * j)) =
    1714712338 + 4831838208 * j
  ring

theorem family23_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nomark : ∀ j, ¬ Mark Extra (value ⟨8962469650, 9663676416⟩ j))
    (noshield : ∀ j, ¬ Shield (value ⟨8962469650, 9663676416⟩ j)) :
    Family P ⟨23, by decide⟩ := by
  apply family_of_not_mark_not_shield inv
    (f := ⟨8962469650, 9663676416⟩) _ nomark noshield
  intro j
  change 82 + 288 * (2 * (15559843 + 16777216 * j)) =
    8962469650 + 9663676416 * j
  ring

#print axioms family_of_not_mark_not_shield
#print axioms not_mark_of_no_endpoint
#print axioms not_shield_of_foot_outside
#print axioms family27
#print axioms family30
#print axioms family31
#print axioms family32
#print axioms family25_of_not_mark
#print axioms family24_of_not_mark
#print axioms family26_of_not_mark
#print axioms family29_of_not_mark
#print axioms family33_of_not_mark
#print axioms family15_of_screen
#print axioms family19_of_screen
#print axioms family20_of_screen
#print axioms family21_of_screen
#print axioms family22_of_screen
#print axioms family23_of_screen

end CollatzConjecture.Row314CatalogueFamilyCertificates
