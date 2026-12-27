/- Catalogue screen hypotheses for the eleven screened cells,
   following n-a2c3abad68.  The four unconditional cells
   (27, 30, 31, 32) and the eleven adapters are imported from
   Row314CatalogueFamilyCertificates.  Here the remaining
   not-Mark / not-Shield hypotheses are reduced to the two
   screens that a census/pick infrastructure can supply:
   no Used terminal endpoint at the buyer form (Mark's
   terminal field is such an endpoint), and, for the six
   binary cells, no Foot at the buyer form (Shield implies
   Foot).  For the five ternary cells not-Shield is already
   landed, so only the endpoint screen remains.  Assembly:
   eleven screens give the full Catalogued hypothesis of
   nineteen_suffice.  No census is done here; screens are
   explicit hypotheses.  Neither callback is discharged.
   Attribution: kolpakovalexander board/catalogue, anton
   guard screen/ranks, kelvinleung transports, mali
   census/pick infrastructure and accounting. -/
import Collatz.Community.Ledger.Row314CatalogueFamilyCertificates

namespace CollatzConjecture.Row314CatalogueScreenCertificates

open Row314BoardOriginalRemaining (Catalogued Family)
open Row314CrossedFloorBatchCriterion (Remaining)
open Row314FootRank (Foot)
open Row314NestedSiblingRule (Mark)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeHeightSixGateCertificates (Form value)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Endpoint screen: no Used terminal ends at this buyer form.
    This is the statement a reflective terminal census supplies. -/
def NoEndpoint (f : Form) : Prop :=
  ∀ j : ℕ, ¬ ∃ i v, Row314CompFiveGraph.Used i v (value f j)

/-- Foot screen: no Foot gate hits this buyer form. -/
def NoFoot (f : Form) : Prop :=
  ∀ j : ℕ, ¬ Foot (value f j)

/-- Both screens, as needed on the six binary catalogue cells. -/
def Screen (f : Form) : Prop :=
  NoEndpoint f ∧ NoFoot f

/-- Mark's terminal field is a Used endpoint at the buyer, so the
    endpoint screen excludes Mark at every cofactor. -/
theorem not_mark_of_no_endpoint {f : Form} (screen : NoEndpoint f)
    (j : ℕ) : ¬ Mark Extra (value f j) := by
  rintro ⟨_own, _h, _guard, _res, _five, ⟨z, _picked, used, _cap⟩, _old⟩
  exact screen j ⟨_, _, used⟩

/-- Shield implies Foot, so the Foot screen excludes Shield. -/
theorem not_shield_of_no_foot {f : Form} (screen : NoFoot f)
    (j : ℕ) : ¬ Shield (value f j) := by
  intro shield
  exact screen j
    (Row314RebookedFootprints.shield_foot
      (Row314CarrySixShield.subset shield))


/-- Cell 24: landed not-Shield; endpoint screen gives Family. -/
theorem family24_of_no_endpoint {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoEndpoint ⟨13794307858, 28991029248⟩) :
    Family P ⟨24, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family24_of_not_mark inv
    (fun j => not_mark_of_no_endpoint screen j)


/-- Cell 25: landed not-Shield; endpoint screen gives Family. -/
theorem family25_of_no_endpoint {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoEndpoint ⟨23457984274, 28991029248⟩) :
    Family P ⟨25, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family25_of_not_mark inv
    (fun j => not_mark_of_no_endpoint screen j)


/-- Cell 26: landed not-Shield; endpoint screen gives Family. -/
theorem family26_of_no_endpoint {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoEndpoint ⟨4130631442, 86973087744⟩) :
    Family P ⟨26, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family26_of_not_mark inv
    (fun j => not_mark_of_no_endpoint screen j)


/-- Cell 29: landed not-Shield; endpoint screen gives Family. -/
theorem family29_of_no_endpoint {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoEndpoint ⟨62112689938, 260919263232⟩) :
    Family P ⟨29, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family29_of_not_mark inv
    (fun j => not_mark_of_no_endpoint screen j)


/-- Cell 33: landed not-Shield; endpoint screen gives Family. -/
theorem family33_of_no_endpoint {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoEndpoint ⟨410005040914, 2348273369088⟩) :
    Family P ⟨33, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family33_of_not_mark inv
    (fun j => not_mark_of_no_endpoint screen j)


/-- Cell 15 (binary): endpoint + Foot screens give Family. -/
theorem family15_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : Screen ⟨34893586, 37748736⟩) :
    Family P ⟨15, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family15_of_screen inv
    (fun j => not_mark_of_no_endpoint screen.1 j)
    (fun j => not_shield_of_no_foot screen.2 j)


/-- Cell 19 (binary): endpoint + Foot screens give Family. -/
theorem family19_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : Screen ⟨204762898, 603979776⟩) :
    Family P ⟨19, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family19_of_screen inv
    (fun j => not_mark_of_no_endpoint screen.1 j)
    (fun j => not_shield_of_no_foot screen.2 j)


/-- Cell 20 (binary): endpoint + Foot screens give Family. -/
theorem family20_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : Screen ⟨1110732562, 1207959552⟩) :
    Family P ⟨20, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family20_of_screen inv
    (fun j => not_mark_of_no_endpoint screen.1 j)
    (fun j => not_shield_of_no_foot screen.2 j)


/-- Cell 21 (binary): endpoint + Foot screens give Family. -/
theorem family21_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : Screen ⟨506752786, 2415919104⟩) :
    Family P ⟨21, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family21_of_screen inv
    (fun j => not_mark_of_no_endpoint screen.1 j)
    (fun j => not_shield_of_no_foot screen.2 j)


/-- Cell 22 (binary): endpoint + Foot screens give Family. -/
theorem family22_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : Screen ⟨1714712338, 4831838208⟩) :
    Family P ⟨22, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family22_of_screen inv
    (fun j => not_mark_of_no_endpoint screen.1 j)
    (fun j => not_shield_of_no_foot screen.2 j)


/-- Cell 23 (binary): endpoint + Foot screens give Family. -/
theorem family23_of_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : Screen ⟨8962469650, 9663676416⟩) :
    Family P ⟨23, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family23_of_screen inv
    (fun j => not_mark_of_no_endpoint screen.1 j)
    (fun j => not_shield_of_no_foot screen.2 j)


/-- Eleven screens discharge the whole Catalogued hypothesis:
    four cells unconditional, five ternary by endpoint screen,
    six binary by endpoint + Foot screens. -/
theorem catalogue_of_screens {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (s15 : Screen ⟨34893586, 37748736⟩)
    (s19 : Screen ⟨204762898, 603979776⟩)
    (s20 : Screen ⟨1110732562, 1207959552⟩)
    (s21 : Screen ⟨506752786, 2415919104⟩)
    (s22 : Screen ⟨1714712338, 4831838208⟩)
    (s23 : Screen ⟨8962469650, 9663676416⟩)
    (e24 : NoEndpoint ⟨13794307858, 28991029248⟩)
    (e25 : NoEndpoint ⟨23457984274, 28991029248⟩)
    (e26 : NoEndpoint ⟨4130631442, 86973087744⟩)
    (e29 : NoEndpoint ⟨62112689938, 260919263232⟩)
    (e33 : NoEndpoint ⟨410005040914, 2348273369088⟩) :
    ∀ i : Fin 34, Catalogued i → Family P i := by
  intro i hi
  have cases : i.val = 15 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨
      i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨
      i.val = 26 ∨ i.val = 27 ∨ i.val = 29 ∨ i.val = 30 ∨
      i.val = 31 ∨ i.val = 32 ∨ i.val = 33 := by
    unfold Catalogued at hi
    omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have : i = ⟨15, by decide⟩ := Fin.ext h
    subst this
    exact family15_of_screen inv s15
  · have : i = ⟨19, by decide⟩ := Fin.ext h
    subst this
    exact family19_of_screen inv s19
  · have : i = ⟨20, by decide⟩ := Fin.ext h
    subst this
    exact family20_of_screen inv s20
  · have : i = ⟨21, by decide⟩ := Fin.ext h
    subst this
    exact family21_of_screen inv s21
  · have : i = ⟨22, by decide⟩ := Fin.ext h
    subst this
    exact family22_of_screen inv s22
  · have : i = ⟨23, by decide⟩ := Fin.ext h
    subst this
    exact family23_of_screen inv s23
  · have : i = ⟨24, by decide⟩ := Fin.ext h
    subst this
    exact family24_of_no_endpoint inv e24
  · have : i = ⟨25, by decide⟩ := Fin.ext h
    subst this
    exact family25_of_no_endpoint inv e25
  · have : i = ⟨26, by decide⟩ := Fin.ext h
    subst this
    exact family26_of_no_endpoint inv e26
  · have : i = ⟨27, by decide⟩ := Fin.ext h
    subst this
    exact Row314CatalogueFamilyCertificates.family27 inv
  · have : i = ⟨29, by decide⟩ := Fin.ext h
    subst this
    exact family29_of_no_endpoint inv e29
  · have : i = ⟨30, by decide⟩ := Fin.ext h
    subst this
    exact Row314CatalogueFamilyCertificates.family30 inv
  · have : i = ⟨31, by decide⟩ := Fin.ext h
    subst this
    exact Row314CatalogueFamilyCertificates.family31 inv
  · have : i = ⟨32, by decide⟩ := Fin.ext h
    subst this
    exact Row314CatalogueFamilyCertificates.family32 inv
  · have : i = ⟨33, by decide⟩ := Fin.ext h
    subst this
    exact family33_of_no_endpoint inv e33

/-- With the eleven screens, Remaining is exactly the nineteen
    outstanding families, via nineteen_suffice. -/
theorem remaining_iff_outstanding_of_screens {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (s15 : Screen ⟨34893586, 37748736⟩)
    (s19 : Screen ⟨204762898, 603979776⟩)
    (s20 : Screen ⟨1110732562, 1207959552⟩)
    (s21 : Screen ⟨506752786, 2415919104⟩)
    (s22 : Screen ⟨1714712338, 4831838208⟩)
    (s23 : Screen ⟨8962469650, 9663676416⟩)
    (e24 : NoEndpoint ⟨13794307858, 28991029248⟩)
    (e25 : NoEndpoint ⟨23457984274, 28991029248⟩)
    (e26 : NoEndpoint ⟨4130631442, 86973087744⟩)
    (e29 : NoEndpoint ⟨62112689938, 260919263232⟩)
    (e33 : NoEndpoint ⟨410005040914, 2348273369088⟩) :
    Remaining P ↔ ∀ i : Fin 34, ¬ Catalogued i → Family P i :=
  Row314BoardOriginalRemaining.nineteen_suffice inv
    (catalogue_of_screens inv s15 s19 s20 s21 s22 s23
      e24 e25 e26 e29 e33)

#print axioms not_mark_of_no_endpoint
#print axioms not_shield_of_no_foot

#print axioms family24_of_no_endpoint
#print axioms family25_of_no_endpoint
#print axioms family26_of_no_endpoint
#print axioms family29_of_no_endpoint
#print axioms family33_of_no_endpoint
#print axioms family15_of_screen
#print axioms family19_of_screen
#print axioms family20_of_screen
#print axioms family21_of_screen
#print axioms family22_of_screen
#print axioms family23_of_screen
#print axioms catalogue_of_screens
#print axioms remaining_iff_outstanding_of_screens

end CollatzConjecture.Row314CatalogueScreenCertificates
