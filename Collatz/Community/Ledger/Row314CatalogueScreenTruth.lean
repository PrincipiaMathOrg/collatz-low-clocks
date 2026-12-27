/- Catalogue screen truth check, following n-5bcc137de4.
   The NoEndpoint/NoFoot screens proposed there are too strong:
   NoEndpoint is false on all eleven screened cells (a primitive
   Used terminal form meets the buyer form), and NoFoot is false
   on all six binary cells (a CompanionBook Foot gate hits the
   buyer form).  Mark needs a picked owner with cap
   (Row314CostedPointed.terminal), not any Used endpoint; Shield
   needs a seed/Transition predecessor, not mere Foot.  The
   corrected interface for census + pick inversion is therefore
   NoTerminal (no picked, capped terminal at the buyer), plus
   not-Shield on the binary cells.  Adapters below give Family
   and the full Catalogued assembly from the corrected screens.
   No census is done here.  Neither callback is discharged.
   Attribution: kolpakovalexander board/catalogue, anton guard
   screen/ranks, kelvinleung transports, mali census/pick. -/
import Collatz.Community.Ledger.Row314CatalogueScreenCertificates
import Collatz.Community.Ledger.Row314NestedPhysicalSupport
import Collatz.Community.Ledger.Row314FootData

namespace CollatzConjecture.Row314CatalogueScreenTruth

open Row314BoardOriginalRemaining (Catalogued Family)
open Row314CrossedFloorBatchCriterion (Remaining)
open Row314CatalogueScreenCertificates (NoEndpoint NoFoot Screen)
open Row314FootRank (Foot)
open Row314NestedSiblingRule (Mark)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeHeightSixGateCertificates (Form Gate value)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- `Gate` has no landed `DecidableEq` instance, so membership in a
    CompanionBook gate list is not decidable by synthesis.  Supply the
    componentwise instance locally (Form already derives DecidableEq)
    so the explicit gate witnesses below can use `decide +kernel`. -/
instance : DecidableEq Gate := fun a b =>
  decidable_of_iff
    (a.form = b.form ∧ a.clocks = b.clocks ∧ a.backwards = b.backwards)
    ⟨fun h => by cases a; cases b; simp_all,
     fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- A listed primitive terminal form meeting the buyer form refutes
    the endpoint screen. -/
theorem not_noEndpoint_of_listed {f g : Form} {i u j : ℕ}
    (listed : Row314BatchSiblingCircuits.Listed i g = true)
    (eq : value g u = value f j) : ¬ NoEndpoint f := by
  intro screen
  exact screen j ⟨i, u, eq ▸ Row314RecursiveTerminalRays.used
    (Row314RecursiveTerminalRays.Ray.leaf listed) u⟩

/-- A CompanionBook Foot gate hitting the buyer form refutes the
    Foot screen. -/
theorem not_noFoot_of_gate {f : Form} {gs : List Gate} {g : Gate} {j : ℕ}
    (book : Row314FootRank.CompanionBook gs) (mem : g ∈ gs)
    (hit : value f j % g.form.slope = g.form.constant % g.form.slope) :
    ¬ NoFoot f := by
  intro screen
  exact screen j ⟨gs, book, g, mem, hit⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 15: NoEndpoint is false; node 4319 primitive terminal
    form meets the buyer at j=254, u=44. -/
theorem not_noEndpoint15 : ¬ NoEndpoint ⟨34893586, 37748736⟩ :=
  not_noEndpoint_of_listed (i := 4319) (u := 44) (j := 254)
    (g := ⟨163475218, 214990848⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 19: NoEndpoint is false; node 1495 primitive terminal
    form meets the buyer at j=467, u=291. -/
theorem not_noEndpoint19 : ¬ NoEndpoint ⟨204762898, 603979776⟩ :=
  not_noEndpoint_of_listed (i := 1495) (u := 291) (j := 467)
    (g := ⟨732802834, 967458816⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 20: NoEndpoint is false; node 4319 primitive terminal
    form meets the buyer at j=64, u=364. -/
theorem not_noEndpoint20 : ¬ NoEndpoint ⟨1110732562, 1207959552⟩ :=
  not_noEndpoint_of_listed (i := 4319) (u := 364) (j := 64)
    (g := ⟨163475218, 214990848⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 21: NoEndpoint is false; node 4319 primitive terminal
    form meets the buyer at j=579, u=6508. -/
theorem not_noEndpoint21 : ¬ NoEndpoint ⟨506752786, 2415919104⟩ :=
  not_noEndpoint_of_listed (i := 4319) (u := 6508) (j := 579)
    (g := ⟨163475218, 214990848⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 22: NoEndpoint is false; node 4319 primitive terminal
    form meets the buyer at j=107, u=2412. -/
theorem not_noEndpoint22 : ¬ NoEndpoint ⟨1714712338, 4831838208⟩ :=
  not_noEndpoint_of_listed (i := 4319) (u := 2412) (j := 107)
    (g := ⟨163475218, 214990848⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 23: NoEndpoint is false; node 4319 primitive terminal
    form meets the buyer at j=235, u=10604. -/
theorem not_noEndpoint23 : ¬ NoEndpoint ⟨8962469650, 9663676416⟩ :=
  not_noEndpoint_of_listed (i := 4319) (u := 10604) (j := 235)
    (g := ⟨163475218, 214990848⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 24: NoEndpoint is false; node 143 primitive terminal
    form meets the buyer at j=3882, u=25853. -/
theorem not_noEndpoint24 : ¬ NoEndpoint ⟨13794307858, 28991029248⟩ :=
  not_noEndpoint_of_listed (i := 143) (u := 25853) (j := 3882)
    (g := ⟨4262383378, 4353564672⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 25: NoEndpoint is false; node 1050 primitive terminal
    form meets the buyer at j=5075, u=135202. -/
theorem not_noEndpoint25 : ¬ NoEndpoint ⟨23457984274, 28991029248⟩ :=
  not_noEndpoint_of_listed (i := 1050) (u := 135202) (j := 5075)
    (g := ⟨268721938, 1088391168⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 26: NoEndpoint is false; node 3207 primitive terminal
    form meets the buyer at j=765, u=489078. -/
theorem not_noEndpoint26 : ¬ NoEndpoint ⟨4130631442, 86973087744⟩ :=
  not_noEndpoint_of_listed (i := 3207) (u := 489078) (j := 765)
    (g := ⟨20797714, 136048896⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 29: NoEndpoint is false; node 4319 primitive terminal
    form meets the buyer at j=22, u=26988. -/
theorem not_noEndpoint29 : ¬ NoEndpoint ⟨62112689938, 260919263232⟩ :=
  not_noEndpoint_of_listed (i := 4319) (u := 26988) (j := 22)
    (g := ⟨163475218, 214990848⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Cell 33: NoEndpoint is false; node 4244 primitive terminal
    form meets the buyer at j=2, u=15834. -/
theorem not_noEndpoint33 : ¬ NoEndpoint ⟨410005040914, 2348273369088⟩ :=
  not_noEndpoint_of_listed (i := 4244) (u := 15834) (j := 2)
    (g := ⟨304148242, 322486272⟩) (by decide +kernel) (by decide +kernel)

/-- Cell 15: NoFoot is false; b243_7 gate 10 hits the buyer
    form at j=32699. -/
theorem not_noFoot15 : ¬ NoFoot ⟨34893586, 37748736⟩ :=
  not_noFoot_of_gate (j := 32699) (gs := Row314FootRank.b243_7)
    (g := ⟨⟨5042987794, 4897760256⟩, 10, false⟩)
    Row314FootRank.CompanionBook.of243_7 (by decide +kernel)
    (by decide +kernel)

/-- Cell 15: hence the Screen hypothesis of n-5bcc137de4 is
    unsatisfiable. -/
theorem not_screen15 : ¬ Screen ⟨34893586, 37748736⟩ :=
  fun screen => not_noFoot15 screen.2

/-- Cell 19: NoFoot is false; b6561_3297 gate 16 hits the buyer
    form at j=638. -/
theorem not_noFoot19 : ¬ NoFoot ⟨204762898, 603979776⟩ :=
  not_noFoot_of_gate (j := 638) (gs := Row314FootRank.b6561_3297)
    (g := ⟨⟨165393231634, 110075314176⟩, 24, true⟩)
    Row314FootRank.CompanionBook.of6561_3297 (by decide +kernel)
    (by decide +kernel)

/-- Cell 19: hence the Screen hypothesis of n-5bcc137de4 is
    unsatisfiable. -/
theorem not_screen19 : ¬ Screen ⟨204762898, 603979776⟩ :=
  fun screen => not_noFoot19 screen.2

/-- Cell 20: NoFoot is false; b6561_3297 gate 16 hits the buyer
    form at j=136. -/
theorem not_noFoot20 : ¬ NoFoot ⟨1110732562, 1207959552⟩ :=
  not_noFoot_of_gate (j := 136) (gs := Row314FootRank.b6561_3297)
    (g := ⟨⟨165393231634, 110075314176⟩, 24, true⟩)
    Row314FootRank.CompanionBook.of6561_3297 (by decide +kernel)
    (by decide +kernel)

/-- Cell 20: hence the Screen hypothesis of n-5bcc137de4 is
    unsatisfiable. -/
theorem not_screen20 : ¬ Screen ⟨1110732562, 1207959552⟩ :=
  fun screen => not_noFoot20 screen.2

/-- Cell 21: NoFoot is false; b6561_3297 gate 16 hits the buyer
    form at j=615. -/
theorem not_noFoot21 : ¬ NoFoot ⟨506752786, 2415919104⟩ :=
  not_noFoot_of_gate (j := 615) (gs := Row314FootRank.b6561_3297)
    (g := ⟨⟨165393231634, 110075314176⟩, 24, true⟩)
    Row314FootRank.CompanionBook.of6561_3297 (by decide +kernel)
    (by decide +kernel)

/-- Cell 21: hence the Screen hypothesis of n-5bcc137de4 is
    unsatisfiable. -/
theorem not_screen21 : ¬ Screen ⟨506752786, 2415919104⟩ :=
  fun screen => not_noFoot21 screen.2

/-- Cell 22: NoFoot is false; b6561_3297 gate 16 hits the buyer
    form at j=125. -/
theorem not_noFoot22 : ¬ NoFoot ⟨1714712338, 4831838208⟩ :=
  not_noFoot_of_gate (j := 125) (gs := Row314FootRank.b6561_3297)
    (g := ⟨⟨165393231634, 110075314176⟩, 24, true⟩)
    Row314FootRank.CompanionBook.of6561_3297 (by decide +kernel)
    (by decide +kernel)

/-- Cell 22: hence the Screen hypothesis of n-5bcc137de4 is
    unsatisfiable. -/
theorem not_screen22 : ¬ Screen ⟨1714712338, 4831838208⟩ :=
  fun screen => not_noFoot22 screen.2

/-- Cell 23: NoFoot is false; b6561_3297 gate 16 hits the buyer
    form at j=244. -/
theorem not_noFoot23 : ¬ NoFoot ⟨8962469650, 9663676416⟩ :=
  not_noFoot_of_gate (j := 244) (gs := Row314FootRank.b6561_3297)
    (g := ⟨⟨165393231634, 110075314176⟩, 24, true⟩)
    Row314FootRank.CompanionBook.of6561_3297 (by decide +kernel)
    (by decide +kernel)

/-- Cell 23: hence the Screen hypothesis of n-5bcc137de4 is
    unsatisfiable. -/
theorem not_screen23 : ¬ Screen ⟨8962469650, 9663676416⟩ :=
  fun screen => not_noFoot23 screen.2

/-- Corrected endpoint interface: no picked, capped terminal at
    the buyer form.  This is what a terminal census plus pick
    inversion plus cap check can supply; it is strictly weaker
    than NoEndpoint, which is false above. -/
def NoTerminal (f : Form) : Prop :=
  ∀ j h : ℕ, ¬ Row314CostedPointed.terminal h (value f j)

/-- Mark's terminal field is a picked, capped terminal at the
    buyer, so NoTerminal excludes Mark at every cofactor. -/
theorem not_mark_of_no_terminal {f : Form} (screen : NoTerminal f)
    (j : ℕ) : ¬ Mark Extra (value f j) := by
  rintro ⟨_own, h, _guard, _res, _five, ⟨z, picked, used, cap⟩, _old⟩
  exact screen j h ⟨z, picked, used, cap⟩

/-- Corrected binary screen: NoTerminal plus not-Shield.  Mere
    Foot hits do not give Shield, and NoFoot is false above. -/
def CorrectedScreen (f : Form) : Prop :=
  NoTerminal f ∧ ∀ j : ℕ, ¬ Shield (value f j)

theorem family24_of_no_terminal {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoTerminal ⟨13794307858, 28991029248⟩) :
    Family P ⟨24, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family24_of_not_mark inv
    (fun j => not_mark_of_no_terminal screen j)

theorem family25_of_no_terminal {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoTerminal ⟨23457984274, 28991029248⟩) :
    Family P ⟨25, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family25_of_not_mark inv
    (fun j => not_mark_of_no_terminal screen j)

theorem family26_of_no_terminal {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoTerminal ⟨4130631442, 86973087744⟩) :
    Family P ⟨26, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family26_of_not_mark inv
    (fun j => not_mark_of_no_terminal screen j)

theorem family29_of_no_terminal {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoTerminal ⟨62112689938, 260919263232⟩) :
    Family P ⟨29, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family29_of_not_mark inv
    (fun j => not_mark_of_no_terminal screen j)

theorem family33_of_no_terminal {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : NoTerminal ⟨410005040914, 2348273369088⟩) :
    Family P ⟨33, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family33_of_not_mark inv
    (fun j => not_mark_of_no_terminal screen j)

theorem family15_of_corrected_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : CorrectedScreen ⟨34893586, 37748736⟩) :
    Family P ⟨15, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family15_of_screen inv
    (fun j => not_mark_of_no_terminal screen.1 j) screen.2

theorem family19_of_corrected_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : CorrectedScreen ⟨204762898, 603979776⟩) :
    Family P ⟨19, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family19_of_screen inv
    (fun j => not_mark_of_no_terminal screen.1 j) screen.2

theorem family20_of_corrected_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : CorrectedScreen ⟨1110732562, 1207959552⟩) :
    Family P ⟨20, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family20_of_screen inv
    (fun j => not_mark_of_no_terminal screen.1 j) screen.2

theorem family21_of_corrected_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : CorrectedScreen ⟨506752786, 2415919104⟩) :
    Family P ⟨21, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family21_of_screen inv
    (fun j => not_mark_of_no_terminal screen.1 j) screen.2

theorem family22_of_corrected_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : CorrectedScreen ⟨1714712338, 4831838208⟩) :
    Family P ⟨22, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family22_of_screen inv
    (fun j => not_mark_of_no_terminal screen.1 j) screen.2

theorem family23_of_corrected_screen {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (screen : CorrectedScreen ⟨8962469650, 9663676416⟩) :
    Family P ⟨23, by decide⟩ :=
  Row314CatalogueFamilyCertificates.family23_of_screen inv
    (fun j => not_mark_of_no_terminal screen.1 j) screen.2

/-- Corrected screens discharge the whole Catalogued hypothesis:
    four cells unconditional, five ternary by NoTerminal, six
    binary by CorrectedScreen. -/
theorem catalogue_of_corrected_screens {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (s15 : CorrectedScreen ⟨34893586, 37748736⟩)
    (s19 : CorrectedScreen ⟨204762898, 603979776⟩)
    (s20 : CorrectedScreen ⟨1110732562, 1207959552⟩)
    (s21 : CorrectedScreen ⟨506752786, 2415919104⟩)
    (s22 : CorrectedScreen ⟨1714712338, 4831838208⟩)
    (s23 : CorrectedScreen ⟨8962469650, 9663676416⟩)
    (e24 : NoTerminal ⟨13794307858, 28991029248⟩)
    (e25 : NoTerminal ⟨23457984274, 28991029248⟩)
    (e26 : NoTerminal ⟨4130631442, 86973087744⟩)
    (e29 : NoTerminal ⟨62112689938, 260919263232⟩)
    (e33 : NoTerminal ⟨410005040914, 2348273369088⟩) :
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
    exact family15_of_corrected_screen inv s15
  · have : i = ⟨19, by decide⟩ := Fin.ext h
    subst this
    exact family19_of_corrected_screen inv s19
  · have : i = ⟨20, by decide⟩ := Fin.ext h
    subst this
    exact family20_of_corrected_screen inv s20
  · have : i = ⟨21, by decide⟩ := Fin.ext h
    subst this
    exact family21_of_corrected_screen inv s21
  · have : i = ⟨22, by decide⟩ := Fin.ext h
    subst this
    exact family22_of_corrected_screen inv s22
  · have : i = ⟨23, by decide⟩ := Fin.ext h
    subst this
    exact family23_of_corrected_screen inv s23
  · have : i = ⟨24, by decide⟩ := Fin.ext h
    subst this
    exact family24_of_no_terminal inv e24
  · have : i = ⟨25, by decide⟩ := Fin.ext h
    subst this
    exact family25_of_no_terminal inv e25
  · have : i = ⟨26, by decide⟩ := Fin.ext h
    subst this
    exact family26_of_no_terminal inv e26
  · have : i = ⟨27, by decide⟩ := Fin.ext h
    subst this
    exact Row314CatalogueFamilyCertificates.family27 inv
  · have : i = ⟨29, by decide⟩ := Fin.ext h
    subst this
    exact family29_of_no_terminal inv e29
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
    exact family33_of_no_terminal inv e33

/-- With the corrected screens, Remaining is exactly the nineteen
    outstanding families, via nineteen_suffice. -/
theorem remaining_iff_outstanding_of_corrected_screens {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (s15 : CorrectedScreen ⟨34893586, 37748736⟩)
    (s19 : CorrectedScreen ⟨204762898, 603979776⟩)
    (s20 : CorrectedScreen ⟨1110732562, 1207959552⟩)
    (s21 : CorrectedScreen ⟨506752786, 2415919104⟩)
    (s22 : CorrectedScreen ⟨1714712338, 4831838208⟩)
    (s23 : CorrectedScreen ⟨8962469650, 9663676416⟩)
    (e24 : NoTerminal ⟨13794307858, 28991029248⟩)
    (e25 : NoTerminal ⟨23457984274, 28991029248⟩)
    (e26 : NoTerminal ⟨4130631442, 86973087744⟩)
    (e29 : NoTerminal ⟨62112689938, 260919263232⟩)
    (e33 : NoTerminal ⟨410005040914, 2348273369088⟩) :
    Remaining P ↔ ∀ i : Fin 34, ¬ Catalogued i → Family P i :=
  Row314BoardOriginalRemaining.nineteen_suffice inv
    (catalogue_of_corrected_screens inv s15 s19 s20 s21 s22 s23
      e24 e25 e26 e29 e33)

#print axioms not_noEndpoint_of_listed
#print axioms not_noFoot_of_gate
#print axioms not_noEndpoint15
#print axioms not_noEndpoint19
#print axioms not_noEndpoint20
#print axioms not_noEndpoint21
#print axioms not_noEndpoint22
#print axioms not_noEndpoint23
#print axioms not_noEndpoint24
#print axioms not_noEndpoint25
#print axioms not_noEndpoint26
#print axioms not_noEndpoint29
#print axioms not_noEndpoint33
#print axioms not_noFoot15
#print axioms not_screen15
#print axioms not_noFoot19
#print axioms not_screen19
#print axioms not_noFoot20
#print axioms not_screen20
#print axioms not_noFoot21
#print axioms not_screen21
#print axioms not_noFoot22
#print axioms not_screen22
#print axioms not_noFoot23
#print axioms not_screen23
#print axioms not_mark_of_no_terminal
#print axioms catalogue_of_corrected_screens
#print axioms remaining_iff_outstanding_of_corrected_screens

end CollatzConjecture.Row314CatalogueScreenTruth
