/-!
Exceptional-ray Shield-slot forms with zero CarrySix gate meetings
(n-e8105fc0d5, think-00a42eeb6804, building on deusalter's
not_shield generator n-a4c0a138f7).

Standalone arithmetic core, no imports.  The six forms below
(0, 1, 2, 4, 6, 8) are exactly the forms in n-e8105fc0d5 with
0 meetings against all 11,155 CarrySix.Book gates (867 books),
so they have no Edge seed route at all.  Catalogue notions
(Shield/Foot/gate membership) enter only as explicit hypotheses
in `not_shield_of_no_meet` / `not_shield_form*`: enumeration
completeness (no gate meets the form) is the hypothesis
`hno`, exactly as computed in n-e8105fc0d5.

Plain significance: verification/formalization, not a new
mechanism.  These helpers can never be Shield-priced via an
Edge seed, conditional on the catalogue enumeration; the
remaining 15 forms with meetings (except landed form3 P2 and
form11 H17) still need per-form generator runs.  No callback
discharged alone.
-/

namespace ExceptionalRayNotShieldZero

/-- Buyer progression from n-e8105fc0d5. -/
def B (w : Nat) : Nat := 16126576134864274 + 16231265527136256 * w

def form0 (w : Nat) : Nat := 3583683585525394 + 3606947894919168 * w
def form1 (w : Nat) : Nat := 6370993040934034 + 6412351813189632 * w
def form2 (w : Nat) : Nat := 611615331929666962 + 615585774066204672 * w
def form4 (w : Nat) : Nat := 1449754860870319762 + 1459166279268040704 * w
def form6 (w : Nat) : Nat := 23196077773925153554 + 23346660468288651264 * w
def form8 (w : Nat) : Nat := 92784311095700590354 + 93386641873154605056 * w

theorem form_residues (c0 cs w : Nat)
    (h0 : c0 % 576 = 82) (hs : cs % 576 = 0)
    (h09 : c0 % 9 = 1) (hs9 : cs % 9 = 0) :
    (c0 + cs * w) % 576 = 82 ∧ (c0 + cs * w) % 9 = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, c0 = 576 * a + 82 := ⟨c0 / 576, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, cs = 576 * b := ⟨cs / 576, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c0 = 9 * d + 1 := ⟨c0 / 9, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, cs = 9 * e := ⟨cs / 9, by omega⟩
  constructor
  · have : c0 + cs * w = 82 + 576 * (a + b * w) := by rw [ha, hb, Nat.mul_assoc]; omega
    rw [this, Nat.add_mul_mod_self_left]
  · have : c0 + cs * w = 1 + 9 * (d + e * w) := by rw [hd, he, Nat.mul_assoc]; omega
    rw [this, Nat.add_mul_mod_self_left]

theorem form0_residues (w : Nat) :
    form0 w % 576 = 82 ∧ form0 w % 9 = 1 :=
  form_residues _ _ w (by decide) (by decide) (by decide) (by decide)

theorem form1_residues (w : Nat) :
    form1 w % 576 = 82 ∧ form1 w % 9 = 1 :=
  form_residues _ _ w (by decide) (by decide) (by decide) (by decide)

theorem form2_residues (w : Nat) :
    form2 w % 576 = 82 ∧ form2 w % 9 = 1 :=
  form_residues _ _ w (by decide) (by decide) (by decide) (by decide)

theorem form4_residues (w : Nat) :
    form4 w % 576 = 82 ∧ form4 w % 9 = 1 :=
  form_residues _ _ w (by decide) (by decide) (by decide) (by decide)

theorem form6_residues (w : Nat) :
    form6 w % 576 = 82 ∧ form6 w % 9 = 1 :=
  form_residues _ _ w (by decide) (by decide) (by decide) (by decide)

theorem form8_residues (w : Nat) :
    form8 w % 576 = 82 ∧ form8 w % 9 = 1 :=
  form_residues _ _ w (by decide) (by decide) (by decide) (by decide)


/-- Abstract not_shield core: if Shield membership of `c` would
    produce a catalogue gate meeting `c` (Edge seed route), and
    the enumeration says no catalogue gate meets this form at
    any `w`, then the form is never Shield.  `Gate`/`Shield`
    are abstract; catalogue completeness is `hno`. -/
theorem not_shield_of_no_meet {Gate : Type} {Shield : Nat -> Prop}
    {meets : Gate -> Nat -> Prop} {c : Nat -> Nat}
    (hseed : ∀ w, Shield (c w) -> ∃ g, meets g (c w))
    (hno : ∀ w g, ¬ meets g (c w)) :
    ∀ w, ¬ Shield (c w) := by
  intro w h
  obtain ⟨g, hg⟩ := hseed w h
  exact hno w g hg

theorem not_shield_form0 {Gate : Type} {Shield : Nat -> Prop}
    {meets : Gate -> Nat -> Prop}
    (hseed : ∀ w, Shield (form0 w) -> ∃ g, meets g (form0 w))
    (hno : ∀ w g, ¬ meets g (form0 w)) :
    ∀ w, ¬ Shield (form0 w) :=
  not_shield_of_no_meet hseed hno

theorem not_shield_form1 {Gate : Type} {Shield : Nat -> Prop}
    {meets : Gate -> Nat -> Prop}
    (hseed : ∀ w, Shield (form1 w) -> ∃ g, meets g (form1 w))
    (hno : ∀ w g, ¬ meets g (form1 w)) :
    ∀ w, ¬ Shield (form1 w) :=
  not_shield_of_no_meet hseed hno

theorem not_shield_form2 {Gate : Type} {Shield : Nat -> Prop}
    {meets : Gate -> Nat -> Prop}
    (hseed : ∀ w, Shield (form2 w) -> ∃ g, meets g (form2 w))
    (hno : ∀ w g, ¬ meets g (form2 w)) :
    ∀ w, ¬ Shield (form2 w) :=
  not_shield_of_no_meet hseed hno

theorem not_shield_form4 {Gate : Type} {Shield : Nat -> Prop}
    {meets : Gate -> Nat -> Prop}
    (hseed : ∀ w, Shield (form4 w) -> ∃ g, meets g (form4 w))
    (hno : ∀ w g, ¬ meets g (form4 w)) :
    ∀ w, ¬ Shield (form4 w) :=
  not_shield_of_no_meet hseed hno

theorem not_shield_form6 {Gate : Type} {Shield : Nat -> Prop}
    {meets : Gate -> Nat -> Prop}
    (hseed : ∀ w, Shield (form6 w) -> ∃ g, meets g (form6 w))
    (hno : ∀ w g, ¬ meets g (form6 w)) :
    ∀ w, ¬ Shield (form6 w) :=
  not_shield_of_no_meet hseed hno

theorem not_shield_form8 {Gate : Type} {Shield : Nat -> Prop}
    {meets : Gate -> Nat -> Prop}
    (hseed : ∀ w, Shield (form8 w) -> ∃ g, meets g (form8 w))
    (hno : ∀ w g, ¬ meets g (form8 w)) :
    ∀ w, ¬ Shield (form8 w) :=
  not_shield_of_no_meet hseed hno


theorem slope_form0_lt : 3606947894919168 < 16231265527136256 := by decide
theorem slope_form1_lt : 6412351813189632 < 16231265527136256 := by decide
theorem slope_form2_gt : 16231265527136256 < 615585774066204672 := by decide
theorem slope_form4_gt : 16231265527136256 < 1459166279268040704 := by decide
theorem slope_form6_gt : 16231265527136256 < 23346660468288651264 := by decide
theorem slope_form8_gt : 16231265527136256 < 93386641873154605056 := by decide

/-- The six zero-meeting forms, packaged. -/
theorem zero_meeting_forms_residues (w : Nat) :
    (form0 w % 576 = 82 ∧ form0 w % 9 = 1) ∧
    (form1 w % 576 = 82 ∧ form1 w % 9 = 1) ∧
    (form2 w % 576 = 82 ∧ form2 w % 9 = 1) ∧
    (form4 w % 576 = 82 ∧ form4 w % 9 = 1) ∧
    (form6 w % 576 = 82 ∧ form6 w % 9 = 1) ∧
    (form8 w % 576 = 82 ∧ form8 w % 9 = 1) :=
  ⟨form0_residues w, form1_residues w, form2_residues w,
   form4_residues w, form6_residues w, form8_residues w⟩

end ExceptionalRayNotShieldZero

#print axioms ExceptionalRayNotShieldZero.zero_meeting_forms_residues
#print axioms ExceptionalRayNotShieldZero.not_shield_form0
#print axioms ExceptionalRayNotShieldZero.not_shield_form8
