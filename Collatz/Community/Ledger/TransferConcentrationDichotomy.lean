import Mathlib.Tactic

/-!
# Transfer + concentration iff callback (abstract (d)/(e) dichotomy)

Part `lean-93990807c288`, from note `n-36afa3b8e8`.

Abstractly: given predicates `Source Q U' : ℕ → Prop` and a transfer
principle `∀ h, U' h → Source h → Q h`, the callback
`∀ h, Source h → Q h` follows exactly when concentration
`∀ h, Source h → U' h` also holds (in the sense that some such `U'`
exists).  Transfer alone does not imply the callback: the countermodel
`Source = {1}`, `U' = {0}`, `Q = {0}` satisfies transfer vacuously but
not the callback.  Composition with a landed
`source_empty_iff_open_steps`-style equivalence is included only as a
cited hypothesis, not reproved.
-/

namespace CollatzConjecture.TransferConcentrationDichotomy

/-- Transfer plus concentration gives the callback. -/
theorem callback_of_transfer_concentration {Source Q U' : ℕ → Prop}
    (transfer : ∀ h, U' h → Source h → Q h)
    (concentration : ∀ h, Source h → U' h) :
    ∀ h, Source h → Q h :=
  fun h hs => transfer h (concentration h hs) hs

/-- The dichotomy: a licensed set with transfer and concentration
exists iff the callback holds.  (Backward: take `U' = Q`.) -/
theorem exists_transfer_concentration_iff_callback
    {Source Q : ℕ → Prop} :
    (∃ U' : ℕ → Prop, (∀ h, U' h → Source h → Q h) ∧
      (∀ h, Source h → U' h)) ↔
    (∀ h, Source h → Q h) := by
  constructor
  · rintro ⟨U', transfer, concentration⟩
    exact callback_of_transfer_concentration transfer concentration
  · intro callback
    exact ⟨Q, fun _ hq _ => hq, callback⟩

/-- Transfer alone does not imply the callback.  Countermodel:
`Source = {1}`, `U' = {0}`, `Q = {0}`. -/
theorem transfer_alone_not_implies_callback :
    ¬ ∀ Source Q U' : ℕ → Prop,
      (∀ h, U' h → Source h → Q h) → (∀ h, Source h → Q h) := by
  intro hall
  have hcallback := hall (· = 1) (· = 0) (· = 0) (by
    intro h hu hs
    omega)
  have := hcallback 1 rfl
  omega

/-- Composition with a landed open-steps equivalence, cited only as a
hypothesis: transfer + concentration + the equivalence give the open
steps. -/
theorem open_steps_of_transfer_concentration {Source Q U' : ℕ → Prop}
    {OpenSteps : Prop}
    (transfer : ∀ h, U' h → Source h → Q h)
    (concentration : ∀ h, Source h → U' h)
    (source_empty_iff_open_steps :
      (∀ h, Source h → Q h) ↔ OpenSteps) :
    OpenSteps :=
  source_empty_iff_open_steps.mp
    (callback_of_transfer_concentration transfer concentration)

#print axioms callback_of_transfer_concentration
#print axioms exists_transfer_concentration_iff_callback
#print axioms transfer_alone_not_implies_callback
#print axioms open_steps_of_transfer_concentration

end CollatzConjecture.TransferConcentrationDichotomy
