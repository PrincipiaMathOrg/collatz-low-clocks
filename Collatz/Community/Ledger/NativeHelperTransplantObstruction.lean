import Mathlib

namespace CollatzConjecture.NativeHelperTransplantObstruction

open Finset

/-- The B24 form-level price predicate from the part statement, with the
exact integer thresholds. -/
def PricePass (a s : ℕ) : Prop :=
  a < 2 ^ 30 * 115384843080080722 ∧
    s ≤ 2 ^ 30 * 2495937495082991616

/-- Portfolio partition: of `455` native helpers, if exactly `125` pass
the B24 price predicate then exactly `330` fail it. The portfolio count
and the passing count are explicit hypotheses pinned from the part
statement; the payload enumeration itself is not asserted here. -/
theorem fail_count {ι : Type*} [DecidableEq ι] (helpers pass : Finset ι)
    (hpass : pass ⊆ helpers)
    (hhelpers : helpers.card = 455)
    (hpasscard : pass.card = 125) :
    (helpers \ pass).card = 330 := by
  rw [Finset.card_sdiff_of_subset hpass, hhelpers, hpasscard]

/-- The price-passing proportion is exactly `25/91`, hence below one
third; the failing proportion is above two thirds. -/
theorem pass_proportion :
    (125 : ℝ) / 455 = 25 / 91 ∧ (25 : ℝ) / 91 < 1 / 3 ∧
      (2 : ℝ) / 3 < 330 / 455 := by
  norm_num

/-- Endpoint-incidence obstruction: if no native leaf endpoint equals
either B24 root endpoint, then no native helper/leaf pair can pay a leaf
by endpoint incidence. The absence of incidence is an explicit
hypothesis; this is the logical consequence used by the negative
control. -/
theorem no_native_reuse {helper leaf endpoint : Type*}
    (incidence : helper → leaf → endpoint)
    (root₁ root₂ : endpoint)
    (hno : ∀ h l, incidence h l ≠ root₁ ∧ incidence h l ≠ root₂) :
    ¬ ∃ h l, incidence h l = root₁ ∨ incidence h l = root₂ := by
  rintro ⟨h, l, hroot | hroot⟩
  · exact (hno h l).1 hroot
  · exact (hno h l).2 hroot

/-- Combined negative-control statement: a cover that requires a native
endpoint incidence at either root is impossible under the no-incidence
hypothesis, regardless of the `125` price-passing helpers. Regenerated
helper forms (or another mechanism) are therefore necessary within this
model. -/
theorem cover_requires_regeneration {helper leaf endpoint : Type*}
    (incidence : helper → leaf → endpoint)
    (root₁ root₂ : endpoint)
    (hno : ∀ h l, incidence h l ≠ root₁ ∧ incidence h l ≠ root₂)
    (hcover : ∃ h l, incidence h l = root₁ ∨ incidence h l = root₂) :
    False :=
  no_native_reuse incidence root₁ root₂ hno hcover

end CollatzConjecture.NativeHelperTransplantObstruction
