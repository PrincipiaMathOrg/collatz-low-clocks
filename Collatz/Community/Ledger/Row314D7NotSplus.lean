import Collatz.Community.Ledger.Row314D7Kernel

/-! # `D` is never in `Splus` (part lean-1b81c3a4a269)

`D w = 15825768363154 + 95105071448064 w = parent (hD w)` with `hD w = 54950584594 + 330225942528 w`.
For every `w`, `¬ Row314D7Kernel.Splus (D w)`, where `Splus = Shield ∨ Safe`:

* `not_interior`: `hD w ≡ 18706 (mod 124416)` for every `w`, since the slope `2^24·3^9` is divisible by
  `124416 = 2^9·3^5`. This residue lies in none of the cells of `Row314JointInterior.Interior`, all of
  which are taken modulo divisors of `124416`. Hence `¬ Safe (D w)` by `Row314D7Kernel.safe_inside`.
* `not_foot`: no gate of `Row314FootRank.CompanionBook` meets the ray `D`. For each gate `(c, s)`,
  `aD ≢ c (mod gcd(mD, s))`, which is one `decide +kernel` pass per book. So `¬ Foot (D w)`, and
  therefore `¬ Shield (D w)` via `CarrySixShield.subset` and `RebookedFootprints.shield_foot`. -/

namespace CollatzConjecture.Row314D7NotSplus
open ThreeHeightSixGateCertificates (Form Gate Avoids)
open Row314TariffBottom (parent)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev aD : ℕ := 15825768363154
abbrev mD : ℕ := 95105071448064

def D (w : ℕ) : ℕ := aD+mD*w
def hD (w : ℕ) : ℕ := 54950584594+330225942528*w

theorem D_parent (w : ℕ) : D w = parent (hD w) := by
  show 15825768363154+95105071448064*w = 82+288*(54950584594+330225942528*w)
  omega

theorem hD_residue (w : ℕ) : hD w % 124416 = 18706 := by
  unfold hD
  omega

theorem not_interior (w : ℕ) : ¬ Row314JointInterior.Interior (hD w) := by
  have r := hD_residue w
  intro hit
  rcases hit with a|a|a
  · unfold Row314JointInterior.Part0 at a
    repeat' first | cases a | omega
  · unfold Row314JointInterior.Part1 at a
    repeat' first | cases a | omega
  · unfold Row314JointInterior.Part2 at a
    omega

theorem not_safe (w : ℕ) : ¬ Row314D7Kernel.Safe (D w) := by
  intro safe
  rw [D_parent] at safe
  exact not_interior w (Row314D7Kernel.safe_inside safe)

/-- A gate is clear of the ray `D` when the congruence `aD + mD*w ≡ c (mod s)` has no solution. -/
def clear (g : Gate) : Bool := decide (Avoids aD mD g.form.slope (g.form.constant % g.form.slope))

theorem footTest {gs : List Gate} (book : Row314FootRank.CompanionBook gs) : gs.all clear = true := by
  cases book <;> decide +kernel

theorem not_foot (w : ℕ) : ¬ Row314FootRank.Foot (D w) := by
  rintro ⟨gs, book, g, mem, eq⟩
  have ok : clear g = true := List.all_eq_true.mp (footTest book) g mem
  unfold clear at ok
  unfold D at eq
  exact avoids_at (of_decide_eq_true ok) w eq

theorem not_shield (w : ℕ) : ¬ Row314TwoFamilyIndependentFootprints.Shield (D w) := fun hit =>
  not_foot w (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset hit))

/-- `D` is outside the greatest admissible Interior extension of Shield, for every `w`. -/
theorem not_splus (w : ℕ) : ¬ Row314D7Kernel.Splus (D w) := by
  rintro (shield | safe)
  · exact not_shield w shield
  · exact not_safe w safe

#print axioms not_interior
#print axioms not_foot
#print axioms not_splus
end CollatzConjecture.Row314D7NotSplus
