import Collatz.Community.Ledger.Row314D7Kernel

/-! # The row-7 helper `c` is never in `Splus` (part lean-53217ae54c0f)

`c w = 66689657629138 + 400771988324352 w = parent (hc w)`, where
`hc w = 231561311212 + 1391569403904 w`.
For every `w` we prove `¬ Row314D7Kernel.Splus (c w)`. Recall `Splus = Shield ∨ Safe`.

* `not_interior`: the index satisfies `hc w ≡ 35308 (mod 41472)` for every `w`, because the slope is
  `1391569403904 = 33554432·41472`. Modulo `124416` the index is one of 35308, 76780 and 118252.
  Every cell of `Row314JointInterior.Interior` is a residue modulo 4608, 13824, 41472 or 124416,
  and each of these moduli either divides 41472 or is 3·41472. No cell is compatible with
  `35308 (mod 41472)`, so `¬ Safe (c w)` follows from `Row314D7Kernel.safe_inside`.
* `not_foot`: no gate of `Row314FootRank.CompanionBook` meets the ray `c`. For every gate `(C, S)`
  we have `66689657629138 ≢ C (mod gcd(400771988324352, S))`, which takes one `decide +kernel` pass
  per book. Hence `¬ Foot (c w)`, and so `¬ Shield (c w)`.

Together with `Row314D7NotSplus.not_splus` for `D`, this closes the all-`w` straight-helper route on
`Row314D7Kernel.weight L`. The row-7 family needs the `c2`/Safe route or another helper. -/

namespace CollatzConjecture.Row314D7HelperNotSplus
open ThreeHeightSixGateCertificates (Form Gate Avoids)
open Row314TariffBottom (parent)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev aC : ℕ := 66689657629138
abbrev mC : ℕ := 400771988324352

def c (w : ℕ) : ℕ := aC+mC*w
def hc (w : ℕ) : ℕ := 231561311212+1391569403904*w

theorem c_parent (w : ℕ) : c w = parent (hc w) := by
  show 66689657629138+400771988324352*w = 82+288*(231561311212+1391569403904*w)
  omega

theorem hc_residue (w : ℕ) : hc w % 41472 = 35308 := by
  unfold hc
  omega

theorem not_interior (w : ℕ) : ¬ Row314JointInterior.Interior (hc w) := by
  have r := hc_residue w
  intro hit
  rcases hit with a|a|a
  · unfold Row314JointInterior.Part0 at a
    repeat' first | cases a | omega
  · unfold Row314JointInterior.Part1 at a
    repeat' first | cases a | omega
  · unfold Row314JointInterior.Part2 at a
    omega

theorem not_safe (w : ℕ) : ¬ Row314D7Kernel.Safe (c w) := by
  intro safe
  rw [c_parent] at safe
  exact not_interior w (Row314D7Kernel.safe_inside safe)

/-- A gate is clear of the ray `c` when `aC + mC*w ≡ C (mod S)` has no solution. -/
def clear (g : Gate) : Bool := decide (Avoids aC mC g.form.slope (g.form.constant % g.form.slope))

theorem footTest {gs : List Gate} (book : Row314FootRank.CompanionBook gs) : gs.all clear = true := by
  cases book <;> decide +kernel

theorem not_foot (w : ℕ) : ¬ Row314FootRank.Foot (c w) := by
  rintro ⟨gs, book, g, mem, eq⟩
  have ok : clear g = true := List.all_eq_true.mp (footTest book) g mem
  unfold clear at ok
  unfold c at eq
  exact avoids_at (of_decide_eq_true ok) w eq

theorem not_shield (w : ℕ) : ¬ Row314TwoFamilyIndependentFootprints.Shield (c w) := fun hit =>
  not_foot w (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset hit))

/-- The straight helper `c` lies outside `Splus` for every `w`. -/
theorem not_splus (w : ℕ) : ¬ Row314D7Kernel.Splus (c w) := by
  rintro (shield | safe)
  · exact not_shield w shield
  · exact not_safe w safe

#print axioms not_interior
#print axioms not_foot
#print axioms not_splus
end CollatzConjecture.Row314D7HelperNotSplus
