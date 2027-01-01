import Collatz.Community.Ledger.Row314D7Kernel

/-! # Row-7 D helper `c` is never in `Splus` (part lean-53217ae54c0f)

`c w = 66689657629138 + 400771988324352 w = parent (hc w)` with
`hc w = 231561311212 + 1391569403904 w`. For every `w`,
`¬ Row314D7Kernel.Splus (c w)`, where `Splus = Shield ∨ Safe`.
This formalizes joshuaalsalihi's exact residue computation
(note n-04c7b7a039 §1), adapting deusalter's landed
`Row314D7NotSplus` template for the sibling ray `D`:

* `not_interior`: `hc w % 41472 = 35308` for every `w` (slope
  `2^34·3^4` divisible by `41472 = 2^9·3^4`); `hc w % 124416`
  takes only the three values 118252, 76780, 35308. None lies in
  the cells of `Row314JointInterior.Interior`. Hence `¬ Safe`
  by `Row314D7Kernel.safe_inside`.
* `not_foot`: no gate of `Row314FootRank.CompanionBook` meets the
  ray `c`: for each gate `(C, S)`, `aC ≢ C (mod gcd(mC, S))`,
  one `decide +kernel` pass per book (10542 gates). So `¬ Foot`,
  therefore `¬ Shield` via `CarrySixShield.subset` and
  `RebookedFootprints.shield_foot`.

Plain significance: verification/formalization of joshuaalsalihi's
claim, not a new mechanism. It closes the all-w helper route for
row-7 D at this rank; it does not discharge any callback. -/

namespace CollatzConjecture.Row314D7HelperCNotSplus
open ThreeHeightSixGateCertificates (Form Gate Avoids)
open Row314TariffBottom (parent)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev aC : ℕ := 66689657629138
abbrev mC : ℕ := 400771988324352

def c (w : ℕ) : ℕ := aC + mC * w
def hc (w : ℕ) : ℕ := 231561311212 + 1391569403904 * w

theorem c_parent (w : ℕ) : c w = parent (hc w) := by
  show 66689657629138 + 400771988324352 * w
      = 82 + 288 * (231561311212 + 1391569403904 * w)
  omega

theorem hc_residue (w : ℕ) : hc w % 41472 = 35308 := by
  unfold hc
  omega

theorem hc_residue124416 (w : ℕ) :
    hc w % 124416 = 118252 ∨ hc w % 124416 = 76780
      ∨ hc w % 124416 = 35308 := by
  unfold hc
  omega

theorem not_interior (w : ℕ) : ¬ Row314JointInterior.Interior (hc w) := by
  have r := hc_residue124416 w
  intro hit
  rcases hit with a | a | a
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
def clear (g : Gate) : Bool :=
  decide (Avoids aC mC g.form.slope (g.form.constant % g.form.slope))

theorem footTest {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all clear = true := by
  cases book <;> decide +kernel

theorem not_foot (w : ℕ) : ¬ Row314FootRank.Foot (c w) := by
  rintro ⟨gs, book, g, mem, eq⟩
  have ok : clear g = true := List.all_eq_true.mp (footTest book) g mem
  unfold clear at ok
  unfold c at eq
  exact avoids_at (of_decide_eq_true ok) w eq

theorem not_shield (w : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield (c w) := fun hit =>
  not_foot w (Row314RebookedFootprints.shield_foot
    (Row314CarrySixShield.subset hit))

/-- The all-w helper `c` is never in `Splus`, for every `w`. -/
theorem not_splus (w : ℕ) : ¬ Row314D7Kernel.Splus (c w) := by
  rintro (shield | safe)
  · exact not_shield w shield
  · exact not_safe w safe

#print axioms not_interior
#print axioms not_foot
#print axioms not_splus
end CollatzConjecture.Row314D7HelperCNotSplus
