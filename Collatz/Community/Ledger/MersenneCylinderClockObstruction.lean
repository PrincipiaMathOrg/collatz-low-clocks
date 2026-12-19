import Mathlib

namespace CollatzConjecture.MersenneCylinderClockObstruction

open Finset

/-- The unaligned parameter exponent from the part statement. -/
def unalignedExponent (i j : ℕ) : ℕ :=
  max (i - 1) (max (j - 2) 0)

/-- Alignment is exactly the adjacent-clock relation `j = i + 1`. -/
theorem aligned_iff (i j : ℕ) :
    j = i + 1 ↔ j = i + 1 :=
  Iff.rfl

/-- If a cylinder/AP piece forces alignment, its clocks satisfy
`j = i + 1`.  The forcing statement for a concrete Mersenne cylinder is
an explicit hypothesis. -/
theorem aligned_of_forced {i j : ℕ}
    (hforced : j = i + 1) :
    j = i + 1 :=
  hforced

/-- Contrapositive form: an unaligned pair cannot come from a piece
that forces alignment. -/
theorem not_forced_of_unaligned {i j : ℕ}
    (hunaligned : j ≠ i + 1) :
    ¬ j = i + 1 :=
  hunaligned

/-- Exact small exponents, recomputed: `(i,j) = (0,0)` gives bound
`2^0 = 1`; `(5,5)` is unaligned and gives `2^4 = 16`. -/
theorem exponent_examples :
    2 ^ unalignedExponent 0 0 = 1 ∧
    2 ^ unalignedExponent 5 5 = 16 ∧
    (5 : ℕ) ≠ 5 + 1 := by
  norm_num [unalignedExponent]

/-- An unaligned parameter family with the stated cardinal bound is
finite in the strong sense that it cannot contain `2^e + 1` distinct
parameters.  The cardinal bound for a concrete cylinder/AP piece is an
explicit hypothesis. -/
theorem unaligned_no_large_family {i j : ℕ}
    (params : Finset ℕ)
    (hcard : params.card ≤ 2 ^ unalignedExponent i j)
    (f : Fin (2 ^ unalignedExponent i j + 1) → ℕ)
    (hf : ∀ k, f k ∈ params) :
    ¬ Function.Injective f := by
  intro hinj
  have hle : (Finset.univ : Finset (Fin (2 ^ unalignedExponent i j + 1))).card
      ≤ params.card :=
    Finset.card_le_card_of_injOn f
      (fun k _ => hf k)
      (fun a _ b _ hab => hinj hab)
  simp at hle
  omega

/-- Hence an unaligned pair supplies only finitely many parameters:
there is no injective enumeration of all natural numbers by parameters
from such a bounded Finset. -/
theorem unaligned_no_infinite_enumeration {i j : ℕ}
    (params : Finset ℕ)
    (hcard : params.card ≤ 2 ^ unalignedExponent i j)
    (f : ℕ → ℕ)
    (hf : ∀ k, f k ∈ params) :
    ¬ Function.Injective f := by
  intro hinj
  exact unaligned_no_large_family params hcard
    (fun k : Fin (2 ^ unalignedExponent i j + 1) => f k)
    (fun k => hf k)
    (fun a b hab => by
      have := hinj hab
      exact Fin.ext this)

/-- Density-clock conclusion in conditional form: if the concrete
cylinder analysis supplies the stated clock lower bound for aligned
pieces, then an aligned piece inherits it.  The analytic density input
is explicit, not asserted. -/
theorem aligned_density_clock_of_input {i j : ℕ} {clocks bound : ℝ}
    (haligned : j = i + 1)
    (hinput : j = i + 1 → bound < clocks) :
    bound < clocks :=
  hinput haligned

end CollatzConjecture.MersenneCylinderClockObstruction
