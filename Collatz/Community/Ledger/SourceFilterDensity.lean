import Mathlib.Tactic

namespace SourceFilterDensity

open Finset

/-- Exactly one residue class mod `N` equals a given residue `a < N`. -/
theorem card_single_residue (N a : ℕ) (ha : a < N) :
    (Finset.univ.filter (fun x : Fin N => x.val = a)).card = 1 := by
  have : Finset.univ.filter (fun x : Fin N => x.val = a) = {⟨a, ha⟩} := by
    ext x
    simp [Fin.ext_iff]
  rw [this]
  simp

/-- The Source class `B ≡ 82 (mod 576)` is one of the `576` residue
classes: density `1 / 576`. -/
theorem source_density :
    ((Finset.univ.filter (fun x : Fin 576 => x.val = 82)).card : ℚ) / 576
      = 1 / 576 := by
  rw [card_single_residue 576 82 (by norm_num)]
  norm_num

/-- Residual parents `B = 82 + 288h` with even `h` lie in the Source
class `82 mod 576`; with odd `h` they lie in class `370 mod 576`. -/
theorem residual_even_source (h : ℕ) (hh : Even h) :
    (82 + 288 * h) % 576 = 82 := by
  obtain ⟨k, rfl⟩ := hh
  have : 82 + 288 * (k + k) = 82 + 576 * k := by ring
  rw [this]
  omega

theorem residual_odd_class (h : ℕ) (hh : Odd h) :
    (82 + 288 * h) % 576 = 370 := by
  obtain ⟨k, rfl⟩ := hh
  have : 82 + 288 * (2 * k + 1) = 370 + 576 * k := by ring
  rw [this]
  omega

/-- Denominator inflation: in a window of `576 * k` residues containing
`k` Source-class residues, a merged count `m` has Source-filtered rate
`m / k`, which is exactly `576` times the all-residue rate
`m / (576 * k)`.  Comparing a filtered rate against an unfiltered
denominator therefore inflates/deflates by the exact factor `576`. -/
theorem filtered_rate_inflation (m k : ℚ) (hk : k ≠ 0) :
    m / k = 576 * (m / (576 * k)) := by
  field_simp

/-- The unfiltered rate is the filtered rate divided by `576`. -/
theorem unfiltered_rate (m k : ℚ) (hk : k ≠ 0) :
    m / (576 * k) = (m / k) / 576 := by
  field_simp

end SourceFilterDensity
