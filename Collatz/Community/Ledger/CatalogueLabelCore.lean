import Mathlib

/- Catalogue helpers: label arithmetic slice.
Staged slice of lean-07f1ac5fe5b7, deepening CatalogueCheckerCore.
Concrete labels, checker rerun and certified mass are NOT established
here. This file proves further arithmetic of the label family
2098 + 2304k: residues mod 9, 64 and 128, residue mod 2304, evenness,
lower bound, strict monotonicity, and no label strictly between
consecutive labels. Collatz is not proved; neither open step
(noDivergentOrbit, noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.CatalogueLabelCore

/-- Labels are 1 modulo 9. -/
theorem label_mod_9 (k : ℕ) : (2098 + 2304 * k) % 9 = 1 := by omega

/-- Labels are 50 modulo 64. -/
theorem label_mod_64 (k : ℕ) : (2098 + 2304 * k) % 64 = 50 := by omega

/-- Labels are 50 modulo 128. -/
theorem label_mod_128 (k : ℕ) : (2098 + 2304 * k) % 128 = 50 := by omega

/-- Labels are 2098 modulo 2304. -/
theorem label_mod_2304 (k : ℕ) : (2098 + 2304 * k) % 2304 = 2098 := by
  omega

/-- Labels are even. -/
theorem label_even (k : ℕ) : Even (2098 + 2304 * k) := by
  exact ⟨1049 + 1152 * k, by ring⟩

/-- Labels exceed 2000. -/
theorem label_gt (k : ℕ) : 2000 < 2098 + 2304 * k := by omega

/-- Labels strictly increase with the index. -/
theorem label_strictMono {k l : ℕ} (h : k < l) :
    2098 + 2304 * k < 2098 + 2304 * l := by omega

/-- No label lies strictly between consecutive labels. -/
theorem no_label_between {k l : ℕ}
    (h1 : 2098 + 2304 * k < 2098 + 2304 * l)
    (h2 : 2098 + 2304 * l < 2098 + 2304 * (k + 1)) :
    False := by omega

end CollatzConjecture.CatalogueLabelCore
