import Collatz.Community.Ledger.MovedCentrePerturbation

namespace CollatzConjecture.WindowGuardSmallSep

/-- Centre data at the first small-separation hit: `c_18 = 190` with odd
count `o_18 = 8`. -/
theorem centre_eighteen : shortcutStep^[18] 7570 = 190 := by decide

/-- Odd count at depth eighteen. -/
theorem oddCount_eighteen : shortcutOddCount 18 7570 = 8 := by decide

/-- The moved centre at separation `g = 2` hits the row-314 parent class:
with `j = 20`, `k = 18`, `t = 2`,
`T^18 (7570 + 9 * 2^20 * 5) ≡ 82 (mod 288)`, since
`190 + 9 * 3^8 * 2^2 * 5 ≡ 82 (mod 288)`. So the parent-class exclusion
`WindowGuard.moved_centre_not_parent` cannot be extended to separations
below five by perturbation plus centre residues alone. -/
theorem hit_k18 :
    shortcutStep^[18] (7570 + 9 * 2 ^ 20 * (2 * 2 + 1)) % 288 = 82 := by decide

/-- A smaller witness at separation two: `j = 11`, `k = 9`, `t = 0` gives
`T^9 (7570 + 9 * 2^11) = 4114 ≡ 82 (mod 288)`. -/
theorem hit_k9 :
    shortcutStep^[9] (7570 + 9 * 2 ^ 11 * (2 * 0 + 1)) % 288 = 82 := by decide

/-- The universal small-separation exclusion is false at separation two
inside the window range `j ≥ 14`, `k ≥ 1`. -/
theorem not_universal_sep_two :
    ¬ ∀ j t k : ℕ, 14 ≤ j → 1 ≤ k → j - k = 2 →
      shortcutStep^[k] (7570 + 9 * 2 ^ j * (2 * t + 1)) % 288 ≠ 82 := by
  intro h
  exact (h 20 2 18 (by norm_num) (by norm_num) (by norm_num)) hit_k18

#print axioms centre_eighteen
#print axioms oddCount_eighteen
#print axioms hit_k18
#print axioms hit_k9
#print axioms not_universal_sep_two

end CollatzConjecture.WindowGuardSmallSep
