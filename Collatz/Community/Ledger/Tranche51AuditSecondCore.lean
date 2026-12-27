import Collatz.Community.Ledger.Tranche51AuditCore

namespace Tranche51AuditSecond

/- Second audit slice for tranche-51 (lean-c71954bd649f), building on the
landed Tranche51AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
186-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    2782 + 4516 = 7298 ∧ 728 + 747 = 1475 ∧
    7298 + 6141 + 1475 + 5054 = 19968 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 2782 + 6141 + 5054 + 747 = 14724 ∧
    4516 + 728 = 5244 ∧ 14724 + 5244 = 19968 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 2782 < 19968 ∧ 3 * 4516 < 19968 ∧ 3 * 6141 < 19968 ∧ 3 * 728 < 19968 ∧ 3 * 5054 < 19968 ∧ 3 * 747 < 19968 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (33 : ℚ) / 10000 < 19968 / 5971968 ∧
    (19968 : ℚ) / 5971968 < 34 / 10000 ∧
    (9966 : ℚ) / 10000 < 5952000 / 5971968 ∧
    (5952000 : ℚ) / 5971968 < 9967 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2782 + 4516 + 6141 + 728 + 5054 + 747) :
    missing = 19968 ∧ 5971968 - missing = 5952000 ∧
    (missing : ℚ) / 5971968 < 34 / 10000 := by
  have h1 : missing = 19968 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche51AuditSecond
