import Collatz.Community.Ledger.Tranche62AuditCore

namespace Tranche62AuditSecond

/- Second audit slice for tranche-62 (lean-bb3f303eae22), building on the
landed Tranche62AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
207-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    2437 + 3300 = 5737 ∧ 728 + 702 = 1430 ∧
    5737 + 5543 + 1430 + 4406 = 17116 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 2437 + 5543 + 4406 + 702 = 13088 ∧
    3300 + 728 = 4028 ∧ 13088 + 4028 = 17116 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 2437 < 17116 ∧ 3 * 3300 < 17116 ∧ 3 * 5543 < 17116 ∧ 3 * 728 < 17116 ∧ 3 * 4406 < 17116 ∧ 3 * 702 < 17116 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (28 : ℚ) / 10000 < 17116 / 5971968 ∧
    (17116 : ℚ) / 5971968 < 29 / 10000 ∧
    (9971 : ℚ) / 10000 < 5954852 / 5971968 ∧
    (5954852 : ℚ) / 5971968 < 9972 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2437 + 3300 + 5543 + 728 + 4406 + 702) :
    missing = 17116 ∧ 5971968 - missing = 5954852 ∧
    (missing : ℚ) / 5971968 < 29 / 10000 := by
  have h1 : missing = 17116 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche62AuditSecond
