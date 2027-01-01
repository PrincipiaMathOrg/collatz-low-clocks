import Collatz.Community.Ledger.Tranche59AuditCore

namespace Tranche59AuditSecond

/- Second audit slice for tranche-59 (lean-8e75ca1595c3), building on the
landed Tranche59AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
203-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    2524 + 3340 = 5864 ∧ 728 + 702 = 1430 ∧
    5864 + 5612 + 1430 + 4568 = 17474 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 2524 + 5612 + 4568 + 702 = 13406 ∧
    3340 + 728 = 4068 ∧ 13406 + 4068 = 17474 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 2524 < 17474 ∧ 3 * 3340 < 17474 ∧ 3 * 5612 < 17474 ∧ 3 * 728 < 17474 ∧ 3 * 4568 < 17474 ∧ 3 * 702 < 17474 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (29 : ℚ) / 10000 < 17474 / 5971968 ∧
    (17474 : ℚ) / 5971968 < 30 / 10000 ∧
    (9970 : ℚ) / 10000 < 5954494 / 5971968 ∧
    (5954494 : ℚ) / 5971968 < 9971 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2524 + 3340 + 5612 + 728 + 4568 + 702) :
    missing = 17474 ∧ 5971968 - missing = 5954494 ∧
    (missing : ℚ) / 5971968 < 30 / 10000 := by
  have h1 : missing = 17474 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche59AuditSecond
