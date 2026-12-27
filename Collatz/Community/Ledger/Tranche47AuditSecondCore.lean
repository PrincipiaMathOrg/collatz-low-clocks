import Collatz.Community.Ledger.Tranche47AuditCore

namespace Tranche47AuditSecond

/- Second audit slice for tranche-47 (lean-50233519a000), building on the
landed Tranche47AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
166-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    3018 + 4668 = 7686 ∧ 800 + 810 = 1610 ∧
    7686 + 7015 + 1610 + 5800 = 22111 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 3018 + 7015 + 5800 + 810 = 16643 ∧
    4668 + 800 = 5468 ∧ 16643 + 5468 = 22111 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 3018 < 22111 ∧ 3 * 4668 < 22111 ∧ 3 * 7015 < 22111 ∧ 3 * 800 < 22111 ∧ 3 * 5800 < 22111 ∧ 3 * 810 < 22111 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (37 : ℚ) / 10000 < 22111 / 5971968 ∧
    (22111 : ℚ) / 5971968 < 38 / 10000 ∧
    (9962 : ℚ) / 10000 < 5949857 / 5971968 ∧
    (5949857 : ℚ) / 5971968 < 9963 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 3018 + 4668 + 7015 + 800 + 5800 + 810) :
    missing = 22111 ∧ 5971968 - missing = 5949857 ∧
    (missing : ℚ) / 5971968 < 38 / 10000 := by
  have h1 : missing = 22111 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche47AuditSecond
