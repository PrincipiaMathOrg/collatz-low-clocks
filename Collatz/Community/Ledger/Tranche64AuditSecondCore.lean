import Collatz.Community.Ledger.Tranche64AuditCore

namespace Tranche64AuditSecond

/- Second audit slice for tranche-64 (lean-863cf2dfb81d), building on the
landed Tranche64AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
209-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    2437 + 3300 = 5737 ∧ 728 + 684 = 1412 ∧
    5737 + 5405 + 1412 + 4406 = 16960 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 2437 + 5405 + 4406 + 684 = 12932 ∧
    3300 + 728 = 4028 ∧ 12932 + 4028 = 16960 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 2437 < 16960 ∧ 3 * 3300 < 16960 ∧ 3 * 5405 < 16960 ∧ 3 * 728 < 16960 ∧ 3 * 4406 < 16960 ∧ 3 * 684 < 16960 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (28 : ℚ) / 10000 < 16960 / 5971968 ∧
    (16960 : ℚ) / 5971968 < 29 / 10000 ∧
    (9971 : ℚ) / 10000 < 5955008 / 5971968 ∧
    (5955008 : ℚ) / 5971968 < 9972 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2437 + 3300 + 5405 + 728 + 4406 + 684) :
    missing = 16960 ∧ 5971968 - missing = 5955008 ∧
    (missing : ℚ) / 5971968 < 29 / 10000 := by
  have h1 : missing = 16960 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche64AuditSecond
