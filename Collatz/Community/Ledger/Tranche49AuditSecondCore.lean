import Collatz.Community.Ledger.Tranche49AuditCore

namespace Tranche49AuditSecond

/- Second audit slice for tranche-49 (lean-00c3cd43c566), building on the
landed Tranche49AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
179-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    2874 + 4572 = 7446 ∧ 800 + 756 = 1556 ∧
    7446 + 6417 + 1556 + 5464 = 20883 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 2874 + 6417 + 5464 + 756 = 15511 ∧
    4572 + 800 = 5372 ∧ 15511 + 5372 = 20883 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 2874 < 20883 ∧ 3 * 4572 < 20883 ∧ 3 * 6417 < 20883 ∧ 3 * 800 < 20883 ∧ 3 * 5464 < 20883 ∧ 3 * 756 < 20883 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (34 : ℚ) / 10000 < 20883 / 5971968 ∧
    (20883 : ℚ) / 5971968 < 35 / 10000 ∧
    (9965 : ℚ) / 10000 < 5951085 / 5971968 ∧
    (5951085 : ℚ) / 5971968 < 9966 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2874 + 4572 + 6417 + 800 + 5464 + 756) :
    missing = 20883 ∧ 5971968 - missing = 5951085 ∧
    (missing : ℚ) / 5971968 < 35 / 10000 := by
  have h1 : missing = 20883 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche49AuditSecond
