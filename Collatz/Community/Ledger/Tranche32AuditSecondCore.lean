import Collatz.Community.Ledger.Tranche32AuditCore

namespace Tranche32AuditSecond

/- Second audit slice for tranche-32 (lean-de8094746a0c), building on the
landed Tranche32AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
104-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    1651 + 1392 = 3043 ∧ 232 + 279 = 511 ∧
    3043 + 2277 + 511 + 2494 = 8325 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 1651 + 2277 + 2494 + 279 = 6701 ∧
    1392 + 232 = 1624 ∧ 6701 + 1624 = 8325 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 1651 < 8325 ∧ 3 * 1392 < 8325 ∧ 3 * 2277 < 8325 ∧ 3 * 232 < 8325 ∧ 3 * 2494 < 8325 ∧ 3 * 279 < 8325 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (13 : ℚ) / 10000 < 8325 / 5971968 ∧
    (8325 : ℚ) / 5971968 < 14 / 10000 ∧
    (9986 : ℚ) / 10000 < 5963643 / 5971968 ∧
    (5963643 : ℚ) / 5971968 < 9987 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 1651 + 1392 + 2277 + 232 + 2494 + 279) :
    missing = 8325 ∧ 5971968 - missing = 5963643 ∧
    (missing : ℚ) / 5971968 < 14 / 10000 := by
  have h1 : missing = 8325 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche32AuditSecond
