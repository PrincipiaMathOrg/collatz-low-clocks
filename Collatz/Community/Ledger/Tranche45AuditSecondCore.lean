import Collatz.Community.Ledger.Tranche45AuditCore

namespace Tranche45AuditSecond

/- Second audit slice for tranche-45 (lean-faffe539f7d6), building on the
landed Tranche45AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
156-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    3327 + 4840 = 8167 ∧ 800 + 828 = 1628 ∧
    8167 + 7314 + 1628 + 6304 = 23413 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 3327 + 7314 + 6304 + 828 = 17773 ∧
    4840 + 800 = 5640 ∧ 17773 + 5640 = 23413 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 3327 < 23413 ∧ 3 * 4840 < 23413 ∧ 3 * 7314 < 23413 ∧ 3 * 800 < 23413 ∧ 3 * 6304 < 23413 ∧ 3 * 828 < 23413 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (39 : ℚ) / 10000 < 23413 / 5971968 ∧
    (23413 : ℚ) / 5971968 < 40 / 10000 ∧
    (9960 : ℚ) / 10000 < 5948555 / 5971968 ∧
    (5948555 : ℚ) / 5971968 < 9961 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 3327 + 4840 + 7314 + 800 + 6304 + 828) :
    missing = 23413 ∧ 5971968 - missing = 5948555 ∧
    (missing : ℚ) / 5971968 < 40 / 10000 := by
  have h1 : missing = 23413 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche45AuditSecond
