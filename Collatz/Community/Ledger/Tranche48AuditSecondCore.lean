import Collatz.Community.Ledger.Tranche48AuditCore

namespace Tranche48AuditSecond

/- Second audit slice for tranche-48 (lean-4bd565278a9e), building on the
landed Tranche48AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
171-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    2944 + 4668 = 7612 ∧ 800 + 783 = 1583 ∧
    7612 + 6808 + 1583 + 5632 = 21635 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 2944 + 6808 + 5632 + 783 = 16167 ∧
    4668 + 800 = 5468 ∧ 16167 + 5468 = 21635 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 2944 < 21635 ∧ 3 * 4668 < 21635 ∧ 3 * 6808 < 21635 ∧ 3 * 800 < 21635 ∧ 3 * 5632 < 21635 ∧ 3 * 783 < 21635 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (36 : ℚ) / 10000 < 21635 / 5971968 ∧
    (21635 : ℚ) / 5971968 < 37 / 10000 ∧
    (9963 : ℚ) / 10000 < 5950333 / 5971968 ∧
    (5950333 : ℚ) / 5971968 < 9964 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2944 + 4668 + 6808 + 800 + 5632 + 783) :
    missing = 21635 ∧ 5971968 - missing = 5950333 ∧
    (missing : ℚ) / 5971968 < 37 / 10000 := by
  have h1 : missing = 21635 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche48AuditSecond
