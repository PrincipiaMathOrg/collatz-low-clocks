import Collatz.Community.Ledger.Tranche55AuditCore

namespace Tranche55AuditSecond

/- Second audit slice for tranche-55 (lean-1c72f8738ed3), building on the
landed Tranche55AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
199-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    2649 + 4332 = 6981 ∧ 728 + 720 = 1448 ∧
    6981 + 5681 + 1448 + 4730 = 18840 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 2649 + 5681 + 4730 + 720 = 13780 ∧
    4332 + 728 = 5060 ∧ 13780 + 5060 = 18840 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 2649 < 18840 ∧ 3 * 4332 < 18840 ∧ 3 * 5681 < 18840 ∧ 3 * 728 < 18840 ∧ 3 * 4730 < 18840 ∧ 3 * 720 < 18840 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (31 : ℚ) / 10000 < 18840 / 5971968 ∧
    (18840 : ℚ) / 5971968 < 32 / 10000 ∧
    (9968 : ℚ) / 10000 < 5953128 / 5971968 ∧
    (5953128 : ℚ) / 5971968 < 9969 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2649 + 4332 + 5681 + 728 + 4730 + 720) :
    missing = 18840 ∧ 5971968 - missing = 5953128 ∧
    (missing : ℚ) / 5971968 < 32 / 10000 := by
  have h1 : missing = 18840 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche55AuditSecond
