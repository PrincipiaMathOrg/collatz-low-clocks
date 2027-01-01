import Collatz.Community.Ledger.Tranche65AuditCore

namespace Tranche65AuditSecond

/- Second audit slice for tranche-65 (lean-b6a4774479da), building on the
landed Tranche65AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
210-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    2411 + 3300 = 5711 ∧ 728 + 684 = 1412 ∧
    5711 + 5405 + 1412 + 4352 = 16880 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 2411 + 5405 + 4352 + 684 = 12852 ∧
    3300 + 728 = 4028 ∧ 12852 + 4028 = 16880 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 2411 < 16880 ∧ 3 * 3300 < 16880 ∧ 3 * 5405 < 16880 ∧ 3 * 728 < 16880 ∧ 3 * 4352 < 16880 ∧ 3 * 684 < 16880 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (28 : ℚ) / 10000 < 16880 / 5971968 ∧
    (16880 : ℚ) / 5971968 < 29 / 10000 ∧
    (9971 : ℚ) / 10000 < 5955088 / 5971968 ∧
    (5955088 : ℚ) / 5971968 < 9972 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2411 + 3300 + 5405 + 728 + 4352 + 684) :
    missing = 16880 ∧ 5971968 - missing = 5955088 ∧
    (missing : ℚ) / 5971968 < 29 / 10000 := by
  have h1 : missing = 16880 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche65AuditSecond
