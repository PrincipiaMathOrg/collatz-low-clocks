import Collatz.Community.Ledger.Tranche51AuditCore

namespace Tranche55Audit

/-- Exact audit of the tranche-55 band figures (n-e608699df5):
mod-36 missing counts sum to the stated 18840, complement over
`L = 5971968` is 5953128, exact density `5953128 / 5971968`
= 0.9968452610596708, NOT the stated 0.9952678915895061, which
equals `1 - (3 * 18840 / 2) / 5971968` (missing count scaled by
3/2, same pattern as tranches 43, 45, 47, 48, 49, 51, 58). The
199-template cover and per-template validity remain unproved;
per the critic steer this is a census row, not a chain to an
open step. -/
theorem counts_sum :
    2649 + 4332 + 5681 + 728 + 4730 + 720 = 18840 := by norm_num

theorem complement : 5971968 - 18840 = 5953128 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5953128 / 5971968 ∧
    (5953128 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 18840 / 5971968 = 5953128 / 5971968 := by
  norm_num

theorem stated_density_scaled :
    (1 : ℚ) - (3 * 18840 / 2) / 5971968 < 5953128 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 18840) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 18840) ∧
    5971968 - 18840 = 5953128 :=
  ⟨hP, complement⟩

end Tranche55Audit
