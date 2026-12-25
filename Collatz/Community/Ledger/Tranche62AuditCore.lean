import Collatz.Community.Ledger.Tranche32AuditCore

namespace Tranche62Audit

/-- Exact audit of the tranche-62 band figures (n-7b789e37a2):
mod-36 missing counts sum to the stated 17116, complement over
`L = 5971968` is 5954852, exact density `5954852 / 5971968`
= 0.9971339431155692, NOT the stated 0.9957009146733539, which
equals `1 - (3 * 17116 / 2) / 5971968` (missing count scaled by
3/2, same pattern as tranches 32, 43, 45, 47, 48, 49, 51, 55,
58, 59). The 207-template cover and per-template validity
remain unproved; per the critic steer this is a census row,
not a chain to an open step. -/
theorem counts_sum :
    2437 + 3300 + 5543 + 728 + 4406 + 702 = 17116 := by norm_num

theorem complement : 5971968 - 17116 = 5954852 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5954852 / 5971968 ∧
    (5954852 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 17116 / 5971968 = 5954852 / 5971968 := by
  norm_num

theorem stated_density_scaled :
    (1 : ℚ) - (3 * 17116 / 2) / 5971968 < 5954852 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 17116) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 17116) ∧
    5971968 - 17116 = 5954852 :=
  ⟨hP, complement⟩

end Tranche62Audit
