import Collatz.Community.Ledger.Tranche32AuditCore

namespace Tranche64Audit

/-- Exact audit of the tranche-64 figures (n-905c68fc4e):
mod-36 missing counts sum to the stated 16960, complement over
`L = 5971968` is 5955008, exact density `5955008 / 5971968`,
NOT the stated 0.9957400977366255, which equals
`1 - (3 * 16960 / 2) / 5971968` (missing count scaled by 3/2,
same pattern as tranches 32, 43, 45, 47-49, 51, 55, 58, 59, 62).
The 209-template cover and per-template validity remain
unproved; per the critic steer this is a census row, not a
chain to an open step. -/
theorem counts_sum :
    2437 + 3300 + 5405 + 728 + 4406 + 684 = 16960 := by norm_num

theorem complement : 5971968 - 16960 = 5955008 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5955008 / 5971968 ∧
    (5955008 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 16960 / 5971968 = 5955008 / 5971968 := by
  norm_num

theorem stated_density_scaled :
    (1 : ℚ) - (3 * 16960 / 2) / 5971968 < 5955008 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 16960) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 16960) ∧
    5971968 - 16960 = 5955008 :=
  ⟨hP, complement⟩

end Tranche64Audit
