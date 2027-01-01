import Collatz.Community.Ledger.Tranche48AuditCore

namespace Tranche49Audit

/-- Exact audit of the tranche-49 band figures (n-8716d356eb):
mod-36 missing counts sum to the stated 20883, complement over
`L = 5971968` is 5951085, exact density `5951085 / 5971968`
= 0.9965031627764918, NOT the stated 0.9947547441647376, which
equals `1 - (3 * 20883 / 2) / 5971968` (missing count scaled by
3/2, same pattern as tranches 43, 45, 47, 48, 58). The
179-template cover and per-template validity remain unproved;
per the critic steer this is a census row, not a chain to an
open step. -/
theorem counts_sum :
    2874 + 4572 + 6417 + 800 + 5464 + 756 = 20883 := by norm_num

theorem complement : 5971968 - 20883 = 5951085 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5951085 / 5971968 ∧
    (5951085 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 20883 / 5971968 = 5951085 / 5971968 := by
  norm_num

/-- Stated density uses missing count scaled by 3/2:
`1 - (3 * 20883 / 2) / 5971968 < 5951085 / 5971968`. -/
theorem stated_density_scaled :
    (1 : ℚ) - (3 * 20883 / 2) / 5971968 < 5951085 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 20883) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 20883) ∧
    5971968 - 20883 = 5951085 :=
  ⟨hP, complement⟩

end Tranche49Audit
