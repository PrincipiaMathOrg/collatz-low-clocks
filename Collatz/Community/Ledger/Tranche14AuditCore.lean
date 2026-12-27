import Collatz.Community.Ledger.Tranche32AuditCore

namespace Tranche14Audit

/-- Exact audit of the tranche-14 figures (n-9129bc08bd):
quadrupled universe of 497664 residues, missing mod-36 counts
sum to 7029, the five adopted gains sum to 190 and
7219 - 190 = 7029, complement 490635, exact density
490635 / 497664 = 0.9858760127..., matching the stated
density (unlike later tranches, no 3/2 missing scaling here).
Period 746496 = 2^10 * 3^6. The 74-template cover, per-template
validity/affine facts from the state file, full cover, Period 7,
callbacks and ChartAsk remain unproved; per the critic steer
this is a census row, not a chain to an open step. -/
theorem counts_sum :
    1708 + 1520 + 1450 + 876 + 1022 + 315 + 138 = 7029 := by
  norm_num

theorem gains_sum : 36 + 36 + 32 + 50 + 36 = 190 := by norm_num

theorem missing_after : 7219 - 190 = 7029 := by norm_num

theorem class_drops : 1016 - 876 = 140 ∧ 1500 - 1450 = 50 := by
  norm_num

theorem complement : 497664 - 7029 = 490635 := by norm_num

theorem density_exact :
    (98 : ℚ) / 100 < 490635 / 497664 ∧
    (490635 : ℚ) / 497664 < 1 ∧
    (1 : ℚ) - 7029 / 497664 = 490635 / 497664 := by
  norm_num

theorem period_fact : 746496 = 2 ^ 10 * 3 ^ 6 := by norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 497664 → P r ∨ r < 7029) :
    (∀ r : ℕ, r < 497664 → P r ∨ r < 7029) ∧
    497664 - 7029 = 490635 :=
  ⟨hP, complement⟩

end Tranche14Audit
