import Mathlib
import Collatz.Community.Ledger.Tranche66R6CoverCounts
namespace CollatzConjecture.Tranche66R6Cover
/-- Main exact statement (note n-0cbde7a490). -/
theorem tranche66_exact :
    templates.length = 213 ∧
    (∀ t ∈ templates, ∀ y : ℚ, evalQ t.seq y = 729 * y + 1) ∧
    (∀ t ∈ templates, ∀ y : Nat, ValidQ t.seq (y : ℚ) ↔ y % t.p ∈ t.res) ∧
    ((List.range L).filter (fun y => y % 3 ≠ 0)).length = 3981312 ∧
    ((List.range L).filter (fun y =>
      y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res)).length = 16668 ∧
    ((List.range L).filter (fun y =>
      (y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res) ∧ y % 36 = 2)).length = 2372 ∧
    ((List.range L).filter (fun y =>
      (y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res) ∧ y % 36 = 11)).length = 3204 ∧
    ((List.range L).filter (fun y =>
      (y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res) ∧ y % 36 = 14)).length = 5382 ∧
    ((List.range L).filter (fun y =>
      (y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res) ∧ y % 36 = 25)).length = 728 ∧
    ((List.range L).filter (fun y =>
      (y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res) ∧ y % 36 = 26)).length = 4298 ∧
    ((List.range L).filter (fun y =>
      (y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res) ∧ y % 36 = 34)).length = 684 := by
  refine ⟨templates_length, fun t ht y => template_affine ht y,
    fun t ht y => template_valid_iff ht y, universe_count, missing_count,
    missing_class_count (by norm_num) count_class2,
    missing_class_count (by norm_num) count_class11,
    missing_class_count (by norm_num) count_class14,
    missing_class_count (by norm_num) count_class25,
    missing_class_count (by norm_num) count_class26,
    missing_class_count (by norm_num) count_class34⟩
/-- Covered density as an exact fraction: 3964644/3981312. -/
theorem tranche66_density :
    ((3981312 - 16668 : Nat) : ℚ) / 3981312 = 3964644 / 3981312 := by norm_num
end CollatzConjecture.Tranche66R6Cover
