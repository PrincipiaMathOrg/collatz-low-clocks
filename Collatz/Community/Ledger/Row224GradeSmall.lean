import Collatz.Community.Ledger.Row224FourHeights

namespace CollatzConjecture.Row224GradeSmall

/-- Small-c grade values for the `Row224FourHeights` rank: `10 % 288 ≠ 82`
and `10 % 64 = 10 ≠ 20`, so the grade falls in the `1` branch. -/
theorem grade_ten : CollatzConjecture.Row224FourHeights.grade 10 = 1 := by
  decide

/-- Small-c grade values for the `Row224FourHeights` rank: `46 % 288 ≠ 82`
and `46 % 64 = 46 ≠ 20`, so the grade falls in the `1` branch. -/
theorem grade_fortySix : CollatzConjecture.Row224FourHeights.grade 46 = 1 := by
  decide

theorem grade_ten_and_fortySix :
    CollatzConjecture.Row224FourHeights.grade 10 = 1 ∧
      CollatzConjecture.Row224FourHeights.grade 46 = 1 :=
  ⟨grade_ten, grade_fortySix⟩

end CollatzConjecture.Row224GradeSmall
