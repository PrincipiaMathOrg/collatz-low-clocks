import Mathlib

namespace CollatzConjecture.MersenneEqualSlopeDescent

/-- At equal slopes the first mismatch has these two signed offsets at exponent one. -/
theorem smaller_after_two {z : ℤ} (hz : 1 < z) (ho : z % 2 = 1) :
    ∃ w : ℤ, (w = (3*z+1)/2 ∨ w = (1-3*z)/2) ∧
      w % 2 = 1 ∧ |(w-1)/2| < z := by
  by_cases h : ((3*z+1)/2) % 2 = 1
  · refine ⟨(3*z+1)/2, Or.inl rfl, h, ?_⟩
    rw [abs_lt]
    constructor <;> omega
  · refine ⟨(1-3*z)/2, Or.inr rfl, ?_, ?_⟩
    · omega
    · rw [abs_lt]
      constructor <;> omega

end CollatzConjecture.MersenneEqualSlopeDescent
