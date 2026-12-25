import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! Convert a last-affordable floor candidate to a bin in a translated rotation.
Used for the late clock in the full-clock count of n-d6da3a4496. -/

namespace CollatzConjecture.WidePaidFloorBins

/-- The phase is half-open at its upper boundary, including when the input is integral. -/
theorem bin_iff (x : ℝ) (d : ℤ) (M : ℕ) (hM : 0 < M) (r : ℤ) :
    (⌊x⌋ - d) % (M : ℤ) = r ↔
      Int.fract ((x-d)/M) ∈ Set.Ico ((r : ℝ)/M) (((r : ℝ)+1)/M) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  rw [Set.mem_Ico, div_le_iff₀ hm, lt_div_iff₀ hm, ← Int.floor_eq_iff, Int.fract, sub_mul, div_mul_cancel₀ _ hm.ne']
  have cast_mul (z : ℤ) : (z : ℝ) * (M : ℝ) = ((z * (M : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [cast_mul, Int.floor_sub_intCast, Int.floor_div_natCast, Int.floor_sub_intCast, Int.emod_def]
  simp [mul_comm]

/-- A fixed floor offset and a constant parent stride give a rotation on the unit interval. -/
theorem rotation_bin_iff (x step t : ℝ) (d : ℤ) (M : ℕ) (hM : 0 < M) (r : ℤ) :
    (⌊x + t*step⌋ - d) % (M : ℤ) = r ↔
      Int.fract ((x-d)/M + t*(step/M)) ∈ Set.Ico ((r : ℝ)/M) (((r : ℝ)+1)/M) := by
  rw [bin_iff (x+t*step) d M hM r]
  rw [show (x+t*step-(d:ℝ))/M = (x-d)/M+t*(step/M) by ring]

#print axioms bin_iff
#print axioms rotation_bin_iff

end CollatzConjecture.WidePaidFloorBins
