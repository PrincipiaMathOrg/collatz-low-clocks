import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CollatzConjecture.Row314RunOneSourceIndex

/-- Only this checked finite congruence varies when restricting the common buyer tube. -/
theorem source_parameter {a m n t r : ℕ} (small : r<m)
    (unit : Nat.Coprime 1162261467 m)
    (phase : Nat.ModEq m (321148848+1162261467*r) a)
    (hit : a+m*n=321148848+1162261467*t) : ∃ k, t=r+m*k := by
  have zero : Nat.ModEq m (m*n) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m n)
  have start : Nat.ModEq m (a+m*n) a := by
    simpa only [Nat.add_zero] using zero.add_left a
  rw [hit] at start
  have eqn := start.trans phase.symm
  have linear : Nat.ModEq m (1162261467*t) (1162261467*r) := by
    exact Nat.ModEq.add_left_cancel' 321148848 eqn
  have congr : Nat.ModEq m t r := Nat.ModEq.cancel_left_of_coprime unit.symm linear
  change t%m=r%m at congr
  rw [Nat.mod_eq_of_lt small] at congr
  refine ⟨t/m,?_⟩
  simpa only [← congr] using (Nat.mod_add_div t m).symm

#print axioms source_parameter
end CollatzConjecture.Row314RunOneSourceIndex
