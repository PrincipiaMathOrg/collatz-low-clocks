import Mathlib

namespace CollatzConjecture.Mod729SteeringCells

/-- Conditional core for the 38 covered mod-729 classes / 14 price cells.
The part/thread do not list the classes, cells, or steering definitions,
so coverage of specific classes is an explicit input. Proved exactly:
729 = 3^6, the union density of 38 residue classes mod 729 is 38/729
(and < 1/19), the complement has 691 classes, and a 14-cell partition
assembly: if the cells' class-counts sum to 38 then the covered density
is 38/729. -/
theorem modulus_factor : 729 = 3 ^ 6 := by norm_num

theorem density_38 : (38 : ℚ) / 729 < 1 / 19 := by norm_num

theorem complement_count : 729 - 38 = 691 := by norm_num

theorem covered_density {covered : ℕ} (h : covered = 38) :
    (covered : ℚ) / 729 = 38 / 729 := by rw [h]; norm_num

theorem cells_sum_density {counts : Fin 14 → ℕ}
    (h : ∑ i, counts i = 38) :
    ((∑ i, counts i : ℕ) : ℚ) / 729 = 38 / 729 := by
  rw [h]; norm_num

theorem class_periodic (x : ℕ) : (x + 729) % 729 = x % 729 := by omega

theorem covered_of_mem {Covered : ℕ → Prop} {classes : Finset ℕ}
    (hcard : classes.card = 38)
    (h : ∀ x : ℕ, x % 729 ∈ classes → Covered x)
    {x : ℕ} (hx : x % 729 ∈ classes) : Covered x :=
  h x hx

end CollatzConjecture.Mod729SteeringCells
