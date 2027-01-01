import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace CollatzConjecture.TriangularPathIncidence

/-- A column joining a vertex to a strictly earlier vertex, or to ground,
has unit determinant when all such columns are assembled in order. -/
theorem det_path_sums {n : ℕ} (low : Fin n → Option (Fin n))
    (hl : ∀ j i, low j = some i → i < j) :
    (Matrix.of (fun i j =>
      (if i = j then (1 : ZMod 2) else 0) +
      (if low j = some i then 1 else 0))).det = 1 := by
  classical
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of (fun i j =>
    (if i = j then 1 else 0) + (if low j = some i then 1 else 0))
  have hu : A.IsUpperTriangular := by
    intro i j hij
    have hn : i ≠ j := ne_of_gt hij
    have ht : low j ≠ some i := fun h => (not_lt_of_ge (le_of_lt hij)) (hl j i h)
    simp [A, hn, ht]
  have hd (i : Fin n) : low i ≠ some i := fun h => (lt_irrefl i) (hl i i h)
  change A.det = 1
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [A, hd]

end CollatzConjecture.TriangularPathIncidence
