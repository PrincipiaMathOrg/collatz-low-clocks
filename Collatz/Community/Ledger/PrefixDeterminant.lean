import Mathlib

/-!
Prefix comparison / joint determinant conditional core
(part lean-fe32f261d92b). Vandermonde identities for two and three
nodes, integer separation from a nonzero integer determinant, and the
`1.403 → 1.44` cap arithmetic. Moment bounds, rank, 3-adic lower bound
and reciprocal-scale estimates are explicit unproved inputs.
Conditional interface only.
-/

namespace CollatzConjecture.PrefixDeterminant

/-- Two-node Vandermonde determinant. -/
theorem vandermonde_two (a b : ℝ) :
    Matrix.det !![1, 1; a, b] = b - a := by
  simp [Matrix.det_fin_two]

/-- Three-node Vandermonde determinant as product of differences. -/
theorem vandermonde_three (a b c : ℝ) :
    Matrix.det !![1, 1, 1; a, b, c; a ^ 2, b ^ 2, c ^ 2]
      = (b - a) * (c - a) * (c - b) := by
  simp [Matrix.det_fin_three]
  ring

/-- Integer separation: a nonzero integer determinant has absolute
value at least `1`. -/
theorem integer_separation {d : ℤ} (hd : d ≠ 0) : 1 ≤ |d| :=
  Int.one_le_abs hd

/-- Distinct integer nodes are separated by at least `1`. -/
theorem node_separation {a b : ℤ} (h : a ≠ b) : 1 ≤ |b - a| :=
  Int.one_le_abs (sub_ne_zero.mpr (Ne.symm h))

/-- Cap replacement arithmetic: `1.403` bound implies `1.44` bound. -/
theorem cap_mono {x M : ℝ} (hM : 0 ≤ M) (h : x ≤ 1.403 * M) :
    x ≤ 1.44 * M := by nlinarith

/-- Lifts-per-prefix bound interface: total lifts bounded by prefixes
times per-prefix cap. -/
theorem lifts_bound {prefixes perPrefix total : ℕ}
    (h : total ≤ prefixes * perPrefix) (hp : perPrefix ≤ 4) :
    total ≤ prefixes * 4 :=
  le_trans h (Nat.mul_le_mul_left prefixes hp)

end CollatzConjecture.PrefixDeterminant
