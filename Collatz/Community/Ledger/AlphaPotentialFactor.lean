import Mathlib

/-! Alpha-potential factor arithmetic (delegate
lean-9fd754a71390).

Arithmetic core only: for every `d`,
`S_d = ∑' q, 3^-(q+1) * (2^d * (2/3)^(q+1))^-2 = 3 / 4^d`
(the `q ≥ 1` sum), and the factor table
alive01 `S_1 * 4/3 = 1`, alive12 `S_2 * 4/3 = 1/4`,
alive03 `S_3 * 4/3 = 1/16`, alive14 `16^-2/3 = 1/768`,
deadflip `3/16`, dead14 `S_4 * 4 = 3/64`.
Cylinder-tree supermartingale / Below / cap are not claimed;
identifying the factor table with the a068 Path/S-cover
consumer is owed. Nothing here proves Below or Collatz. -/

namespace CollatzConjecture.AlphaPotentialFactor

/-- The alpha-potential sum `S_d`, `q ≥ 1` form. -/
noncomputable def S (d : ℕ) : ℝ :=
  ∑' q : ℕ, (1 / 3 : ℝ) ^ (q + 1)
    * (((2 : ℝ) ^ d * (2 / 3) ^ (q + 1)) ^ 2)⁻¹

/-- Summand simplification: term `q` equals
`(1 / 4^d) * (3/4)^(q+1)`. -/
theorem term_eq (d q : ℕ) :
    (1 / 3 : ℝ) ^ (q + 1)
        * (((2 : ℝ) ^ d * (2 / 3) ^ (q + 1)) ^ 2)⁻¹
      = (1 / (4 : ℝ) ^ d) * (3 / 4) ^ (q + 1) := by
  have hsq : ((2 : ℝ) ^ d * (2 / 3) ^ (q + 1)) ^ 2
      = (4 : ℝ) ^ d * (4 / 9) ^ (q + 1) := by
    rw [mul_pow, ← pow_mul (2 : ℝ) d 2, mul_comm d 2, pow_mul,
      ← pow_mul (2 / 3 : ℝ) (q + 1) 2, mul_comm (q + 1) 2, pow_mul]
    norm_num
  rw [hsq, mul_inv, ← inv_pow (4 : ℝ) d,
    ← inv_pow (4 / 9 : ℝ) (q + 1)]
  have hinv : ((4 / 9 : ℝ))⁻¹ = 9 / 4 := by norm_num
  rw [hinv, mul_comm ((1 / 3 : ℝ) ^ (q + 1)) _, mul_assoc,
    ← mul_pow]
  norm_num only [one_div]
  rw [one_div, inv_pow]

/-- `S_d = 3 / 4^d` for every `d` (in particular
`d ∈ {1,2,3,4}`). -/
theorem S_eq (d : ℕ) : S d = 3 / (4 : ℝ) ^ d := by
  unfold S
  rw [tsum_congr (fun q => term_eq d q), tsum_mul_left]
  have hgeom : (∑' q : ℕ, (3 / 4 : ℝ) ^ (q + 1)) = 3 := by
    have h : (∑' q : ℕ, (3 / 4 : ℝ) ^ (q + 1))
        = (3 / 4) * ∑' q : ℕ, (3 / 4 : ℝ) ^ q := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun q => by rw [pow_succ'])
    rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hgeom]
  field_simp

/-- Factor table, exact values. -/
theorem factor_table :
    S 1 * (4 / 3) = 1 ∧ S 2 * (4 / 3) = 1 / 4
      ∧ S 3 * (4 / 3) = 1 / 16
      ∧ (16 : ℝ) ^ (-2 : ℤ) / 3 = 1 / 768
      ∧ (3 : ℝ) / 16 = 3 / 16 ∧ S 4 * 4 = 3 / 64 := by
  rw [S_eq 1, S_eq 2, S_eq 3, S_eq 4]
  norm_num

end CollatzConjecture.AlphaPotentialFactor
