import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTrichotomy

/-!
# B17 slope tests: grid gap through j ≤ 48

Staged slice of part `lean-cc7e8bd0014a`.  Any root/child slope
value below `4` on the grid is at most `3.90120513`, via a
98-case threshold table and monotonicity in the exponent.
-/

namespace B17SlopeTests

/-- Grid gap through `j ≤ 48`, cleared natural form.  Here `d = 0` is
the root value and `d = 1` is the depth-one child value `2L/3`, with
`k = e + o_j ∈ [5, 55]`.  Exact maximum below `4` is
`3.90120512958…`, attained at `(j, k, d) = (43, 29, 1)` and
`(42, 28, 0)`.

Threshold table: `thr j d` is the largest exponent `m` with
`393218 * 3^m * 2^d < 4 * 2^(j+19)`, for `j < 49`, `d < 2`
(exact-verified in Python; the two defining properties are
kernel-checked in `thrCheck` below, 98 cases).  This replaces a
5488-case grid `decide`, which timed out in parts 740/741, by
monotonicity in `m` plus the 98 threshold cases. -/
private def thrTable : List (List ℕ) :=
  [[1, 0], [2, 1], [2, 2], [3, 2], [4, 3], [4, 4], [5, 4], [5, 5],
   [6, 5], [7, 6], [7, 7], [8, 7], [9, 8], [9, 9], [10, 9], [10, 10],
   [11, 10], [12, 11], [12, 12], [13, 12], [14, 13], [14, 14],
   [15, 14], [16, 15], [16, 16], [17, 16], [17, 17], [18, 17],
   [19, 18], [19, 19], [20, 19], [21, 20], [21, 21], [22, 21],
   [22, 22], [23, 22], [24, 23], [24, 24], [25, 24], [26, 25],
   [26, 26], [27, 26], [28, 27], [28, 28], [29, 28], [29, 29],
   [30, 29], [31, 30], [31, 31]]

private def thr (j d : ℕ) : ℕ := (thrTable.getD j []).getD d 0

private def thrCheck : Bool :=
  (List.range 49).all fun j =>
    (List.range 2).all fun d =>
      decide (100000000 * (393218 * 3 ^ thr j d * 2 ^ d) ≤
        390120513 * 2 ^ (j + 19)) &&
      decide (4 * 2 ^ (j + 19) ≤ 393218 * 3 ^ (thr j d + 1) * 2 ^ d)

set_option maxRecDepth 100000 in
private theorem thrCheck_eq_true : thrCheck = true := by decide +kernel

private theorem thr_props {j d : ℕ} (hj : j < 49) (hd : d < 2) :
    100000000 * (393218 * 3 ^ thr j d * 2 ^ d) ≤
        390120513 * 2 ^ (j + 19) ∧
      4 * 2 ^ (j + 19) ≤ 393218 * 3 ^ (thr j d + 1) * 2 ^ d := by
  have h := thrCheck_eq_true
  unfold thrCheck at h
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have hd' := List.all_eq_true.mp hj' d (List.mem_range.mpr hd)
  simpa using hd'

theorem grid_gap_nat :
    ∀ j < 49, ∀ k < 56, ∀ d < 2,
      393218 * 3 ^ (k - d) * 2 ^ d < 4 * 2 ^ (j + 19) →
      100000000 * (393218 * 3 ^ (k - d) * 2 ^ d) ≤
        390120513 * 2 ^ (j + 19) := by
  intro j hj k _hk d hd h
  obtain ⟨hbound, hnext⟩ := thr_props hj hd
  by_cases hm : k - d ≤ thr j d
  · calc 100000000 * (393218 * 3 ^ (k - d) * 2 ^ d)
        ≤ 100000000 * (393218 * 3 ^ thr j d * 2 ^ d) :=
          Nat.mul_le_mul_left 100000000
            (Nat.mul_le_mul_right (2 ^ d)
              (Nat.mul_le_mul_left 393218
                (pow_le_pow_right₀ (by norm_num) hm)))
      _ ≤ 390120513 * 2 ^ (j + 19) := hbound
  · exfalso
    have hm' : thr j d + 1 ≤ k - d := Nat.succ_le_of_lt (lt_of_not_ge hm)
    have hmono : 393218 * 3 ^ (thr j d + 1) * 2 ^ d ≤
        393218 * 3 ^ (k - d) * 2 ^ d :=
      Nat.mul_le_mul_right (2 ^ d)
        (Nat.mul_le_mul_left 393218
          (pow_le_pow_right₀ (by norm_num) hm'))
    exact absurd (le_trans hnext hmono) (not_le_of_gt h)

/-- Grid gap, rational form: any root/child value below `4` through
`j ≤ 48` is at most `3.90120513`. -/
theorem grid_gap (j k d : ℕ) (hj : j ≤ 48) (hk : k ≤ 55) (hd : d ≤ 1)
    (h : (393218 * 3 ^ (k - d) * 2 ^ d : ℚ) / 2 ^ (j + 19) < 4) :
    (393218 * 3 ^ (k - d) * 2 ^ d : ℚ) / 2 ^ (j + 19) ≤
      390120513 / 100000000 := by
  have hpos : (0 : ℚ) < 2 ^ (j + 19) := pow_pos (by norm_num) _
  have hnat : 393218 * 3 ^ (k - d) * 2 ^ d < 4 * 2 ^ (j + 19) := by
    have h' : (393218 * 3 ^ (k - d) * 2 ^ d : ℚ) < 4 * 2 ^ (j + 19) := by
      rwa [div_lt_iff₀ hpos] at h
    exact_mod_cast h'
  have hgap := grid_gap_nat j (Nat.lt_succ_of_le hj) k (Nat.lt_succ_of_le hk) d (Nat.lt_succ_of_le hd) hnat
  rw [div_le_iff₀ hpos]
  have hgap' : (100000000 : ℚ) * (393218 * 3 ^ (k - d) * 2 ^ d) ≤
      390120513 * 2 ^ (j + 19) := by exact_mod_cast hgap
  linarith [hgap']


end B17SlopeTests

#print axioms B17SlopeTests.grid_gap_nat
#print axioms B17SlopeTests.grid_gap
