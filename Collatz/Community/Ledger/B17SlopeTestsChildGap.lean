import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsRepresentative

/-!
A separation lemma for the depth-one child slope in the B17 first-hit
criterion.  If `2L/3 > 4` on the finite grid `j ≤ 48`, `5 ≤ k ≤ 55`,
then in fact `2L/3 ≥ 4.05`.  This margin absorbs the finite affine
correction in the actual child representative.
-/
namespace B17SlopeTests

private def childThrTable : List ℕ :=
  [0, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10, 11, 12, 12,
   13, 14, 14, 15, 16, 16, 17, 17, 18, 19, 19, 20, 21, 21, 22, 22,
   23, 24, 24, 25, 26, 26, 27, 28, 28, 29, 29, 30, 31]

private def childThr (j : ℕ) : ℕ := childThrTable.getD j 0

private def childThrCheck : Bool :=
  (List.range 49).all fun j =>
    decide (100000000 * (393218 * 3 ^ childThr j * 2) ≤
      390120513 * 2 ^ (j + 19)) &&
    decide (81 * 2 ^ (j + 19) ≤
      20 * (393218 * 3 ^ (childThr j + 1) * 2))

set_option maxRecDepth 100000 in
private theorem childThrCheck_eq_true : childThrCheck = true := by decide +kernel

private theorem childThr_props {j : ℕ} (hj : j < 49) :
    100000000 * (393218 * 3 ^ childThr j * 2) ≤
        390120513 * 2 ^ (j + 19) ∧
      81 * 2 ^ (j + 19) ≤
        20 * (393218 * 3 ^ (childThr j + 1) * 2) := by
  have h := childThrCheck_eq_true
  unfold childThrCheck at h
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simpa using hj'

/-- Above the child threshold 4, the grid has a gap of at least 1/20. -/
theorem child_gap_above_four_nat (j k : ℕ) (hj : j ≤ 48)
    (hk0 : 5 ≤ k) (hk1 : k ≤ 55)
    (h : 4 * 2 ^ (j + 19) < 393218 * 3 ^ (k - 1) * 2) :
    81 * 2 ^ (j + 19) ≤ 20 * (393218 * 3 ^ (k - 1) * 2) := by
  have hprops := childThr_props (Nat.lt_succ_of_le hj)
  by_cases hm : k - 1 ≤ childThr j
  · have hpow := pow_le_pow_right₀ (by norm_num : 1 ≤ (3 : ℕ)) hm
    have hsmall : 393218 * 3 ^ (k - 1) * 2 < 4 * 2 ^ (j + 19) := by
      have htab := hprops.1
      have hmono :
          100000000 * (393218 * 3 ^ (k - 1) * 2) ≤
            100000000 * (393218 * 3 ^ childThr j * 2) := by
        exact Nat.mul_le_mul_left 100000000
          (Nat.mul_le_mul_right 2
            (Nat.mul_le_mul_left 393218 hpow))
      omega
    omega
  · have hm' : childThr j + 1 ≤ k - 1 := by omega
    have hpow := pow_le_pow_right₀ (by norm_num : 1 ≤ (3 : ℕ)) hm'
    have hmono :
        393218 * 3 ^ (childThr j + 1) * 2 ≤
          393218 * 3 ^ (k - 1) * 2 := by
      exact Nat.mul_le_mul_right 2
        (Nat.mul_le_mul_left 393218 hpow)
    exact le_trans hprops.2 (Nat.mul_le_mul_left 20 hmono)

end B17SlopeTests
