import Collatz.Community.Ledger.PeriodicRankStencil

namespace CollatzConjecture.SharpRankDifferences

open RankLift RankSign

/-- The dyadic rank difference is the unit transport minus the original vector. -/
theorem dyadicDifference_apply {k : ℕ} (V : Fin (k + 1) → ℤ) (r : Fin (k + 1)) :
    dyadicDifference V r =
      (2 : ℤ) ^ wrap k 1 r * V (predecessor k 1 r) - V r := by
  have h := congrFun (transport_one k V) r
  simp only [transport_apply, Pi.add_apply] at h
  omega

/-- A difference power is bounded by the binomial mass and its accumulated wrap weight. -/
theorem difference_power_abs_le_wrap {k m : ℕ} {V : Fin (k + 1) → ℤ} {A : ℤ}
    (hA : 0 ≤ A) (hV : ∀ r, |V r| ≤ A) (r : Fin (k + 1)) :
    |((dyadicDifference (k := k) ^ m) V) r| ≤
      (2 : ℤ) ^ m * 2 ^ wrap k m r * A := by
  induction m generalizing r with
  | zero =>
    have hw : wrap k 0 r = 0 := by
      simp [wrap, predecessor_apply, Nat.div_eq_of_lt r.isLt]
    simpa [hw] using hV r
  | succ m ih =>
    rw [pow_succ']
    change |dyadicDifference ((dyadicDifference ^ m) V) r| ≤
      (2 : ℤ) ^ (m + 1) * 2 ^ wrap k (m + 1) r * A
    rw [dyadicDifference_apply]
    have hshift :
        |(2 : ℤ) ^ wrap k 1 r * ((dyadicDifference ^ m) V) (predecessor k 1 r)| ≤
          2 ^ m * 2 ^ wrap k (m + 1) r * A := by
      calc
        _ = (2 : ℤ) ^ wrap k 1 r *
            |((dyadicDifference ^ m) V) (predecessor k 1 r)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 ^ wrap k 1 r by positivity)]
        _ ≤ (2 : ℤ) ^ wrap k 1 r *
            (2 ^ m * 2 ^ wrap k m (predecessor k 1 r) * A) :=
          mul_le_mul_of_nonneg_left (ih _) (by positivity)
        _ = 2 ^ m * 2 ^ wrap k (m + 1) r * A := by
          rw [wrap_add, pow_add]
          ring
    have hold : |((dyadicDifference ^ m) V) r| ≤
        (2 : ℤ) ^ m * 2 ^ wrap k (m + 1) r * A := by
      have hwrap : wrap k m r ≤ wrap k (m + 1) r := by
        rw [Nat.add_comm m 1, wrap_add]
        omega
      calc
        _ ≤ (2 : ℤ) ^ m * 2 ^ wrap k m r * A := ih r
        _ ≤ (2 : ℤ) ^ m * 2 ^ wrap k (m + 1) r * A :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) hwrap) (by positivity)) hA
    calc
      _ ≤ |(2 : ℤ) ^ wrap k 1 r * ((dyadicDifference ^ m) V) (predecessor k 1 r)| +
          |((dyadicDifference ^ m) V) r| := abs_sub _ _
      _ ≤ (2 : ℤ) ^ m * 2 ^ wrap k (m + 1) r * A +
          2 ^ m * 2 ^ wrap k (m + 1) r * A := add_le_add hshift hold
      _ = _ := by rw [pow_succ]; ring

/-- Fewer differences than ranks permit at most one weighted wrap. -/
theorem difference_power_abs_le_short {k m : ℕ} {V : Fin (k + 1) → ℤ} {A : ℤ}
    (hA : 0 ≤ A) (hV : ∀ r, |V r| ≤ A) (hm : m < k + 1) (r : Fin (k + 1)) :
    |((dyadicDifference (k := k) ^ m) V) r| ≤ (2 : ℤ) ^ (m + 1) * A := by
  calc
    _ ≤ (2 : ℤ) ^ m * 2 ^ wrap k m r * A := difference_power_abs_le_wrap hA hV r
    _ ≤ (2 : ℤ) ^ m * 2 ^ 1 * A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (PeriodicRank.wrap_le_one hm r)) (by positivity)) hA
    _ = _ := by rw [pow_succ]; ring

#print axioms difference_power_abs_le_wrap
#print axioms difference_power_abs_le_short

end CollatzConjecture.SharpRankDifferences
