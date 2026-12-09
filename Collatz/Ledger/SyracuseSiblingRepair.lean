import Erdos1135.Tao.Syracuse.AffineReverse

/-!
# Repairing a nonunit odd origin

The start `4 * u + 1` has the same next odd value as `u`. Its first
valuation increases by two, so a positive-depth path retains one quarter
of its coefficient. A multiple of three is thereby replaced by an odd
unit of size at most five times the original height.
-/

namespace CollatzConjecture

open Function Erdos1135.Tao

/-- Multiplying `3 * u + 1` by four preserves its odd part and raises its
two-adic exponent by two. -/
theorem syracuse_four_mul_add_one_eq (u : ℕ) :
    syracuse (4 * u + 1) = syracuse u ∧ syracuseExponent (4 * u + 1) = syracuseExponent u + 2 := by
  have hpow : 2 ^ syracuseExponent (4 * u + 1) * syracuse (4 * u + 1) =
      2 ^ (syracuseExponent u + 2) * syracuse u := by
    rw [two_pow_syracuseExponent_mul_syracuse, pow_add]
    calc
      3 * (4 * u + 1) + 1 = 4 * (3 * u + 1) := by ring
      _ = 4 * (2 ^ syracuseExponent u * syracuse u) := by
        rw [two_pow_syracuseExponent_mul_syracuse]
      _ = _ := by norm_num; ring
  obtain ⟨hclock, hnext⟩ := two_pow_mul_odd_cancel (syracuse_odd _) (syracuse_odd _) hpow
  exact ⟨hnext, hclock⟩

/-- An odd multiple of three has a larger odd unit sibling at size at
most `5 * u`, with the same next odd target. -/
theorem syracuse_nonunit_sibling_repair {u : ℕ} (hu : Odd u) (hthree : 3 ∣ u) :
    let v := 4 * u + 1
    Odd v ∧ ¬ 3 ∣ v ∧ u < v ∧ v ≤ 5 * u ∧
      syracuse v = syracuse u ∧ syracuseExponent v = syracuseExponent u + 2 := by
  let v := 4 * u + 1
  have hv : Odd v := ⟨2 * u, by dsimp only [v]; omega⟩
  have hvUnit : ¬ 3 ∣ v := by
    obtain ⟨k, hk⟩ := hthree
    rintro ⟨l, hl⟩
    dsimp only [v] at hl
    omega
  have hpos := hu.pos
  exact ⟨hv, hvUnit, by omega, by omega,
    syracuse_four_mul_add_one_eq u⟩

/-- From the first odd update onward both paths have exactly the same
states at the same Syracuse clocks. -/
theorem syracuse_iterate_four_mul_add_one_eq_of_pos (u d : ℕ) (hd : 0 < d) :
    syracuse^[d] (4 * u + 1) = syracuse^[d] u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [iterate_succ_apply, (syracuse_four_mul_add_one_eq u).1]

/-- The two additional halvings affect only the first entry of the
valuation word. -/
theorem syracuseValuationWeight_four_mul_add_one {u d : ℕ} (hu : Odd u)
    (hv : Odd (4 * u + 1)) (hd : 0 < d) :
    taoTupleWeight (syracuseValuationPNatList d (4 * u + 1) hv) =
      taoTupleWeight (syracuseValuationPNatList d u hu) + 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨hnext, hclock⟩ := syracuse_four_mul_add_one_eq u
  have huWeight :
      taoTupleWeight (syracuseValuationPNatList (k + 1) u hu) = syracuseExponent u +
        taoTupleWeight (syracuseValuationPNatList k (syracuse u) (syracuse_odd u)) := rfl
  have hvWeight :
      taoTupleWeight (syracuseValuationPNatList (k + 1) (4 * u + 1) hv) =
        syracuseExponent (4 * u + 1) + taoTupleWeight
          (syracuseValuationPNatList k (syracuse (4 * u + 1)) (syracuse_odd (4 * u + 1))) := rfl
  have htail :
      taoTupleWeight (syracuseValuationPNatList k (syracuse (4 * u + 1)) (syracuse_odd (4 * u + 1))) =
        taoTupleWeight (syracuseValuationPNatList k (syracuse u) (syracuse_odd u)) := by simp only [hnext]
  rw [huWeight, hvWeight, hclock, htail]
  omega

/-- At every positive odd depth the sibling retains exactly a quarter of
the original path coefficient. -/
theorem syracuse_gain_four_mul_add_one_eq {u d : ℕ} (hu : Odd u)
    (hv : Odd (4 * u + 1)) (hd : 0 < d) :
    (3 : ℝ) ^ d / (2 : ℝ) ^ taoTupleWeight (syracuseValuationPNatList d (4 * u + 1) hv) =
      (1 / 4 : ℝ) * ((3 : ℝ) ^ d / (2 : ℝ) ^ taoTupleWeight (syracuseValuationPNatList d u hu)) := by
  rw [syracuseValuationWeight_four_mul_add_one hu hv hd, pow_add (2 : ℝ), div_mul_div_comm, one_mul,
    show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm (4 : ℝ)]

end CollatzConjecture
