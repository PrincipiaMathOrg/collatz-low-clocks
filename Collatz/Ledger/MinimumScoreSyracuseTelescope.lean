import Collatz.Ledger.MinimumScorePhaseArithmetic

/-! # The normalized affine telescope across actual odd returns -/

namespace CollatzConjecture

open Finset Function Erdos1135.Tao

/-- At an odd return the normalized height increases by the reciprocal of
three times the starting eventual score. -/
theorem shortcutLimitScore_syracuse_normalized_step {n : ℕ} (hn : Odd n) (hu : HasUnboundedOrbit n) :
    (syracuse n : ℝ) / shortcutLimitScore (syracuse n) - (n : ℝ) / shortcutLimitScore n =
      1 / (3 * shortcutLimitScore n) := by
  have hpos : 0 < shortcutLimitScore n := lt_of_lt_of_le
    (by exact_mod_cast hn.pos) (shortcutLimitScore_ge_start hn.pos hu)
  have ha : (2 : ℝ) ^ syracuseExponent n * (syracuse n : ℝ) = 3 * (n : ℝ) + 1 := by
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse n
  apply (sub_eq_iff_eq_add).2
  calc
    _ = ((2 : ℝ) ^ syracuseExponent n * (syracuse n : ℝ)) / (3 * shortcutLimitScore n) := by
      rw [shortcutLimitScore_syracuse_eq hn hu]
      field_simp [hpos.ne']
    _ = _ := by
      rw [ha]
      field_simp [hpos.ne']
      ring

private theorem shortcut_syracuse_iterate_odd_unbounded {n : ℕ} (hn : Odd n)
    (hu : HasUnboundedOrbit n) (j : ℕ) :
    Odd (syracuse^[j] n) ∧ HasUnboundedOrbit (syracuse^[j] n) := by
  induction j with
  | zero => exact ⟨hn, hu⟩
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ⟨syracuse_odd _, (hasUnboundedOrbit_syracuse_iff_of_odd ih.1).2 ih.2⟩

/-- Normalized height records exactly the accumulated reciprocal score on
any finite segment of an escaping odd orbit. -/
theorem shortcutLimitScore_syracuse_normalized_telescope {n : ℕ} (hn : Odd n)
    (hu : HasUnboundedOrbit n) (k : ℕ) :
    (syracuse^[k] n : ℝ) / shortcutLimitScore (syracuse^[k] n) -
      (n : ℝ) / shortcutLimitScore n =
        ∑ j ∈ range k, 1 / (3 * shortcutLimitScore (syracuse^[j] n)) := by
  induction k with
  | zero => simp
  | succ j ih =>
    obtain ⟨hodd, hescape⟩ := shortcut_syracuse_iterate_odd_unbounded hn hu j
    rw [sum_range_succ, ← ih, ← shortcutLimitScore_syracuse_normalized_step hodd hescape,
      iterate_succ_apply']
    ring

/-- For an actual common hit at the same odd depth, the difference of two
normalized starts is the signed sum of reciprocal scores before the hit. -/
theorem shortcutLimitScore_syracuse_normalized_sub_of_common_hit {u v : ℕ}
    (hu : Odd u) (hv : Odd v) (huu : HasUnboundedOrbit u) (hvu : HasUnboundedOrbit v)
    {k : ℕ} (hhit : syracuse^[k] u = syracuse^[k] v) :
    (u : ℝ) / shortcutLimitScore u - (v : ℝ) / shortcutLimitScore v =
      ∑ j ∈ range k, (1 / (3 * shortcutLimitScore (syracuse^[j] v)) -
        1 / (3 * shortcutLimitScore (syracuse^[j] u))) := by
  rw [sum_sub_distrib, ← shortcutLimitScore_syracuse_normalized_telescope hv hvu k,
    ← shortcutLimitScore_syracuse_normalized_telescope hu huu k, hhit]
  ring

/-- An affine defect between adjacent score phases is exactly a signed
reciprocal-score sum across the two actual paths to a common odd label. -/
theorem shortcutLimitScore_syracuse_affine_defect_eq_of_common_hit {n m d k : ℕ}
    (hn : Odd n) (hm : Odd m) (hnu : HasUnboundedOrbit n) (hmu : HasUnboundedOrbit m)
    (hscore : shortcutLimitScore m = (3 / (2 : ℝ) ^ d) * shortcutLimitScore n)
    (hhit : syracuse^[k] (syracuse n) = syracuse^[k] m) :
    (3 * (n : ℝ) + 1) - (2 : ℝ) ^ d * (m : ℝ) =
      (3 * shortcutLimitScore n) * ∑ j ∈ range k,
        (1 / (3 * shortcutLimitScore (syracuse^[j] m)) -
          1 / (3 * shortcutLimitScore (syracuse^[j] (syracuse n)))) := by
  have hpos : 0 < shortcutLimitScore n := lt_of_lt_of_le
    (by exact_mod_cast hn.pos) (shortcutLimitScore_ge_start hn.pos hnu)
  have ha : (2 : ℝ) ^ syracuseExponent n * (syracuse n : ℝ) = 3 * (n : ℝ) + 1 := by
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse n
  have hmuln : (3 * shortcutLimitScore n) * ((syracuse n : ℝ) / shortcutLimitScore (syracuse n)) =
      3 * (n : ℝ) + 1 := by
    rw [shortcutLimitScore_syracuse_eq hn hnu, ← ha]
    field_simp [hpos.ne']
  have hmulm : (3 * shortcutLimitScore n) * ((m : ℝ) / shortcutLimitScore m) = (2 : ℝ) ^ d * (m : ℝ) := by
    rw [hscore]
    field_simp [hpos.ne']
  rw [← hmuln, ← hmulm, ← mul_sub]
  exact congrArg (fun x : ℝ => (3 * shortcutLimitScore n) * x)
    (shortcutLimitScore_syracuse_normalized_sub_of_common_hit (syracuse_odd n) hm
      ((hasUnboundedOrbit_syracuse_iff_of_odd hn).2 hnu) hmu hhit)

/-- The reciprocal score spent on a finite odd segment is bounded by its
initial deficit from normalized height one. -/
theorem shortcutLimitScore_syracuse_reciprocal_sum_le_one_sub {n : ℕ} (hn : Odd n)
    (hu : HasUnboundedOrbit n) (k : ℕ) :
    (∑ j ∈ range k, 1 / (3 * shortcutLimitScore (syracuse^[j] n))) ≤
      1 - (n : ℝ) / shortcutLimitScore n := by
  obtain ⟨hodd, hescape⟩ := shortcut_syracuse_iterate_odd_unbounded hn hu k
  have hlow := shortcutLimitScore_ge_start hodd.pos hescape
  have hpos : 0 < shortcutLimitScore (syracuse^[k] n) :=
    lt_of_lt_of_le (by exact_mod_cast hodd.pos) hlow
  rw [← shortcutLimitScore_syracuse_normalized_telescope hn hu k]
  exact sub_le_sub_right ((div_le_one hpos).2 hlow) _

end CollatzConjecture
