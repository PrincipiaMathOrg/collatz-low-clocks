import Collatz.Ledger.MinimumScorePhases
import Collatz.Ledger.MinimumScoreSyracuseTelescope

/-! # Common odd-depth hits in a fixed score phase -/

namespace CollatzConjecture

open Finset Function Erdos1135.Tao

/-- The k-th odd iterate occurs at a shortcut clock with precisely k odd
inputs. A full odd return includes every halving before its odd endpoint. -/
theorem exists_shortcut_clock_of_syracuse_iterate {n : ℕ} (hn : Odd n) (k : ℕ) :
    ∃ t, k ≤ t ∧ shortcutStep^[t] n = syracuse^[k] n ∧ shortcutOddCount t n = k := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨t, hkt, ht, hk⟩ := ih
    have ho : Odd (syracuse^[k] n) := by
      cases k with
      | zero => exact hn
      | succ j => rw [iterate_succ_apply']; exact syracuse_odd _
    let e := syracuseExponent (syracuse^[k] n)
    have he : 0 < e := syracuseExponent_pos_of_odd ho
    obtain ⟨hnext, hcount⟩ := shortcut_syracuse_return ho
    refine ⟨t + e, by omega, ?_, ?_⟩
    · rw [Nat.add_comm t e, iterate_add_apply, ht, iterate_succ_apply']
      exact hnext
    · rw [shortcutOddCount_add, ht, hk, hcount]

private theorem shortcut_clocks_eq_of_same_odd_count_at_odd_endpoints
    {n i j : ℕ} (hi : Odd (shortcutStep^[i] n)) (hj : Odd (shortcutStep^[j] n))
    (hcount : shortcutOddCount i n = shortcutOddCount j n) : i = j := by
  have hlt (p q : ℕ) (hp : Odd (shortcutStep^[p] n)) (hpq : p < q) :
      shortcutOddCount p n < shortcutOddCount q n := by
    obtain ⟨h, hh⟩ : ∃ h, q = p + (h+1) := ⟨q-p-1, by omega⟩
    rw [hh, shortcutOddCount_add, shortcutOddCount,
      ite_eq_right (Nat.not_even_iff_odd.mpr hp)]
    omega
  exact le_antisymm
    (le_of_not_gt fun h => (hlt j i hj h).ne hcount.symm)
    (le_of_not_gt fun h => (hlt i j hi h).ne hcount)

/-- Actual odd starts at the same offset merge at the same odd depth.
The shortcut times can differ, while the number of odd inputs agrees. -/
theorem exists_syracuse_common_hit_of_same_oddOffset {a x y : ℕ} {b : ℤ}
    (hx : Odd x) (hy : Odd y)
    (hxp : ShortcutOddOffset a x b) (hyp : ShortcutOddOffset a y b) :
    ∃ k : ℕ, syracuse^[k] x = syracuse^[k] y := by
  obtain ⟨i, j, hix, hxcount⟩ := hxp
  obtain ⟨i', j', hiy, hycount⟩ := hyp
  let z := shortcutStep^[i + i'] a
  let p := j + i'
  let q := j' + i
  have hp : shortcutStep^[p] x = z := by
    dsimp only [p, z]
    rw [Nat.add_comm j i', Nat.add_comm i i', iterate_add_apply, iterate_add_apply, hix]
  have hq : shortcutStep^[q] y = z := by
    dsimp only [q, z]
    rw [Nat.add_comm j' i, iterate_add_apply, iterate_add_apply, hiy]
  have hpc : shortcutOddCount p x = shortcutOddCount q y := by
    have hsum := congrArg (fun t : ℕ => shortcutOddCount t a) (Nat.add_comm i i')
    rw [shortcutOddCount_add i i' a, shortcutOddCount_add i' i a, hix, hiy] at hsum
    dsimp only [p, q]
    rw [shortcutOddCount_add, shortcutOddCount_add]
    omega
  let k := p + q
  obtain ⟨tx, htx, hX, hXc⟩ := exists_shortcut_clock_of_syracuse_iterate hx k
  obtain ⟨ty, hty, hY, hYc⟩ := exists_shortcut_clock_of_syracuse_iterate hy k
  have hpx : p ≤ tx := (Nat.le_add_right p q).trans htx
  have hqy : q ≤ ty := (Nat.le_add_left q p).trans hty
  have hX' : shortcutStep^[tx - p] z = syracuse^[k] x := by
    rw [← hp, ← iterate_add_apply, Nat.sub_add_cancel hpx, hX]
  have hY' : shortcutStep^[ty - q] z = syracuse^[k] y := by
    rw [← hq, ← iterate_add_apply, Nat.sub_add_cancel hqy, hY]
  have hXc' := shortcutOddCount_add p (tx-p) x
  have hYc' := shortcutOddCount_add q (ty-q) y
  rw [Nat.add_sub_of_le hpx, hp, hXc] at hXc'
  rw [Nat.add_sub_of_le hqy, hq, hYc] at hYc'
  have ho (u : ℕ) (hu : Odd u) : Odd (syracuse^[k] u) := by
    cases k with
    | zero => exact hu
    | succ h => rw [iterate_succ_apply']; exact syracuse_odd _
  have htime := shortcut_clocks_eq_of_same_odd_count_at_odd_endpoints
    (hX'.symm ▸ ho x hx) (hY'.symm ▸ ho y hy) (by omega)
  exact ⟨k, hX'.symm.trans (htime.symm ▸ hY')⟩

/-- At adjacent offsets the signed finite sum in the affine defect formula
always comes from an actual common odd-depth hit. -/
theorem shortcutLimitScore_syracuse_affine_defect_eq_sum_of_adjacent_oddOffsets
    {a n m d : ℕ} {b : ℤ} (ha : HasUnboundedOrbit a) (hn : Odd n) (hm : Odd m)
    (hphase : ShortcutOddOffset a n b) (hmphase : ShortcutOddOffset a m (b+1))
    (hscore : shortcutLimitScore m = (3 / (2 : ℝ)^d) * shortcutLimitScore n) :
    ∃ k, syracuse^[k] (syracuse n) = syracuse^[k] m ∧
      (3 * (n : ℝ) + 1) - (2 : ℝ)^d * (m : ℝ) =
        (3 * shortcutLimitScore n) * ∑ j ∈ range k,
          (1 / (3 * shortcutLimitScore (syracuse^[j] m)) -
            1 / (3 * shortcutLimitScore (syracuse^[j] (syracuse n)))) := by
  have hnext : ShortcutOddOffset a (syracuse n) (b+1) := by
    have h := (shortcutOddOffset_iff_of_iterate (syracuseExponent n)).2 hphase
    obtain ⟨hs, hc⟩ := shortcut_syracuse_return hn
    simpa only [hs, hc, Int.natCast_one] using h
  obtain ⟨k, hhit⟩ := exists_syracuse_common_hit_of_same_oddOffset (syracuse_odd n) hm hnext hmphase
  exact ⟨k, hhit, shortcutLimitScore_syracuse_affine_defect_eq_of_common_hit hn hm
    (hphase.hasUnboundedOrbit ha) (hmphase.hasUnboundedOrbit ha) hscore hhit⟩

#print axioms exists_shortcut_clock_of_syracuse_iterate
#print axioms exists_syracuse_common_hit_of_same_oddOffset
#print axioms shortcutLimitScore_syracuse_affine_defect_eq_sum_of_adjacent_oddOffsets

end CollatzConjecture
