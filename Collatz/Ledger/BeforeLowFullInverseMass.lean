import Collatz.Ledger.BeforeLowInverseMass
import Collatz.Ledger.SyracuseSiblingGuard

/-!
# Finite before-low mass including nonunit leaves

The unit leaves contribute under the landing floor. A nonunit leaf maps
injectively to a unit leaf with two extra shortcut clocks and the same odd
depth. Applying the unit bound to both sets at the same sample size gives
the full bound with one fifth of the original constant.
-/

namespace CollatzConjecture

open Filter Function

/-- At positive odd depth, all high odd leaves have total affine weight
bounded by the actual before-low mass under the uniform landing floor. -/
theorem finite_inverse_weight_le_beforeLow (hfloor : UniformLowLandingLowerBound) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (R z k : ℕ) (S : Finset ℕ) (clock : ℕ → ℕ), HasUnboundedOrbit z → 0 < k →
      (∀ u ∈ S, R < u ∧ Odd u ∧ reachesTargetBeforeLow R z u ∧
        shortcutStep^[clock u] u = z ∧ shortcutOddCount (clock u) u = k) →
      ∀ᶠ N : ℕ in atTop,
        c * (∑ u ∈ S, (3 : ℝ) ^ k / (2 : ℝ) ^ clock u) ≤
          (z : ℝ) * positiveStartsFraction (reachesTargetBeforeLow R z) N := by
  classical
  obtain ⟨c, hc, hunit⟩ := finite_unit_inverse_weight_le_beforeLow hfloor
  refine ⟨c / 5, by positivity, ?_⟩
  intro R z k S clock hz hk hS
  let U := S.filter (fun u => ¬ 3 ∣ u)
  let V := S.filter (fun u => 3 ∣ u)
  let repair : ℕ ↪ ℕ := ⟨fun u => 4 * u + 1, by
    intro u v he
    change 4 * u + 1 = 4 * v + 1 at he
    omega⟩
  let W := V.map repair
  let repairedClock (v : ℕ) := clock ((v - 1) / 4) + 2
  have hrepairClock (u : ℕ) : repairedClock (repair u) = clock u + 2 := by
    change clock ((4 * u + 1 - 1) / 4) + 2 = clock u + 2
    rw [show (4 * u + 1 - 1) / 4 = u by omega]
  have hU : ∀ u ∈ U, R < u ∧ Odd u ∧ ¬ 3 ∣ u ∧ reachesTargetBeforeLow R z u ∧
        shortcutStep^[clock u] u = z ∧ shortcutOddCount (clock u) u = k := by
    intro u hu
    obtain ⟨hu, hunit'⟩ := Finset.mem_filter.mp hu
    obtain ⟨huR, ho, hpath, he, hcount⟩ := hS u hu
    exact ⟨huR, ho, hunit', hpath, he, hcount⟩
  have hW : ∀ v ∈ W, R < v ∧ Odd v ∧ ¬ 3 ∣ v ∧ reachesTargetBeforeLow R z v ∧
        shortcutStep^[repairedClock v] v = z ∧ shortcutOddCount (repairedClock v) v = k := by
    intro v hv
    obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hv
    change 4 * u + 1 = v at he
    subst v
    obtain ⟨hu, hthree⟩ := Finset.mem_filter.mp hu
    obtain ⟨huR, huo, hpath, htarget, hcount⟩ := hS u hu
    obtain ⟨hvo, hvunit, huv, _, _, _⟩ := syracuse_nonunit_sibling_repair huo hthree
    have hclock : 0 < clock u := by
      have hle := shortcutOddCount_le (clock u) u
      rw [hcount] at hle
      exact hk.trans_le hle
    have hzu : z ≠ u := by
      intro heq
      have huu : HasUnboundedOrbit u := heq ▸ hz
      have hsame : shortcutStep^[clock u] u = shortcutStep^[0] u := by
        rw [htarget, iterate_zero_apply, heq]
      exact (Nat.ne_of_gt hclock) (injective_shortcutIterates_of_hasUnboundedOrbit huu hsame)
    obtain ⟨hshift, hoddShift⟩ := shortcut_sibling_repair_clock_and_oddCount huo hclock
    have hclockEq : repairedClock (4 * u + 1) = clock u + 2 := hrepairClock u
    refine ⟨huR.trans huv, hvo, hvunit,
      reachesTargetBeforeLow_four_mul_add_one huo huR hzu hpath, ?_, ?_⟩
    · rw [hclockEq]
      exact hshift.trans htarget
    · rw [hclockEq]
      exact hoddShift.trans hcount
  let w (u : ℕ) : ℝ := (3 : ℝ) ^ k / (2 : ℝ) ^ clock u
  let wRepair (v : ℕ) : ℝ := (3 : ℝ) ^ k / (2 : ℝ) ^ repairedClock v
  have hpartition : (∑ u ∈ V, w u) + (∑ u ∈ U, w u) = ∑ u ∈ S, w u :=
    Finset.sum_filter_add_sum_filter_not S (fun u => 3 ∣ u) w
  have hweight (u : ℕ) : w u = 4 * wRepair (repair u) := by
    dsimp only [w, wRepair]
    rw [hrepairClock, pow_add (2 : ℝ) (clock u) 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hpow : (2 : ℝ) ^ clock u ≠ 0 := by positivity
    field_simp [hpow]
  have hrepairedSum : (∑ u ∈ V, w u) = 4 * (∑ v ∈ W, wRepair v) := by
    change _ = 4 * (∑ v ∈ V.map repair, wRepair v)
    rw [Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun u _ => hweight u)
  filter_upwards [hunit R z k U clock hz hU, hunit R z k W repairedClock hz hW] with N hUN hWN
  let B := (z : ℝ) * positiveStartsFraction (reachesTargetBeforeLow R z) N
  change c * (∑ u ∈ U, w u) ≤ B at hUN
  change c * (∑ v ∈ W, wRepair v) ≤ B at hWN
  have hB : c * (∑ u ∈ S, w u) ≤ 5 * B := by
    calc
      _ = c * (∑ u ∈ U, w u) + 4 * (c * (∑ v ∈ W, wRepair v)) := by
        rw [← hpartition, hrepairedSum]
        ring
      _ ≤ B + 4 * B := add_le_add hUN (mul_le_mul_of_nonneg_left hWN (by norm_num))
      _ = _ := by ring
  change (c / 5) * (∑ u ∈ S, w u) ≤ B
  calc
    _ = (c * (∑ u ∈ S, w u)) / 5 := by ring
    _ ≤ B := (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).2 (by simpa only [mul_comm B] using hB)

end CollatzConjecture
