import Collatz.Ledger.ShortcutCriticalEntryTail

/-! # First-hit records under extension past an anchor -/

namespace CollatzConjecture

open Function

/-- The accumulated logarithmic correction along a shortcut prefix. -/
noncomputable def shortcutPrefixCorrection (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)

theorem shortcutPrefixCorrection_add (i j n : ℕ) :
    shortcutPrefixCorrection (i + j) n = shortcutPrefixCorrection i n +
      shortcutPrefixCorrection j (shortcutStep^[i] n) := by
  unfold shortcutPrefixCorrection
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_comm i k, iterate_add_apply]

/-- A hit to `y` at clock `k` with no earlier visit to `y`. -/
def ShortcutFirstHitAt (y n k : ℕ) : Prop :=
  shortcutStep^[k] n = y ∧ ∀ j < k, shortcutStep^[j] n ≠ y

theorem shortcutReachesTarget_iff_exists_firstHit {y n : ℕ} :
    shortcutReachesTarget y n ↔ ∃ k, ShortcutFirstHitAt y n k := by
  constructor
  · intro h
    classical
    exact ⟨Nat.find h, Nat.find_spec h, fun j hj he => (not_le_of_gt hj) (Nat.find_min' h he)⟩
  · rintro ⟨k, hk, _⟩
    exact ⟨k, hk⟩

private theorem shortcutHitClocks_eq_of_unbounded {y n k l : ℕ} (hy : HasUnboundedOrbit y)
    (hk : shortcutStep^[k] n = y) (hl : shortcutStep^[l] n = y) : k = l := by
  have h := (shortcutWitnessLags_eq hy (n := n) (i := k) (i' := l) (j := 0) (j' := 0)
    (by simpa using hk) (by simpa using hl)).1
  omega

/-- A hit to an earlier anchor followed by a given segment is the first
hit to the later target when that target escapes. -/
theorem ShortcutFirstHitAt.append_of_unbounded {x y n k h : ℕ}
    (hx : ShortcutFirstHitAt x n k) (hxy : shortcutStep^[h] x = y) (hy : HasUnboundedOrbit y) :
    ShortcutFirstHitAt y n (k + h) := by
  have he : shortcutStep^[k + h] n = y := by rw [Nat.add_comm, iterate_add_apply, hx.1, hxy]
  exact ⟨he, fun j hj hjy => hj.ne (shortcutHitClocks_eq_of_unbounded hy hjy he)⟩

/-- A test on the source and the time, odd count and correction of its first hit. -/
def shortcutFirstHitProfile (y : ℕ) (E : ℕ → ℕ → ℕ → ℝ → Prop) (n : ℕ) : Prop :=
  ∃ k, ShortcutFirstHitAt y n k ∧
    E n k (shortcutOddCount k n) (shortcutPrefixCorrection k n)

/-- Every inherited visitor's record is translated by exactly the clock,
odd count, and correction of the connecting segment. -/
theorem shortcutFirstHitProfile_shear {x y n h : ℕ}
    (hxy : shortcutStep^[h] x = y) (hy : HasUnboundedOrbit y) (E : ℕ → ℕ → ℕ → ℝ → Prop) :
    (shortcutFirstHitProfile y E n ∧ shortcutReachesTarget x n) ↔
      shortcutFirstHitProfile x (fun z k g c =>
        E z (k + h) (g + shortcutOddCount h x) (c + shortcutPrefixCorrection h x)) n := by
  constructor
  · rintro ⟨⟨l, hl, hE⟩, hx⟩
    obtain ⟨k, hk⟩ := shortcutReachesTarget_iff_exists_firstHit.mp hx
    have he := hk.append_of_unbounded hxy hy
    have hclock := shortcutHitClocks_eq_of_unbounded hy hl.1 he.1
    rw [hclock, shortcutOddCount_add, shortcutPrefixCorrection_add, hk.1] at hE
    exact ⟨k, hk, hE⟩
  · rintro ⟨k, hk, hE⟩
    refine ⟨⟨k + h, hk.append_of_unbounded hxy hy, ?_⟩, ⟨k, hk.1⟩⟩
    rwa [shortcutOddCount_add, shortcutPrefixCorrection_add, hk.1]

/-- For every profile test and finite sample, the later mass splits into
the translated inherited part and exactly the selected visitors missing the anchor. -/
theorem positiveStartsFraction_firstHitProfile_shear {x y h : ℕ}
    (hxy : shortcutStep^[h] x = y) (hy : HasUnboundedOrbit y)
    (E : ℕ → ℕ → ℕ → ℝ → Prop) (N : ℕ) :
    positiveStartsFraction (shortcutFirstHitProfile y E) N =
      positiveStartsFraction (shortcutFirstHitProfile x (fun z k g c =>
        E z (k + h) (g + shortcutOddCount h x) (c + shortcutPrefixCorrection h x))) N +
      positiveStartsFraction (fun n => shortcutFirstHitProfile y E n ∧ ¬shortcutReachesTarget x n) N := by
  rw [positiveStartsFraction_inter_add_inter_not (shortcutFirstHitProfile y E)
    (shortcutReachesTarget x) N]
  congr 1
  apply le_antisymm
  · exact positiveStartsFraction_mono (fun _ hn =>
      (shortcutFirstHitProfile_shear hxy hy E).mp hn) N
  · exact positiveStartsFraction_mono (fun _ hn =>
      (shortcutFirstHitProfile_shear hxy hy E).mpr hn) N

/-- Removing the incoming correction leaves a statistic constant on each
clock-and-odd-count cell, for any prescribed later endpoint. -/
theorem anchoredReturn_logGap_sub_incomingCorrection {n x y k : ℕ} (hn : 0 < n)
    (hx : shortcutStep^[k] n = x) :
    Real.log (y : ℝ) - Real.log (n : ℝ) - shortcutPrefixCorrection k n =
      Real.log (y : ℝ) - Real.log (x : ℝ) + shortcutParityDrift k n := by
  have hl := log_shortcutIterate_eq_parityDrift_add_correction hn k
  rw [hx] at hl
  unfold shortcutPrefixCorrection
  linarith

/-- The outgoing correction is exactly the threshold for a contracting
combined coefficient after the incoming correction has been removed. -/
theorem anchoredReturn_contracting_iff {n x y k h : ℕ} (hn : 0 < n)
    (hx : shortcutStep^[k] n = x) (hy : shortcutStep^[h] x = y) :
    shortcutParityDrift (k + h) n < 0 ↔
      Real.log (y : ℝ) - Real.log (n : ℝ) - shortcutPrefixCorrection k n <
        shortcutPrefixCorrection h x := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
  have hxpos : 0 < x := by rw [← hx, ← hi]; exact iterate_collatzStep_pos hn i
  have hl := log_shortcutIterate_eq_parityDrift_add_correction hxpos h
  rw [hy] at hl
  rw [anchoredReturn_logGap_sub_incomingCorrection hn hx, shortcutParityDrift_add, hx]
  unfold shortcutPrefixCorrection
  constructor <;> intro hlt <;> linarith

/-- For an escaping source whose prefix stays high, a contracting
coefficient can raise the actual height only within the dyadic correction allowance. -/
theorem shortcutLogGain_lt_of_contracting_of_dyadicLower {n k a : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hlow : ∀ j < k, 2^a ≤ shortcutStep^[j] n)
    (hcontracting : shortcutParityDrift k n < 0) :
    Real.log (shortcutStep^[k] n : ℝ) - Real.log (n : ℝ) <
      300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a := by
  have hl := log_shortcutIterate_eq_parityDrift_add_correction hn k
  have hc := shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hn hu hlow
  linarith only [hl, hc, hcontracting]

/-- The increase in collision count from adding visits to clock cells
is bounded by twice the cell cap times the number of added visits. -/
theorem sum_sq_collision_gain_le_of_cell_cap {ι : Type*} (cells : Finset ι)
    (a b : ι → ℝ) {C : ℝ}
    (ha : ∀ i ∈ cells, 0 ≤ a i) (hb : ∀ i ∈ cells, 0 ≤ b i)
    (hcap : ∀ i ∈ cells, a i + b i ≤ C) :
    let gain := (∑ i ∈ cells, (a i + b i)^2) - ∑ i ∈ cells, (a i)^2
    0 ≤ gain ∧ gain ≤ 2 * C * ∑ i ∈ cells, b i := by
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    have h := mul_nonneg (show 0 ≤ 2 * a i + b i by linarith [ha i hi, hb i hi]) (hb i hi)
    nlinarith only [h]
  · apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_right
      (show 2 * a i + b i ≤ 2 * C by linarith [hb i hi, hcap i hi]) (hb i hi)
    nlinarith only [h]

end CollatzConjecture
