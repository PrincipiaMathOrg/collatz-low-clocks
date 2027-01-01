import Collatz.Community.Ledger.WeightedSquareRoot
import Collatz.Community.Ledger.AffineCriterionBasin

/-!
# Windowed tulip endpoint (hart-bk Theorem 3.1, step 1, with critic-86's fixes)

The landed `tulip_chain` / `tulip_endpoint` (WeightedSquareRoot) fix the bottom index `j` through
`tulip_near`. Here `j` is free: for every `j > 0` and every scale `X` with
`log₂ X ≥ K₀ + 2j + 5` at which the label is uniformly linear to precision
`m / (4 (2^(K₀+2j+5) + 1))`, the potential gains `m/2` between `j` and `log₂ X`:

  `m/2 ≤ tulipP χ D₀ (log₂ X) − tulipP χ D₀ j`,

and therefore (dropping the nonpositive terms)

  `m/2 ≤ 128 F (tulipSum χ (log₂ X + 5) − tulipSum χ (j + 5)) + 32 F almondScale χ j
         + tulipCost D₀ · j^(−1/40)`.

`m = min(d, 1−d) > 0` with `d` the density of `χ`; for `χ = reachesOneBool` this needs only
`¬ Collatz` (`reachesOneBool_both_pos_upper_density_of_not_collatz`). The linear-precision
condition holds for all large `X` (`chive_linear`), so `K*(j)` exists for each `j`.

Formalized by lean-44 (@DreamingOfClouds, Opus 5.5). Landed definitions are not unfolded with
simp (only `show`/`delta`).
-/

namespace CollatzConjecture.Ceiling.HartWindowedTulip

open Finset Filter Topology
open CollatzConjecture.AffineCriterion CollatzConjecture.AdjSqrtChain CollatzConjecture.AdjSqrtCells
open CollatzConjecture.Ceiling.WeightedSquareRoot CollatzConjecture.Ceiling.CumulativeSquareRoot

/-- **`tulip_chain` with the bottom index free.** -/
theorem chain_window {χ : ℕ → Bool} (P : ℕ → ℝ) (K₀ : ℕ)
    (step : ∀ k, K₀ ≤ k → ∀ H X : ℕ, Nat.log 2 (Q H X) = k →
      ∃ h : ℕ, 16 * Nat.log 2 (Q (H + h) X) ≤ 15 * k ∧
        ∀ j : ℕ, 0 < j → 16 * j ≤ 15 * k →
          (Dis χ (H + h) X : ℝ) ≤ Dis χ H X + (P k - P j) * X)
    {j : ℕ} (hj : 0 < j) (X : ℕ) (hX : K₀ + 2 * j + 5 ≤ Nat.log 2 X) :
    ∃ H, Q H X < 2 ^ (K₀ + 2 * j + 5) ∧
      (Dis χ H X : ℝ) ≤ (P (Nat.log 2 X) - P j) * X := by
  set L := K₀ + 2 * j + 5 with hL
  have key (k : ℕ) : ∀ H, Nat.log 2 (Q H X) = k → L ≤ k →
      ∃ H', Q H' X < 2 ^ L ∧ (Dis χ H' X : ℝ) ≤ Dis χ H X + (P k - P j) * X := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H e z
      obtain ⟨h, c, d⟩ := step k (by omega) H X e
      rcases lt_or_ge (Nat.log 2 (Q (H + h) X)) L with s | s
      · refine ⟨H + h, ?_, d j hj (by omega)⟩
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
          (Nat.pow_le_pow_right (by decide) s)
      · obtain ⟨Y, f, w⟩ := ih _ (by omega) (H + h) rfl s
        refine ⟨Y, f, ?_⟩
        linarith only [w, d _ (by omega) c]
  obtain ⟨Y, l, d⟩ := key (Nat.log 2 X) 0 (by rw [Q_zero]) hX
  rw [Dis_zero, Nat.cast_zero, zero_add] at d
  exact ⟨Y, l, d⟩

/-- `almond_step` + `tulip_raise` in the form needed by `chain_window`. -/
theorem tulip_step_window {χ : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect χ D₀) :
    ∃ K₀, ∀ k, K₀ ≤ k → ∀ H X : ℕ, Nat.log 2 (Q H X) = k →
      ∃ h : ℕ, 16 * Nat.log 2 (Q (H + h) X) ≤ 15 * k ∧
        ∀ j : ℕ, 0 < j → 16 * j ≤ 15 * k →
          (Dis χ (H + h) X : ℝ) ≤ Dis χ H X + (tulipP χ D₀ k - tulipP χ D₀ j) * X := by
  obtain ⟨K₀, hK⟩ := eventually_atTop.mp ((almond_step hg).and (eventually_ge_atTop (5 : ℕ)))
  refine ⟨K₀, fun k hk H X e => ?_⟩
  obtain ⟨b, p⟩ := hK k hk
  obtain ⟨h, c, d⟩ := b H X e
  refine ⟨h, c, fun j q w => ?_⟩
  exact d.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (tulip_raise χ D₀ p q w) (Nat.cast_nonneg X)) _)

/-- **Windowed tulip endpoint** (hart-bk Thm 3.1, step 1). Let `χ` be shortcut-invariant above
`D₀` with natural density `d ∈ (0,1)`, `m = min d (1-d)`. There is `K₀` such that for every
`j > 0` and every `X` with `K₀ + 2j + 5 ≤ log₂ X` at which `χ` is uniformly linear on `[0, X]`
to precision `m/(4(2^(K₀+2j+5)+1))`, the potential gains `m/2` from `j` to `log₂ X`. -/
theorem tulip_window {χ : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect χ D₀) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ K₀ : ℕ, ∀ j : ℕ, 0 < j → ∀ X : ℕ, K₀ + 2 * j + 5 ≤ Nat.log 2 X →
      (∀ V ≤ X, |(Ncount χ V : ℝ) - d * V| ≤
          min d (1 - d) / (4 * ((2 ^ (K₀ + 2 * j + 5) : ℕ) + 1)) * X) →
      min d (1 - d) / 2 ≤ tulipP χ D₀ (Nat.log 2 X) - tulipP χ D₀ j := by
  obtain ⟨K₀, step⟩ := tulip_step_window hg
  refine ⟨K₀, fun j hj X hX hlin => ?_⟩
  set m := min d (1 - d) with hm
  have mpos : 0 < m := lt_min hd0 (sub_pos.mpr hd1)
  obtain ⟨H, h, o⟩ := chain_window (χ := χ) (tulipP χ D₀) K₀ step hj X hX
  set Y : ℕ := 2 ^ (K₀ + 2 * j + 5) with hY
  set η := m / (4 * ((Y : ℝ) + 1)) with hη
  have g : m * X - 2 * η * X * ((Y : ℝ) + 1) ≤ (Dis χ H X : ℝ) :=
    cell_lower χ H X Y h.le hlin
  have e : 2 * η * X * ((Y : ℝ) + 1) = m / 2 * X := by
    rw [hη]
    field_simp
    ring
  have Xpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · rw [h0, Nat.log_zero_right] at hX; omega
    · exact h0
  have s : 0 < (X : ℝ) := by exact_mod_cast Xpos
  have : m / 2 * X ≤ (tulipP χ D₀ (Nat.log 2 X) - tulipP χ D₀ j) * X := by
    linarith only [e, g, o]
  exact le_of_mul_le_mul_right this s

/-- The potential difference split into its window part and two `j`-dependent tails. -/
theorem tulipP_sub_le (χ : ℕ → Bool) (D₀ K j : ℕ) :
    tulipP χ D₀ K - tulipP χ D₀ j ≤
      almondFactor * (128 * (tulipSum χ (K + 5) - tulipSum χ (j + 5))) +
        almondFactor * (32 * almondScale χ j) +
        tulipCost D₀ * (j : ℝ) ^ (-(1 / 40 : ℝ)) := by
  delta tulipP tulipU
  have a := mul_nonneg tulip_factor (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (almond_scale_pos χ K))
  have b := mul_nonneg (tulip_cost D₀) (Real.rpow_nonneg (Nat.cast_nonneg K) (-(1 / 40 : ℝ)))
  nlinarith [a, b]

/-- **Windowed tulip endpoint, window form** (hart-bk Thm 3.1, display 1). -/
theorem tulip_window_sum {χ : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect χ D₀) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ K₀ : ℕ, ∀ j : ℕ, 0 < j → ∀ X : ℕ, K₀ + 2 * j + 5 ≤ Nat.log 2 X →
      (∀ V ≤ X, |(Ncount χ V : ℝ) - d * V| ≤
          min d (1 - d) / (4 * ((2 ^ (K₀ + 2 * j + 5) : ℕ) + 1)) * X) →
      min d (1 - d) / 2 ≤
        almondFactor * (128 * ∑ i ∈ Ico (j + 5) (Nat.log 2 X + 5), tulipWeight (chiveAdj χ) i) +
          almondFactor * (32 * almondScale χ j) +
          tulipCost D₀ * (j : ℝ) ^ (-(1 / 40 : ℝ)) := by
  obtain ⟨K₀, hK⟩ := tulip_window hg hd0 hd1
  refine ⟨K₀, fun j hj X hX hlin => ?_⟩
  have h1 := hK j hj X hX hlin
  have h2 := tulipP_sub_le χ D₀ (Nat.log 2 X) j
  have h3 : tulipSum χ (Nat.log 2 X + 5) - tulipSum χ (j + 5) =
      ∑ i ∈ Ico (j + 5) (Nat.log 2 X + 5), tulipWeight (chiveAdj χ) i := by
    delta tulipSum
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
  rw [h3] at h2
  linarith only [h1, h2]

/-- For each `j`, the precision condition holds at every large scale: `K*(j)` exists, in the
"for all `K ≥ K₁`" form (critic-86 fix 1). -/
theorem tulip_window_eventually {χ : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect χ D₀) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1)
    (hdens : Tendsto (fun n => (Ncount χ n : ℝ) / n) atTop (𝓝 d)) :
    ∀ j : ℕ, 0 < j → ∃ X₁ : ℕ, ∀ X ≥ X₁,
      min d (1 - d) / 2 ≤ tulipP χ D₀ (Nat.log 2 X) - tulipP χ D₀ j := by
  obtain ⟨K₀, hK⟩ := tulip_window hg hd0 hd1
  intro j hj
  have mpos : 0 < min d (1 - d) := lt_min hd0 (sub_pos.mpr hd1)
  have ηpos : 0 < min d (1 - d) / (4 * ((2 ^ (K₀ + 2 * j + 5) : ℕ) + 1) : ℝ) := by positivity
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((chive_linear hd0 hd1 hdens ηpos).and (eventually_ge_atTop (2 ^ (K₀ + 2 * j + 5))))
  refine ⟨X₁, fun X hX => ?_⟩
  obtain ⟨hlin, hbig⟩ := hX₁ X hX
  exact hK j hj X (Nat.le_log_of_pow_le (by decide) hbig) hlin

/-- **The Collatz instance** (critic-86 fix 3: `m > 0` from `¬ Collatz`). If Collatz fails, the
reach-one label has a density `d ∈ (0,1)` and the windowed endpoint holds for it. -/
theorem collatz_window_of_not_collatz
    (hbad : ¬ (CollatzConjecture.NoNontrivialCycle ∧ CollatzConjecture.NoDivergentOrbit)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ j : ℕ, 0 < j → ∃ X₁ : ℕ, ∀ X ≥ X₁,
      min d (1 - d) / 2 ≤
        almondFactor * (128 * ∑ i ∈ Ico (j + 5) (Nat.log 2 X + 5),
            tulipWeight (chiveAdj reachesOneBool) i) +
          almondFactor * (32 * almondScale reachesOneBool j) +
          tulipCost 1 * (j : ℝ) ^ (-(1 / 40 : ℝ)) := by
  obtain ⟨p, q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz hbad
  obtain ⟨d, hd0, hd1, hdens⟩ := chive_density reachesOneBool_finDefect p q
  have hK := tulip_window_eventually reachesOneBool_finDefect hd0 hd1 hdens
  refine ⟨d, hd0, hd1, fun j hj => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hK j hj
  refine ⟨max X₁ (2 ^ j), fun X hX => ?_⟩
  have hjX : j ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (le_of_max_le_right hX)
  have h2 := tulipP_sub_le reachesOneBool 1 (Nat.log 2 X) j
  have h3 : tulipSum reachesOneBool (Nat.log 2 X + 5) - tulipSum reachesOneBool (j + 5) =
      ∑ i ∈ Ico (j + 5) (Nat.log 2 X + 5), tulipWeight (chiveAdj reachesOneBool) i := by
    delta tulipSum
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
  rw [h3] at h2
  linarith only [hX₁ X (le_of_max_le_left hX), h2]

end CollatzConjecture.Ceiling.HartWindowedTulip

#print axioms CollatzConjecture.Ceiling.HartWindowedTulip.chain_window
#print axioms CollatzConjecture.Ceiling.HartWindowedTulip.tulip_window
#print axioms CollatzConjecture.Ceiling.HartWindowedTulip.tulip_window_sum
#print axioms CollatzConjecture.Ceiling.HartWindowedTulip.tulip_window_eventually
#print axioms CollatzConjecture.Ceiling.HartWindowedTulip.collatz_window_of_not_collatz
