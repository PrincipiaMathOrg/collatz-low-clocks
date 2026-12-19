import Mathlib
import Collatz.Community.Ledger.BasinOneMass

/-! # Predecessor counts beat every power below one

The ledger's predecessor-density theorem (`positiveUnitPredecessorMass_fromMazur`) gives, for
every positive target `a` prime to `3`, a positive lower density of starts whose orbit meets
`a`. A set of positive lower density has more than `x^γ` elements up to `x` for every `γ < 1`
and all large `x`, so the classical power lower bounds for `π_a(x) = #{n ≤ x : n → a}` hold
with every exponent below one:

* `predecessor_count_rpow`: `x^γ < π_a(x)` eventually (exponent `0.84` is Krasikov–Lagarias
  2003, Theorem 1.1; `0.9145` is Allikvere 2026);
* `predecessor_count_scaled_rpow`: `x^γ < #{n ≤ a x : n → a}` eventually (exponent `0.48` is
  Wirsching 1993, Theorem 3);
* `odd_basin_count_rpow`: `x^γ < #{b < x : b odd, b → 1}` eventually (exponent `3/10` is
  Sander 1990, Theorem 2).

These are corollaries of the density theorem, not formalizations of the cited proofs.
-/

namespace CollatzConjecture.PredecessorPowerBounds

open CollatzConjecture Finset Filter

attribute [local instance] Classical.propDecidable

/-- A sequence that eventually dominates `δ x` with `δ > 0` eventually exceeds `x^γ` for every
`γ < 1`. -/
theorem eventually_rpow_lt_of_linear {c : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ}
    (h : ∀ N ≥ N₀, δ * N ≤ c N) {γ : ℝ} (hγ : γ < 1) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, (x : ℝ) ^ γ < c x := by
  have ht : Tendsto (fun x : ℕ => (x : ℝ) ^ (1 - γ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (ht.eventually_gt_atTop (1 / δ))
  refine ⟨max (max x₁ N₀) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := Nat.cast_pos.2 hx1
  have h1 : 1 / δ < (x : ℝ) ^ (1 - γ) :=
    hx₁ x (le_trans (le_trans (le_max_left x₁ N₀) (le_max_left _ 1)) hx)
  have h2 : δ * x ≤ c x :=
    h x (le_trans (le_trans (le_max_right x₁ N₀) (le_max_left _ 1)) hx)
  have hsplit : (x : ℝ) = (x : ℝ) ^ γ * (x : ℝ) ^ (1 - γ) := by
    have e : γ + (1 - γ) = 1 := by ring
    rw [← Real.rpow_add hxpos, e, Real.rpow_one]
  have hpos : 0 < (x : ℝ) ^ γ := Real.rpow_pos_of_pos hxpos γ
  have h3 : 1 < δ * (x : ℝ) ^ (1 - γ) := by
    have h := (div_lt_iff₀ hδ).1 h1
    rwa [mul_comm] at h
  have h4 : (x : ℝ) ^ γ * 1 < (x : ℝ) ^ γ * (δ * (x : ℝ) ^ (1 - γ)) :=
    mul_lt_mul_of_pos_left h3 hpos
  rw [mul_one] at h4
  calc (x : ℝ) ^ γ < (x : ℝ) ^ γ * (δ * (x : ℝ) ^ (1 - γ)) := h4
    _ = δ * ((x : ℝ) ^ γ * (x : ℝ) ^ (1 - γ)) := by ring
    _ = δ * x := by rw [← hsplit]
    _ ≤ c x := h2

/-- The predecessor density theorem as a count: `δ N ≤ #{n ≤ N : n → a}` for large `N`. -/
theorem predecessor_count_linear (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ * N ≤ (((Icc 1 N).filter (reachesTarget a)).card : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := positiveUnitPredecessorMass_fromMazur a ha h3
  refine ⟨δ, hδ, max N₀ 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  have hf : predecessorFraction a N =
      (((Icc 1 N).filter (reachesTarget a)).card : ℝ) / N :=
    OddUnitBridge.positiveStartsFraction_eq_icc_count (reachesTarget a) N
  have h' := h N hN0
  rw [hf] at h'
  exact (le_div_iff₀ hNr).mp h'

/-- For every positive `a` prime to `3` and every `γ < 1`, the number of `n ≤ x` whose orbit
meets `a` exceeds `x^γ` for all large `x`. -/
theorem predecessor_count_rpow (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) {γ : ℝ} (hγ : γ < 1) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ γ < (((Icc 1 x).filter (reachesTarget a)).card : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := predecessor_count_linear a ha h3
  exact eventually_rpow_lt_of_linear
    (c := fun x => (((Icc 1 x).filter (reachesTarget a)).card : ℝ)) hδ h hγ

/-- The same count up to `a x`, Wirsching's normalization. -/
theorem predecessor_count_scaled_rpow (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) {γ : ℝ}
    (hγ : γ < 1) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ γ < (((Icc 1 (a * x)).filter (reachesTarget a)).card : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := predecessor_count_linear a ha h3
  refine eventually_rpow_lt_of_linear
    (c := fun x => (((Icc 1 (a * x)).filter (reachesTarget a)).card : ℝ)) (N₀ := N₀) hδ
    (fun N hN => ?_) hγ
  have hle : N ≤ a * N := Nat.le_mul_of_pos_left N ha
  have h' := h (a * N) (le_trans hN hle)
  have hcast : (N : ℝ) ≤ ((a * N : ℕ) : ℝ) := by exact_mod_cast hle
  show δ * (N : ℝ) ≤ (((Icc 1 (a * N)).filter (reachesTarget a)).card : ℝ)
  exact le_trans (mul_le_mul_of_nonneg_left hcast hδ.le) h'

/-- For every `γ < 1`, the number of odd `b < x` reaching `1` exceeds `x^γ` for all large
`x`. -/
theorem odd_basin_count_rpow {γ : ℝ} (hγ : γ < 1) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ γ < (((range x).filter fun b => Odd b ∧ ReachesOne b).card : ℝ) := by
  obtain ⟨δ, hδ, M₀, h⟩ := BasinOneMass.oddUnit_basin_lower_density
  refine eventually_rpow_lt_of_linear
    (c := fun x => (((range x).filter fun b => Odd b ∧ ReachesOne b).card : ℝ))
    (δ := δ / 2) (N₀ := M₀ + 2) (by positivity) (fun N hN => ?_) hγ
  have h' := h (N - 1) (by omega)
  have hsub : OddUnitCounting.oddUnitSources ReachesOne (N - 1) ⊆
      (range N).filter fun b => Odd b ∧ ReachesOne b := by
    intro u hu
    obtain ⟨hu1, hu2, hu3, -, hu5⟩ :=
      (OddUnitCounting.mem_oddUnitSources ReachesOne (N - 1) u).1 hu
    exact mem_filter.2 ⟨mem_range.2 (by omega), hu3, hu5⟩
  have hcard : ((OddUnitCounting.oddUnitSources ReachesOne (N - 1)).card : ℝ) ≤
      (((range N).filter fun b => Odd b ∧ ReachesOne b).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  rw [hcast] at h'
  show δ / 2 * (N : ℝ) ≤ (((range N).filter fun b => Odd b ∧ ReachesOne b).card : ℝ)
  nlinarith [mul_nonneg hδ.le (sub_nonneg.2 hN2), h', hcard]

end CollatzConjecture.PredecessorPowerBounds
