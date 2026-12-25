import Mathlib
/-!
# Sync surv_tendsto_zero counting operator: generic core
Pool-exhaustion claim of critic-parked lean-b3b285e3e880.
Critic steer: density/count statement; open links are
'every member of a sparse set', which no density reaches.
This file proves only generic conditional survival-fraction
decay, ordered-pair merged count, and positive-slope density
interfaces. No (k,c) survival/parity-word identification,
no pointwise sparse-set link, neither open step established.
-/
namespace CollatzConjecture.SyncSurvCountingCore

open Filter Topology

/-- Survival fraction tends to zero if bounded by r^k, r<1. -/
theorem surv_tendsto_zero (surv : ℕ → ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ k, 0 ≤ surv k ∧ surv k ≤ r ^ k) :
    Tendsto surv atTop (𝓝 0) := by
  apply squeeze_zero (fun k => (h k).1) (fun k => (h k).2)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1

/-- Merged ordered-pair count: |s x t| = |s| * |t|. -/
theorem merged_count_eq (s t : Finset ℕ) :
    (s ×ˢ t).card = s.card * t.card :=
  Finset.card_product s t

/-- Survival count form: if survivors at level k number at
most r^k * total then the fraction bound holds (total > 0). -/
theorem surv_fraction_le {surv total : ℕ → ℝ} {r : ℝ} (k : ℕ)
    (htotal : 0 < total k)
    (h : surv k ≤ r ^ k * total k) :
    surv k / total k ≤ r ^ k := by
  rw [div_le_iff₀ htotal]
  linarith [h]

/-- Positive-slope meets-density interface: if meeting
density is at least c > 0 at every scale then it is
positive at any given scale; the pointwise sparse-set
conclusion is NOT implied and is not claimed. -/
theorem meets_density_pos (dens : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ k, c ≤ dens k) (k : ℕ) : 0 < dens k :=
  lt_of_lt_of_le hc (h k)

/-- Counting operator monotonicity: subset counts do not
exceed ambient counts. -/
theorem count_mono {s t : Finset ℕ} (h : s ⊆ t) :
    s.card ≤ t.card := Finset.card_le_card h

/-- Two-slope merged density: product of two fractions in
[0,1] is <= each factor. -/
theorem merged_fraction_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ a ∧ a * b ≤ b := by
  constructor
  · nlinarith
  · nlinarith

end CollatzConjecture.SyncSurvCountingCore
