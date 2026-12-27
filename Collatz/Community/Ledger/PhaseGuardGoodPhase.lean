import Mathlib

/-! Phase-guard good-phase selection (lean-d companion to
PhaseGuardAveraging lean-c442c5163a97, landed e9a313d9).
Abstract only: a Cesaro/sum bound yields an actual good phase
(exists t < T with tv t at most the average bound), a Markov
count bound on bad phases, and the shifted-offset form.
Sum bounds are explicit hypotheses matching the landed
PhaseGuardAveraging conclusions. Persistence, uniform gamma
and StepOnS are NOT established; no concrete kernel asserted. -/

namespace PhaseGuardGoodPhase

open Finset

/-- Good phase from a sum bound: some t < T has tv t <= S / T. -/
theorem exists_le_of_sum_le {tv : ℕ → ℝ} {S : ℝ} {T : ℕ}
    (hT : 0 < T)
    (hsum : ∑ t ∈ Finset.range T, tv t ≤ S) :
    ∃ t < T, tv t ≤ S / T := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (Finset.range T) tv
    (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  have hcard : (T : ℝ) * tv t ≤ ∑ s ∈ Finset.range T, tv s := by
    have h := Finset.card_nsmul_le_sum (Finset.range T) tv (tv t)
      (fun s hs => hmin s hs)
    simpa [Finset.card_range, nsmul_eq_mul] using h
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [le_div_iff₀ hT']
  calc tv t * T = T * tv t := by ring
    _ ≤ S := le_trans hcard hsum

/-- Markov count bound: eps times the number of bad phases
(tv t > eps) is at most the total sum, for nonnegative tv. -/
theorem eps_mul_card_bad_le_sum {tv : ℕ → ℝ} {eps : ℝ} {T : ℕ}
    (htv : ∀ t, 0 ≤ tv t) :
    eps * ((Finset.range T).filter (fun t => eps < tv t)).card
      ≤ ∑ t ∈ Finset.range T, tv t := by
  set B := (Finset.range T).filter (fun t => eps < tv t) with hB
  have h1 : eps * B.card ≤ ∑ t ∈ B, tv t := by
    have h := Finset.card_nsmul_le_sum B tv eps
      (fun t ht => le_of_lt (Finset.mem_filter.mp ht).2)
    rw [mul_comm]
    simpa [nsmul_eq_mul] using h
  refine le_trans h1 ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _)
    (fun t _ _ => htv t)

/-- Good phase at the contraction average bound: if the sum is
at most 1 / delta (landed PhaseGuardAveraging form), some
t < T has tv t <= 1 / (delta * T). -/
theorem exists_good_phase {tv : ℕ → ℝ} {δ : ℝ} {T : ℕ}
    (_hδ0 : 0 < δ) (hT : 0 < T)
    (hsum : ∑ t ∈ Finset.range T, tv t ≤ 1 / δ) :
    ∃ t < T, tv t ≤ 1 / (δ * T) := by
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le hT hsum
  rw [div_div] at hle
  exact ⟨t, ht, hle⟩

/-- Good phase at a named tolerance: if 1 / eps <= delta * T
and the sum is at most 1 / delta, some t < T has tv t <= eps. -/
theorem exists_good_phase_eps {tv : ℕ → ℝ} {δ eps : ℝ} {T : ℕ}
    (hδ0 : 0 < δ) (hT : 0 < T) (heps : 0 < eps)
    (hsum : ∑ t ∈ Finset.range T, tv t ≤ 1 / δ)
    (hbig : 1 / eps ≤ δ * T) :
    ∃ t < T, tv t ≤ eps := by
  obtain ⟨t, ht, hle⟩ := exists_good_phase hδ0 hT hsum
  refine ⟨t, ht, le_trans hle ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hδT : (0 : ℝ) < δ * T := mul_pos hδ0 hT'
  rw [div_le_iff₀ hδT]
  have h1 : (1 : ℝ) ≤ eps * (δ * T) := by
    have hmul := mul_le_mul_of_nonneg_left hbig heps.le
    rw [mul_one_div_cancel (ne_of_gt heps)] at hmul
    exact hmul
  linarith [h1]

/-- Shifted good phase: if the shifted tail sum from offset is
at most (1 - delta) ^ offset / delta (landed
PhaseGuardAveraging form), some t < T has
tv (offset + t) <= ((1 - delta) ^ offset / delta) / T. -/
theorem exists_good_phase_shift {tv : ℕ → ℝ} {δ : ℝ}
    {offset T : ℕ} (hT : 0 < T)
    (hsum : ∑ t ∈ Finset.range T, tv (offset + t)
      ≤ (1 - δ) ^ offset / δ) :
    ∃ t < T, tv (offset + t) ≤ ((1 - δ) ^ offset / δ) / T :=
  exists_le_of_sum_le hT hsum

/-- Bad-phase count at the contraction bound: eps times the
number of t < T with tv t > eps is at most 1 / delta. -/
theorem eps_mul_card_bad_le {tv : ℕ → ℝ} {δ eps : ℝ} {T : ℕ}
    (htv : ∀ t, 0 ≤ tv t)
    (hsum : ∑ t ∈ Finset.range T, tv t ≤ 1 / δ) :
    eps * ((Finset.range T).filter (fun t => eps < tv t)).card
      ≤ 1 / δ :=
  le_trans (eps_mul_card_bad_le_sum htv) hsum

end PhaseGuardGoodPhase
