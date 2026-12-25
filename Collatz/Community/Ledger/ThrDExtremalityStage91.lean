import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage90

/-! Stage 91 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): limsup/liminf bounds for the scaled threshold.
For any choice z : ℕ → ℝ with z D ∈ (2,3] for D ≥ 3, the scaled
threshold sequence 2^D * thr_D(z D) satisfies
limsup ≤ 9/32 and 5/24 ≤ liminf, from the stage-90 window
5/24 < 2^D * thr_D < 9/32 + 1/2^D.  Equality of limsup/liminf
(which needs z D approaching the endpoints along a subsequence)
is NOT established here. -/

namespace CollatzConjecture.ThrDExtremalityStage91

open Filter

/-- Scaled threshold at level D with parameter z. -/
noncomputable def scaledThr (z : ℕ → ℝ) (D : ℕ) : ℝ :=
  2 ^ D * min ((2 * z D + 1 / 2)
      / (2 * (z D * 2 ^ (D + 2)) - z D - 9 / 4))
    ((5 / 2) / ((z D * 2 ^ (D + 2)) - 9 / 4))

theorem scaledThr_bounds (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (D : ℕ) (hD : 3 ≤ D) :
    5 / 24 < scaledThr z D ∧ scaledThr z D < 9 / 32 + 1 / 2 ^ D :=
  ThrDExtremalityStage90.scaled_thr_bounds D hD (z D) (hz D hD).1 (hz D hD).2

/-- Eventually the scaled threshold is below 9/32 + ε. -/
theorem eventually_scaledThr_lt (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D →
      5 / 24 < scaledThr z D ∧ scaledThr z D < 9 / 32 + ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨max n 3, fun D hD => ?_⟩
  have hD3 : 3 ≤ D := le_trans (le_max_right n 3) hD
  have hDn : n ≤ D := le_trans (le_max_left n 3) hD
  have hpow : (1 : ℝ) / 2 ^ D ≤ (1 / 2) ^ n := by
    rw [← one_div_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hDn
  obtain ⟨hlo, hhi⟩ := scaledThr_bounds z hz D hD3
  exact ⟨hlo, lt_of_lt_of_le hhi (by linarith [lt_of_le_of_lt hpow hn])⟩

theorem limsup_scaledThr_le (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3) :
    limsup (scaledThr z) atTop ≤ 9 / 32 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_scaledThr_lt z hz ε hε
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_eventually_le atTop
    filter_upwards [eventually_ge_atTop 3] with D hD
    exact (scaledThr_bounds z hz D hD).1.le
  · filter_upwards [eventually_ge_atTop N] with D hD
    exact (hN D hD).2.le

theorem le_liminf_scaledThr (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3) :
    5 / 24 ≤ liminf (scaledThr z) atTop := by
  apply le_liminf_of_le
  · apply IsCoboundedUnder.of_frequently_le (a := 1)
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 3] with D hD
    have hpos : (0 : ℝ) < 1 / 2 ^ D := by positivity
    have h8 : (1 : ℝ) / 2 ^ D ≤ 1 / 8 := by
      rw [← one_div_pow]
      have h := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1:ℝ)/2 ≤ 1 by norm_num) hD
      norm_num at h
      linarith
    exact (scaledThr_bounds z hz D hD).2.le.trans (by linarith)
  · filter_upwards [eventually_ge_atTop 3] with D hD
    exact (scaledThr_bounds z hz D hD).1.le

#print axioms scaledThr_bounds
#print axioms eventually_scaledThr_lt
#print axioms limsup_scaledThr_le
#print axioms le_liminf_scaledThr
end CollatzConjecture.ThrDExtremalityStage91
