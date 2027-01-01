import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage91

/-! Stage 92 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): convergence of the scaled threshold along any
sequence z D in (2,3] (D >= 3) that itself converges to L in [2,3].
The limit is min ((2L+1/2)/(8L)) ((5/2)/(4L)); in particular
z -> 2 gives scaledThr -> 9/32 (so limsup = 9/32) and z -> 3
gives scaledThr -> 5/24 (so liminf = 5/24).  Whether the actual
z_D from the part goal has subsequences approaching 2 or 3 is NOT
established here. -/

namespace CollatzConjecture.ThrDExtremalityStage92

open Filter Topology
open ThrDExtremalityStage91

theorem scaledThr_eq_min (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (D : ℕ) (hD : 3 ≤ D) :
    scaledThr z D =
      min ((2 * z D + 1 / 2) / (8 * z D - (z D + 9 / 4) / 2 ^ D))
        ((5 / 2) / (4 * z D - (9 / 4) / 2 ^ D)) := by
  obtain ⟨hz2, hz3⟩ := hz D hD
  have hpow : (0 : ℝ) < 2 ^ D := by positivity
  have hpow32 : (8 : ℝ) ≤ 2 ^ D := by
    have h : (2 : ℝ) ^ 3 ≤ 2 ^ D :=
      pow_le_pow_right₀ (by norm_num) hD
    norm_num at h
    exact h
  have hW : (64 : ℝ) < z D * 2 ^ (D + 2) := by
    have h1 : (2 : ℝ) ^ (D + 2) = 4 * 2 ^ D := by
      rw [pow_add]; norm_num; ring
    rw [h1]
    nlinarith [hz2, hpow32, hpow]
  have hd1 : (0 : ℝ) < 2 * (z D * 2 ^ (D + 2)) - z D - 9 / 4 := by
    linarith
  have hd2 : (0 : ℝ) < (z D * 2 ^ (D + 2)) - 9 / 4 := by linarith
  have h1 : (2 : ℝ) ^ D * ((2 * z D + 1 / 2)
        / (2 * (z D * 2 ^ (D + 2)) - z D - 9 / 4))
      = (2 * z D + 1 / 2) / (8 * z D - (z D + 9 / 4) / 2 ^ D) := by
    have hpow' : ((2 : ℝ) ^ D) ≠ 0 := ne_of_gt hpow
    have hd1' : (2 * (z D * 2 ^ (D + 2)) - z D - 9 / 4) ≠ 0 :=
      ne_of_gt hd1
    have h2 : (8 * z D - (z D + 9 / 4) / 2 ^ D)
        = (2 * (z D * 2 ^ (D + 2)) - z D - 9 / 4) / 2 ^ D := by
      field_simp
      rw [pow_add]
      ring
    rw [h2]
    field_simp
  have h2 : (2 : ℝ) ^ D * ((5 / 2) / ((z D * 2 ^ (D + 2)) - 9 / 4))
      = (5 / 2) / (4 * z D - (9 / 4) / 2 ^ D) := by
    have hpow' : ((2 : ℝ) ^ D) ≠ 0 := ne_of_gt hpow
    have hd2' : ((z D * 2 ^ (D + 2)) - 9 / 4) ≠ 0 := ne_of_gt hd2
    have h3 : (4 * z D - (9 / 4) / 2 ^ D)
        = ((z D * 2 ^ (D + 2)) - 9 / 4) / 2 ^ D := by
      field_simp
      rw [pow_add]
      ring
    rw [h3]
    field_simp
  unfold scaledThr
  rw [mul_min_of_nonneg _ _ hpow.le, h1, h2]

theorem tendsto_scaledThr (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (L : ℝ) (hL2 : 2 ≤ L) (hL3 : L ≤ 3)
    (hzlim : Tendsto z atTop (𝓝 L)) :
    Tendsto (scaledThr z) atTop
      (𝓝 (min ((2 * L + 1 / 2) / (8 * L)) ((5 / 2) / (4 * L)))) := by
  have hhalf : Tendsto (fun D : ℕ => ((1 : ℝ) / 2) ^ D) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcorr1 : Tendsto (fun D : ℕ => (z D + 9 / 4) / 2 ^ D)
      atTop (𝓝 0) := by
    have h := (hzlim.add_const (9 / 4)).mul hhalf
    simp only [mul_zero] at h
    apply h.congr
    intro D
    simp [div_eq_mul_inv]
  have hcorr2 : Tendsto (fun D : ℕ => (9 / 4 : ℝ) / 2 ^ D)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (9 / 4 : ℝ))).mul hhalf
    simp only [mul_zero] at h
    apply h.congr
    intro D
    simp [div_eq_mul_inv]
  have hA : Tendsto
      (fun D : ℕ => (2 * z D + 1 / 2)
        / (8 * z D - (z D + 9 / 4) / 2 ^ D))
      atTop (𝓝 ((2 * L + 1 / 2) / (8 * L))) := by
    apply Tendsto.div
    · exact (hzlim.const_mul 2).add_const _
    · have h := (hzlim.const_mul 8).sub hcorr1
      rwa [sub_zero] at h
    · positivity
  have hB : Tendsto
      (fun D : ℕ => (5 / 2 : ℝ) / (4 * z D - (9 / 4) / 2 ^ D))
      atTop (𝓝 ((5 / 2) / (4 * L))) := by
    apply Tendsto.div tendsto_const_nhds
    · have h := (hzlim.const_mul 4).sub hcorr2
      rwa [sub_zero] at h
    · positivity
  have hmin := hA.min hB
  apply hmin.congr'
  filter_upwards [eventually_ge_atTop 3] with D hD
  exact (scaledThr_eq_min z hz D hD).symm

theorem tendsto_scaledThr_two (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (hzlim : Tendsto z atTop (𝓝 2)) :
    Tendsto (scaledThr z) atTop (𝓝 (9 / 32)) := by
  have h := tendsto_scaledThr z hz 2 le_rfl (by norm_num) hzlim
  norm_num at h
  exact h

theorem tendsto_scaledThr_three (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (hzlim : Tendsto z atTop (𝓝 3)) :
    Tendsto (scaledThr z) atTop (𝓝 (5 / 24)) := by
  have h := tendsto_scaledThr z hz 3 (by norm_num) le_rfl hzlim
  norm_num at h
  exact h

theorem limsup_scaledThr_eq_of_tendsto_two (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (hzlim : Tendsto z atTop (𝓝 2)) :
    limsup (scaledThr z) atTop = 9 / 32 :=
  (tendsto_scaledThr_two z hz hzlim).limsup_eq

theorem liminf_scaledThr_eq_of_tendsto_three (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (hzlim : Tendsto z atTop (𝓝 3)) :
    liminf (scaledThr z) atTop = 5 / 24 :=
  (tendsto_scaledThr_three z hz hzlim).liminf_eq

#print axioms scaledThr_eq_min
#print axioms tendsto_scaledThr
#print axioms tendsto_scaledThr_two
#print axioms tendsto_scaledThr_three
#print axioms limsup_scaledThr_eq_of_tendsto_two
#print axioms liminf_scaledThr_eq_of_tendsto_three
end CollatzConjecture.ThrDExtremalityStage92
