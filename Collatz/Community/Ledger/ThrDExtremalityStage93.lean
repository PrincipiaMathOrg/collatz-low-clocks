import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage92

/-! Stage 93 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the limit function
limitThr L = min ((2L+1/2)/(8L)) ((5/2)/(4L)) on [2,3], its
crossover at L = 9/4 and strict antitonicity, convergence of
scaledThr along any subsequence z (φ D) -> L with φ -> ∞, and
existence of a convergent subsequence (cluster point L in [2,3])
for every z D in (2,3].  Whether the actual z_D from the part
goal has subsequences approaching the endpoints 2 or 3 (which
would give limsup = 9/32 / liminf = 5/24 equality) is NOT
established here. -/

namespace CollatzConjecture.ThrDExtremalityStage93

open Filter Topology
open ThrDExtremalityStage91 ThrDExtremalityStage92

/-- Limit of the scaled threshold when z D -> L. -/
noncomputable def limitThr (L : ℝ) : ℝ :=
  min ((2 * L + 1 / 2) / (8 * L)) ((5 / 2) / (4 * L))

theorem limitThr_eq_left (L : ℝ) (hL2 : 2 ≤ L) (hL : L ≤ 9 / 4) :
    limitThr L = (2 * L + 1 / 2) / (8 * L) := by
  unfold limitThr
  apply min_eq_left
  have hLpos : (0 : ℝ) < L := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hL hLpos.le]

theorem limitThr_eq_right (L : ℝ) (hL : 9 / 4 ≤ L) :
    limitThr L = (5 / 2) / (4 * L) := by
  unfold limitThr
  apply min_eq_right
  have hLpos : (0 : ℝ) < L := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hL hLpos.le]

theorem limitThr_two : limitThr 2 = 9 / 32 := by
  rw [limitThr_eq_left 2 le_rfl (by norm_num)]
  norm_num

theorem limitThr_three : limitThr 3 = 5 / 24 := by
  rw [limitThr_eq_right 3 (by norm_num)]
  norm_num

theorem limitThr_nine_fourths : limitThr (9 / 4) = 5 / 18 := by
  rw [limitThr_eq_left (9 / 4) (by norm_num) le_rfl]
  norm_num

private theorem branchA_strictAnti {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    (2 * y + 1 / 2) / (8 * y) < (2 * x + 1 / 2) / (8 * x) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem branchB_strictAnti {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    (5 / 2 : ℝ) / (4 * y) < (5 / 2) / (4 * x) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem limitThr_strictAntiOn :
    StrictAntiOn limitThr (Set.Icc 2 3) := by
  intro x hx y hy hxy
  unfold limitThr
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left _ _)
      (branchA_strictAnti hx.1 hxy)
  · exact lt_of_le_of_lt (min_le_right _ _)
      (branchB_strictAnti hx.1 hxy)

theorem limitThr_mem_Icc (L : ℝ) (hL2 : 2 ≤ L) (hL3 : L ≤ 3) :
    limitThr L ∈ Set.Icc (5 / 24 : ℝ) (9 / 32) := by
  have hanti := limitThr_strictAntiOn.antitoneOn
  constructor
  · have h := hanti ⟨hL2, hL3⟩ ⟨by norm_num, le_rfl⟩ hL3
    rwa [limitThr_three] at h
  · have h := hanti ⟨le_rfl, by norm_num⟩ ⟨hL2, hL3⟩ hL2
    rwa [limitThr_two] at h

theorem tendsto_scaledThr_comp (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (L : ℝ) (hL2 : 2 ≤ L) (hL3 : L ≤ 3)
    (hzlim : Tendsto (z ∘ φ) atTop (𝓝 L)) :
    Tendsto (scaledThr z ∘ φ) atTop (𝓝 (limitThr L)) := by
  have hhalf : Tendsto (fun D : ℕ => ((1 : ℝ) / 2) ^ D) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hhalfφ : Tendsto (fun D : ℕ => ((1 : ℝ) / 2) ^ (φ D))
      atTop (𝓝 0) := hhalf.comp hφ
  have hcorr1 : Tendsto (fun D : ℕ => (z (φ D) + 9 / 4) / 2 ^ (φ D))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm'
      (a := fun D : ℕ => (21 / 4 : ℝ) * (1 / 2) ^ (φ D))
    · filter_upwards [hφ.eventually_ge_atTop 3] with D hD
      obtain ⟨hz2, hz3⟩ := hz (φ D) hD
      have hpow : (0 : ℝ) < 2 ^ (φ D) := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) <
        (z (φ D) + 9 / 4) / 2 ^ (φ D))]
      have h1 : (z (φ D) + 9 / 4) / 2 ^ (φ D)
          ≤ (21 / 4) / 2 ^ (φ D) := by
        rw [div_le_div_iff₀ hpow hpow]
        exact mul_le_mul_of_nonneg_right (by linarith) hpow.le
      refine h1.trans_eq ?_
      rw [one_div_pow]
      ring
    · simpa using hhalfφ.const_mul (21 / 4 : ℝ)
  have hcorr2 : Tendsto (fun D : ℕ => (9 / 4 : ℝ) / 2 ^ (φ D))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (9 / 4 : ℝ))).mul hhalfφ
    simp only [mul_zero] at h
    apply h.congr
    intro D
    simp [div_eq_mul_inv]
  have hA : Tendsto
      (fun D : ℕ => (2 * z (φ D) + 1 / 2)
        / (8 * z (φ D) - (z (φ D) + 9 / 4) / 2 ^ (φ D)))
      atTop (𝓝 ((2 * L + 1 / 2) / (8 * L))) := by
    apply Tendsto.div
    · exact (hzlim.const_mul 2).add_const _
    · have h := (hzlim.const_mul 8).sub hcorr1
      rwa [sub_zero] at h
    · positivity
  have hB : Tendsto
      (fun D : ℕ => (5 / 2 : ℝ) / (4 * z (φ D) - (9 / 4) / 2 ^ (φ D)))
      atTop (𝓝 ((5 / 2) / (4 * L))) := by
    apply Tendsto.div tendsto_const_nhds
    · have h := (hzlim.const_mul 4).sub hcorr2
      rwa [sub_zero] at h
    · positivity
  have hmin := hA.min hB
  unfold limitThr
  apply hmin.congr'
  filter_upwards [hφ.eventually_ge_atTop 3] with D hD
  exact (scaledThr_eq_min z hz (φ D) hD).symm

theorem exists_subseq_tendsto_scaledThr (z : ℕ → ℝ)
    (hz : ∀ D : ℕ, 3 ≤ D → 2 < z D ∧ z D ≤ 3) :
    ∃ L ∈ Set.Icc (2 : ℝ) 3, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (z ∘ φ) atTop (𝓝 L) ∧
      Tendsto (scaledThr z ∘ φ) atTop (𝓝 (limitThr L)) := by
  obtain ⟨L, hL, φ, hφmono, hφlim⟩ :=
    isCompact_Icc.tendsto_subseq (s := Set.Icc (2 : ℝ) 3)
      (x := fun D : ℕ => z (D + 3)) (fun D => by
        obtain ⟨h2, h3⟩ := hz (D + 3) (by omega)
        exact ⟨h2.le, h3⟩)
  refine ⟨L, hL, fun D => φ D + 3, ?_, ?_, ?_⟩
  · intro a b hab
    have h := hφmono hab
    show φ a + 3 < φ b + 3
    omega
  · exact hφlim
  · apply tendsto_scaledThr_comp z hz _ _ L hL.1 hL.2 hφlim
    exact tendsto_atTop_mono (fun D => Nat.le_add_right (φ D) 3)
      hφmono.tendsto_atTop

#print axioms limitThr_eq_left
#print axioms limitThr_eq_right
#print axioms limitThr_two
#print axioms limitThr_three
#print axioms limitThr_nine_fourths
#print axioms limitThr_strictAntiOn
#print axioms limitThr_mem_Icc
#print axioms tendsto_scaledThr_comp
#print axioms exists_subseq_tendsto_scaledThr
end CollatzConjecture.ThrDExtremalityStage93
