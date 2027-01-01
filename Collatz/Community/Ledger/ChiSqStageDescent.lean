import Mathlib

/-!
# χ² Cauchy–Schwarz stage lemma and the descent assembly (struct-descent §6, critic-249 item 4)

All measures are point-mass functions on finite types.

* `chiSqDiv λ ν = Σ (λ ω − ν ω)² / ν ω`.
* `abs_mass_sub_le` : |λ(B) − ν(B)| ≤ √χ²(λ‖ν) · √(ν(B)(1 − ν(B))).
* `mass_le_add_sqrt` : λ(B) ≤ ν(B) + √χ² · √ν(B).
* `mass_preimage_le` : the same when B = proj⁻¹(B') depends only on a projection proj,
  with η the χ² of the projected laws (the Terras "depends only on M mod 2^b" form).
* `miss_le_finset`, `miss_le_tsum`, `miss_le_geometric`, `pos_of_miss_le` : the union-bound
  assembly. If the miss probability is at most Σ_i λ_i(B_i) and every stage law has
  χ² ≤ η against its reference law, then
  miss ≤ Σ_i (b_i + √η √b_i) for any bounds ν_i(B_i) ≤ b_i, and the hit probability is
  positive once that sum is < 1.
-/

open Finset Real

namespace CollatzConjecture.ChiSqStageDescent

variable {Ω : Type*} [Fintype Ω]

/-- χ²-divergence of `lam` from `nu` (point masses on a finite type). -/
noncomputable def chiSqDiv (lam nu : Ω → ℝ) : ℝ := ∑ ω, (lam ω - nu ω) ^ 2 / nu ω

theorem chiSqDiv_def (lam nu : Ω → ℝ) :
    chiSqDiv lam nu = ∑ ω, (lam ω - nu ω) ^ 2 / nu ω := rfl

theorem chiSqDiv_nonneg {lam nu : Ω → ℝ} (hnu : ∀ ω, 0 < nu ω) : 0 ≤ chiSqDiv lam nu := by
  rw [chiSqDiv_def]
  exact Finset.sum_nonneg fun ω _ => div_nonneg (sq_nonneg _) (hnu ω).le

/-- The reference variance: Σ ν (1_B − ν(B))² = ν(B)(1 − ν(B)). -/
theorem sum_var_eq [DecidableEq Ω] (nu : Ω → ℝ) (hsum : ∑ ω, nu ω = 1) (B : Finset Ω) :
    ∑ ω, nu ω * ((if ω ∈ B then (1:ℝ) else 0) - ∑ x ∈ B, nu x) ^ 2
      = (∑ x ∈ B, nu x) * (1 - ∑ x ∈ B, nu x) := by
  set p := ∑ x ∈ B, nu x with hp
  have hc : ∑ x ∈ Bᶜ, nu x = 1 - p := by
    rw [← hsum, ← Finset.sum_add_sum_compl B nu]; ring
  rw [← Finset.sum_add_sum_compl B]
  have h1 : ∑ ω ∈ B, nu ω * ((if ω ∈ B then (1:ℝ) else 0) - p) ^ 2
      = (∑ ω ∈ B, nu ω) * (1 - p) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω h => by simp [h]
  have h2 : ∑ ω ∈ Bᶜ, nu ω * ((if ω ∈ B then (1:ℝ) else 0) - p) ^ 2
      = (∑ ω ∈ Bᶜ, nu ω) * p ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω h => by
      rw [Finset.mem_compl] at h; simp [h]
  rw [h1, h2, hc, ← hp]; ring

/-- **χ² Cauchy–Schwarz.** For probability vectors `lam`, `nu` with `nu > 0`,
|λ(B) − ν(B)| ≤ √χ²(λ‖ν) · √(ν(B)(1 − ν(B))). (Only Σλ = Σν = 1 is used; λ may be signed.) -/
theorem abs_mass_sub_le (lam nu : Ω → ℝ) (hnu : ∀ ω, 0 < nu ω)
    (hlam1 : ∑ ω, lam ω = 1) (hnu1 : ∑ ω, nu ω = 1) (B : Finset Ω) :
    |∑ ω ∈ B, lam ω - ∑ ω ∈ B, nu ω|
      ≤ √(chiSqDiv lam nu) * √((∑ ω ∈ B, nu ω) * (1 - ∑ ω ∈ B, nu ω)) := by
  classical
  set p := ∑ ω ∈ B, nu ω with hp
  set ind : Ω → ℝ := fun ω => if ω ∈ B then 1 else 0 with hind
  -- λ(B) − ν(B) = Σ (λ − ν)(1_B − p)
  have hrep : ∑ ω ∈ B, lam ω - p = ∑ ω, (lam ω - nu ω) * (ind ω - p) := by
    have e1 : ∑ ω, (lam ω - nu ω) * (ind ω - p)
        = ∑ ω, (lam ω - nu ω) * ind ω - p * ∑ ω, (lam ω - nu ω) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have e2 : ∑ ω, (lam ω - nu ω) * ind ω = ∑ ω ∈ B, lam ω - p := by
      rw [hp, ← Finset.sum_sub_distrib, ← Finset.sum_filter_of_ne
        (p := fun ω => ω ∈ B) (fun ω _ h => by
          by_contra hB; simp [hind, hB] at h)]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun ω h => by simp [hind, h]
    have e3 : ∑ ω, (lam ω - nu ω) = 0 := by
      rw [Finset.sum_sub_distrib, hlam1, hnu1]; ring
    rw [e1, e2, e3]; ring
  -- Cauchy–Schwarz with f = (λ−ν)/√ν, g = √ν (1_B − p)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => (lam ω - nu ω) / √(nu ω)) (fun ω => √(nu ω) * (ind ω - p))
  have hfg : ∀ ω, (lam ω - nu ω) / √(nu ω) * (√(nu ω) * (ind ω - p))
      = (lam ω - nu ω) * (ind ω - p) := fun ω => by
    have : √(nu ω) ≠ 0 := (Real.sqrt_pos.mpr (hnu ω)).ne'
    field_simp
  have hf2 : ∀ ω, ((lam ω - nu ω) / √(nu ω)) ^ 2 = (lam ω - nu ω) ^ 2 / nu ω := fun ω => by
    rw [div_pow, Real.sq_sqrt (hnu ω).le]
  have hg2 : ∀ ω, (√(nu ω) * (ind ω - p)) ^ 2 = nu ω * (ind ω - p) ^ 2 := fun ω => by
    rw [mul_pow, Real.sq_sqrt (hnu ω).le]
  simp only [hfg, hf2, hg2] at hcs
  rw [← chiSqDiv_def, hind, sum_var_eq nu hnu1 B, ← hp, ← hrep] at hcs
  rw [← Real.sqrt_mul (chiSqDiv_nonneg hnu), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- **Stage lemma.** λ(B) ≤ ν(B) + √χ²(λ‖ν) · √ν(B). -/
theorem mass_le_add_sqrt (lam nu : Ω → ℝ) (hnu : ∀ ω, 0 < nu ω)
    (hlam1 : ∑ ω, lam ω = 1) (hnu1 : ∑ ω, nu ω = 1) (B : Finset Ω) :
    ∑ ω ∈ B, lam ω ≤ ∑ ω ∈ B, nu ω + √(chiSqDiv lam nu) * √(∑ ω ∈ B, nu ω) := by
  classical
  have h := abs_mass_sub_le lam nu hnu hlam1 hnu1 B
  set p := ∑ ω ∈ B, nu ω with hp
  have p0 : 0 ≤ p := Finset.sum_nonneg fun ω _ => (hnu ω).le
  have p1 : p ≤ 1 := by
    rw [← hnu1]; exact Finset.sum_le_univ_sum_of_nonneg fun ω => (hnu ω).le
  have hle : √(p * (1 - p)) ≤ √p :=
    Real.sqrt_le_sqrt (by nlinarith)
  have := le_abs_self (∑ ω ∈ B, lam ω - p)
  have := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (chiSqDiv lam nu))
  linarith

/-- The same with an explicit χ² bound η (hypothesis H for one stage). -/
theorem mass_le_of_chiSq_le (lam nu : Ω → ℝ) (hnu : ∀ ω, 0 < nu ω)
    (hlam1 : ∑ ω, lam ω = 1) (hnu1 : ∑ ω, nu ω = 1) (B : Finset Ω) {η : ℝ}
    (hη : chiSqDiv lam nu ≤ η) :
    ∑ ω ∈ B, lam ω ≤ ∑ ω ∈ B, nu ω + √η * √(∑ ω ∈ B, nu ω) := by
  have h := mass_le_add_sqrt lam nu hnu hlam1 hnu1 B
  have := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hη)
    (Real.sqrt_nonneg (∑ ω ∈ B, nu ω))
  linarith

/-- Push-forward of point masses along `proj`. -/
noncomputable def pushMass {Ω' : Type*} [DecidableEq Ω'] (proj : Ω → Ω') (lam : Ω → ℝ) (y : Ω') : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => proj ω = y), lam ω

theorem pushMass_def {Ω' : Type*} [DecidableEq Ω'] (proj : Ω → Ω') (lam : Ω → ℝ) (y : Ω') :
    pushMass proj lam y = ∑ ω ∈ Finset.univ.filter (fun ω => proj ω = y), lam ω := rfl

theorem sum_preimage_eq {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (proj : Ω → Ω') (lam : Ω → ℝ)
    (B' : Finset Ω') :
    ∑ ω ∈ Finset.univ.filter (fun ω => proj ω ∈ B'), lam ω = ∑ y ∈ B', pushMass proj lam y := by
  simp only [pushMass_def]
  exact (Finset.sum_fiberwise_eq_sum_filter (s := Finset.univ) (t := B') (g := proj) (f := lam)).symm

/-- **Stage lemma, fibre form.** If the failure set is B = proj⁻¹(B') (it depends only on a
projection, e.g. on M mod 2^b), then λ(B) ≤ ν(B) + √η √ν(B), where η bounds the χ² of the
*projected* laws proj_*λ against proj_*ν. -/
theorem mass_preimage_le {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (proj : Ω → Ω')
    (lam nu : Ω → ℝ) (hlam1 : ∑ ω, lam ω = 1) (hnu1 : ∑ ω, nu ω = 1)
    (hpos : ∀ y, 0 < pushMass proj nu y) (B' : Finset Ω') {η : ℝ}
    (hη : chiSqDiv (pushMass proj lam) (pushMass proj nu) ≤ η) :
    ∑ ω ∈ Finset.univ.filter (fun ω => proj ω ∈ B'), lam ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => proj ω ∈ B'), nu ω
        + √η * √(∑ ω ∈ Finset.univ.filter (fun ω => proj ω ∈ B'), nu ω) := by
  have tot : ∀ f : Ω → ℝ, ∑ y, pushMass proj f y = ∑ ω, f ω := fun f => by
    have := sum_preimage_eq proj f Finset.univ
    simpa using this.symm
  rw [sum_preimage_eq, sum_preimage_eq]
  exact mass_le_of_chiSq_le _ _ hpos (by rw [tot]; exact hlam1) (by rw [tot]; exact hnu1) B' hη

/-! ## Assembly: union bound over stages -/

/-- Finite assembly. `miss ≤ Σ_{i∈s} λ_i(B_i)` (union bound over stages, from Terras),
each stage law has χ² ≤ η against its reference law, and ν_i(B_i) ≤ b_i. Then
miss ≤ Σ_{i∈s} (b_i + √η √b_i). -/
theorem miss_le_finset {ι : Type*} (s : Finset ι) {Ωs : ι → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b : ι → ℝ) (η miss : ℝ)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (H : ∀ i ∈ s, chiSqDiv (lam i) (nu i) ≤ η) (hb : ∀ i ∈ s, ∑ ω ∈ B i, nu i ω ≤ b i)
    (hunion : miss ≤ ∑ i ∈ s, ∑ ω ∈ B i, lam i ω) :
    miss ≤ ∑ i ∈ s, (b i + √η * √(b i)) := by
  refine hunion.trans (Finset.sum_le_sum fun i hi => ?_)
  have h := mass_le_of_chiSq_le (lam i) (nu i) (hnu i) (hlam1 i) (hnu1 i) (B i) (H i hi)
  have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb i hi)) (Real.sqrt_nonneg η)
  linarith [hb i hi]

/-- Countable assembly over stages i ∈ ℕ, with summable bounds b_i and √b_i. -/
theorem miss_le_tsum {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b : ℕ → ℝ) (η miss : ℝ)
    (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (H : ∀ i, chiSqDiv (lam i) (nu i) ≤ η) (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ b i)
    (sb : Summable b) (ssb : Summable fun i => √(b i))
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) :
    miss ≤ (∑' i, b i) + √η * ∑' i, √(b i) := by
  have stage : ∀ i, ∑ ω ∈ B i, lam i ω ≤ b i + √η * √(b i) := fun i => by
    have h := mass_le_of_chiSq_le (lam i) (nu i) (hnu i) (hlam1 i) (hnu1 i) (B i) (H i)
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb i)) (Real.sqrt_nonneg η)
    linarith [hb i]
  have sbig : Summable fun i => b i + √η * √(b i) := sb.add (ssb.mul_left _)
  have slam : Summable fun i => ∑ ω ∈ B i, lam i ω :=
    sbig.of_nonneg_of_le (fun i => Finset.sum_nonneg fun ω _ => hlam i ω) stage
  calc miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω := hunion
    _ ≤ ∑' i, (b i + √η * √(b i)) := slam.tsum_le_tsum stage sbig
    _ = (∑' i, b i) + √η * ∑' i, √(b i) := by
      rw [sb.tsum_add (ssb.mul_left _), tsum_mul_left]

/-- Geometric stage bounds b_i ≤ C qⁱ (0 ≤ q < 1): explicit total
C/(1−q) + √η √C/(1−√q). -/
theorem miss_le_geometric {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (C q η miss : ℝ)
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (H : ∀ i, chiSqDiv (lam i) (nu i) ≤ η) (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ C * q ^ i)
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) :
    miss ≤ C / (1 - q) + √η * (√C / (1 - √q)) := by
  have hsq1 : √q < 1 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hq0 hq1
  have sqrt_eq : ∀ i : ℕ, √(C * q ^ i) = √C * √q ^ i := fun i => by
    rw [Real.sqrt_mul hC]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hq0 i) (pow_nonneg (Real.sqrt_nonneg q) i),
      ← mul_pow, Real.mul_self_sqrt hq0]
  have sb : Summable fun i : ℕ => C * q ^ i :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have ssb : Summable fun i : ℕ => √(C * q ^ i) := by
    simp only [sqrt_eq]
    exact (summable_geometric_of_lt_one (Real.sqrt_nonneg q) hsq1).mul_left _
  have h := miss_le_tsum lam nu B (fun i => C * q ^ i) η miss hlam hnu hlam1 hnu1 H hb
    sb ssb hunion
  simp only [sqrt_eq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1,
    tsum_geometric_of_lt_one (Real.sqrt_nonneg q) hsq1] at h
  simpa [div_eq_mul_inv, mul_assoc] using h

/-- Positive surviving mass: if hit + miss = 1 and miss ≤ Σ < 1, then hit ≥ 1 − Σ > 0. -/
theorem pos_of_miss_le {hit miss S : ℝ} (htot : hit + miss = 1) (hm : miss ≤ S) (hS : S < 1) :
    1 - S ≤ hit ∧ 0 < hit := ⟨by linarith, by linarith⟩

/-- **Assembled reduction (abstract H ⇒ positive density).** Stage laws λ_i with χ² ≤ η
against reference laws ν_i, failure sets with ν_i(B_i) ≤ b_i, the union bound
miss ≤ Σ' λ_i(B_i), and hit + miss = 1. Then hit ≥ 1 − (Σ' b + √η Σ' √b); in particular
hit > 0 when that total is < 1. -/
theorem hit_ge_of_chiSq {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b : ℕ → ℝ) (η hit miss : ℝ)
    (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (H : ∀ i, chiSqDiv (lam i) (nu i) ≤ η) (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ b i)
    (sb : Summable b) (ssb : Summable fun i => √(b i))
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) (htot : hit + miss = 1) :
    1 - ((∑' i, b i) + √η * ∑' i, √(b i)) ≤ hit ∧
      ((∑' i, b i) + √η * ∑' i, √(b i) < 1 → 0 < hit) := by
  have h := miss_le_tsum lam nu B b η miss hlam hnu hlam1 hnu1 H hb sb ssb hunion
  exact ⟨by linarith, fun hS => by linarith⟩

end CollatzConjecture.ChiSqStageDescent
