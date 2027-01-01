import Collatz.Community.Ledger.ChiSqStageDescent

/-!
# Per-stage χ² bounds for the descent assembly (struct-k16 item 7)

The landed `ChiSqStageDescent` assembly takes one uniform bound `H : ∀ i, chiSqDiv ≤ η`.
Here each stage i has its own bound η_i:

* `miss_le_finset_perStage` : miss ≤ Σ_{i∈s} (b_i + √η_i √b_i).
* `miss_le_tsum_perStage` : miss ≤ Σ' b_i + Σ' √η_i √b_i.
* `hit_ge_of_chiSq_perStage` : hit ≥ 1 − (Σ' b_i + Σ' √η_i √b_i), and hit > 0 if the total is < 1.
* `miss_le_tsum_twoRange` : η_i ≤ a on a set S of stages and η_i ≤ 1 elsewhere gives
  miss ≤ Σ' b_i + √a · Σ'_{i∈S} √b_i + Σ'_{i∉S} √b_i.
* `hit_ge_of_chiSq_twoRange` : the hit form of the two-range bound.
* `miss_le_finset_meanEta`, `miss_le_tsum_meanEta`, `hit_ge_of_chiSq_meanEta` : only the
  √b-weighted mean η̄ = Σ √b_i η_i / Σ √b_i matters (Cauchy–Schwarz):
  miss ≤ Σ b_i + (Σ √b_i) · √η̄ (struct-h10 item 5).

All are corollaries of the landed `mass_le_of_chiSq_le`.
-/

open Finset Real

namespace CollatzConjecture.ChiSqStageDescent

/-- One stage with its own bound: λ(B) ≤ b + √η √b when χ² ≤ η and ν(B) ≤ b. -/
theorem stage_le_of_chiSq_le {Ω : Type*} [Fintype Ω] (lam nu : Ω → ℝ) (hnu : ∀ ω, 0 < nu ω)
    (hlam1 : ∑ ω, lam ω = 1) (hnu1 : ∑ ω, nu ω = 1) (B : Finset Ω) {η b : ℝ}
    (hη : chiSqDiv lam nu ≤ η) (hb : ∑ ω ∈ B, nu ω ≤ b) :
    ∑ ω ∈ B, lam ω ≤ b + √η * √b := by
  have h := mass_le_of_chiSq_le lam nu hnu hlam1 hnu1 B hη
  have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg η)
  linarith

/-- Finite assembly with per-stage χ² bounds η_i. -/
theorem miss_le_finset_perStage {ι : Type*} (s : Finset ι) {Ωs : ι → Type*}
    [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b η : ι → ℝ) (miss : ℝ)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (H : ∀ i ∈ s, chiSqDiv (lam i) (nu i) ≤ η i) (hb : ∀ i ∈ s, ∑ ω ∈ B i, nu i ω ≤ b i)
    (hunion : miss ≤ ∑ i ∈ s, ∑ ω ∈ B i, lam i ω) :
    miss ≤ ∑ i ∈ s, (b i + √(η i) * √(b i)) :=
  hunion.trans (Finset.sum_le_sum fun i hi =>
    stage_le_of_chiSq_le (lam i) (nu i) (hnu i) (hlam1 i) (hnu1 i) (B i) (H i hi) (hb i hi))

/-- Countable assembly with per-stage χ² bounds η_i:
miss ≤ Σ' b_i + Σ' √η_i √b_i. -/
theorem miss_le_tsum_perStage {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b η : ℕ → ℝ) (miss : ℝ)
    (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (H : ∀ i, chiSqDiv (lam i) (nu i) ≤ η i) (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ b i)
    (sb : Summable b) (ssb : Summable fun i => √(η i) * √(b i))
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) :
    miss ≤ (∑' i, b i) + ∑' i, √(η i) * √(b i) := by
  have stage : ∀ i, ∑ ω ∈ B i, lam i ω ≤ b i + √(η i) * √(b i) := fun i =>
    stage_le_of_chiSq_le (lam i) (nu i) (hnu i) (hlam1 i) (hnu1 i) (B i) (H i) (hb i)
  have sbig : Summable fun i => b i + √(η i) * √(b i) := sb.add ssb
  have slam : Summable fun i => ∑ ω ∈ B i, lam i ω :=
    sbig.of_nonneg_of_le (fun i => Finset.sum_nonneg fun ω _ => hlam i ω) stage
  calc miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω := hunion
    _ ≤ ∑' i, (b i + √(η i) * √(b i)) := slam.tsum_le_tsum stage sbig
    _ = (∑' i, b i) + ∑' i, √(η i) * √(b i) := sb.tsum_add ssb

/-- Assembled reduction with per-stage χ² bounds:
hit ≥ 1 − (Σ' b_i + Σ' √η_i √b_i), and hit > 0 when that total is < 1. -/
theorem hit_ge_of_chiSq_perStage {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b η : ℕ → ℝ) (hit miss : ℝ)
    (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (H : ∀ i, chiSqDiv (lam i) (nu i) ≤ η i) (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ b i)
    (sb : Summable b) (ssb : Summable fun i => √(η i) * √(b i))
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) (htot : hit + miss = 1) :
    1 - ((∑' i, b i) + ∑' i, √(η i) * √(b i)) ≤ hit ∧
      ((∑' i, b i) + ∑' i, √(η i) * √(b i) < 1 → 0 < hit) := by
  have h := miss_le_tsum_perStage lam nu B b η miss hlam hnu hlam1 hnu1 H hb sb ssb hunion
  exact ⟨by linarith, fun hS => by linarith⟩

/-- **Two-range form.** χ² ≤ a on the stages in S and χ² ≤ 1 on the others:
miss ≤ Σ' b_i + √a · Σ'_{i∈S} √b_i + Σ'_{i∉S} √b_i. -/
theorem miss_le_tsum_twoRange {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b : ℕ → ℝ) (S : Set ℕ) (a miss : ℝ)
    (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (HS : ∀ i ∈ S, chiSqDiv (lam i) (nu i) ≤ a) (HSc : ∀ i ∉ S, chiSqDiv (lam i) (nu i) ≤ 1)
    (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ b i)
    (sb : Summable b) (ssb : Summable fun i => √(b i))
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) :
    miss ≤ (∑' i, b i) + √a * (∑' i, S.indicator (fun i => √(b i)) i)
      + ∑' i, Sᶜ.indicator (fun i => √(b i)) i := by
  classical
  set η : ℕ → ℝ := fun i => if i ∈ S then a else 1 with hη
  have H : ∀ i, chiSqDiv (lam i) (nu i) ≤ η i := fun i => by
    by_cases hi : i ∈ S
    · simpa [hη, hi] using HS i hi
    · simpa [hη, hi] using HSc i hi
  have hpt : ∀ i, √(η i) * √(b i)
      = √a * S.indicator (fun i => √(b i)) i + Sᶜ.indicator (fun i => √(b i)) i := fun i => by
    by_cases hi : i ∈ S
    · simp [hη, hi, Set.indicator_of_mem, Set.indicator_of_notMem]
    · simp [hη, hi, Set.indicator_of_mem, Set.indicator_of_notMem]
  have s1 : Summable fun i => S.indicator (fun i => √(b i)) i := ssb.indicator S
  have s2 : Summable fun i => Sᶜ.indicator (fun i => √(b i)) i := ssb.indicator Sᶜ
  have ssηb : Summable fun i => √(η i) * √(b i) := by
    simp only [hpt]; exact (s1.mul_left _).add s2
  have h := miss_le_tsum_perStage lam nu B b η miss hlam hnu hlam1 hnu1 H hb sb ssηb hunion
  have heq : ∑' i, √(η i) * √(b i)
      = √a * (∑' i, S.indicator (fun i => √(b i)) i)
        + ∑' i, Sᶜ.indicator (fun i => √(b i)) i := by
    simp only [hpt]; rw [(s1.mul_left _).tsum_add s2, tsum_mul_left]
  rw [heq] at h; linarith

/-- Hit form of the two-range bound. -/
theorem hit_ge_of_chiSq_twoRange {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b : ℕ → ℝ) (S : Set ℕ) (a hit miss : ℝ)
    (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (HS : ∀ i ∈ S, chiSqDiv (lam i) (nu i) ≤ a) (HSc : ∀ i ∉ S, chiSqDiv (lam i) (nu i) ≤ 1)
    (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ b i)
    (sb : Summable b) (ssb : Summable fun i => √(b i))
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) (htot : hit + miss = 1) :
    1 - ((∑' i, b i) + √a * (∑' i, S.indicator (fun i => √(b i)) i)
      + ∑' i, Sᶜ.indicator (fun i => √(b i)) i) ≤ hit ∧
    ((∑' i, b i) + √a * (∑' i, S.indicator (fun i => √(b i)) i)
      + ∑' i, Sᶜ.indicator (fun i => √(b i)) i < 1 → 0 < hit) := by
  have h := miss_le_tsum_twoRange lam nu B b S a miss hlam hnu hlam1 hnu1 HS HSc hb sb ssb
    hunion
  exact ⟨by linarith, fun hS => by linarith⟩

/-! ## Weighted-mean form (struct-h10 item 5)

Only the √b-weighted mean η̄ = Σ √b_i η_i / Σ √b_i matters: by Cauchy–Schwarz,
Σ √η_i √b_i ≤ √(Σ √b_i) √(Σ √b_i η_i) = (Σ √b_i) √η̄. -/

/-- √A √C = A √(C/A) for A ≥ 0 (both sides are 0 when A = 0). -/
theorem sqrt_mul_sqrt_eq_mul_sqrt_div {A C : ℝ} (hA : 0 ≤ A) :
    √A * √C = A * √(C / A) := by
  rcases hA.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.sqrt_div' C hA]
    have h1 : √A ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    have h2 : √A * √A = A := Real.mul_self_sqrt hA
    field_simp
    rw [sq, h2, mul_comm]

/-- Finite Cauchy–Schwarz: Σ √η_i √b_i ≤ √(Σ √b_i) · √(Σ √b_i η_i). -/
theorem sum_sqrt_mul_le_finset {ι : Type*} (s : Finset ι) (b η : ι → ℝ)
    (hη : ∀ i ∈ s, 0 ≤ η i) :
    ∑ i ∈ s, √(η i) * √(b i) ≤ √(∑ i ∈ s, √(b i)) * √(∑ i ∈ s, √(b i) * η i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(√(b i)))
    (fun i => √(√(b i)) * √(η i))
  have e1 : ∀ i ∈ s, √(√(b i)) * (√(√(b i)) * √(η i)) = √(η i) * √(b i) := fun i _ => by
    rw [← mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _), mul_comm]
  have e2 : ∀ i ∈ s, √(√(b i)) ^ 2 = √(b i) := fun i _ => Real.sq_sqrt (Real.sqrt_nonneg _)
  have e3 : ∀ i ∈ s, (√(√(b i)) * √(η i)) ^ 2 = √(b i) * η i := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hη i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

/-- Finite assembly, weighted-mean form: with η̄ = Σ √b_i η_i / Σ √b_i,
miss ≤ Σ b_i + (Σ √b_i) · √η̄. -/
theorem miss_le_finset_meanEta {ι : Type*} (s : Finset ι) {Ωs : ι → Type*}
    [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b η : ι → ℝ) (miss : ℝ)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (hη : ∀ i ∈ s, 0 ≤ η i)
    (H : ∀ i ∈ s, chiSqDiv (lam i) (nu i) ≤ η i) (hb : ∀ i ∈ s, ∑ ω ∈ B i, nu i ω ≤ b i)
    (hunion : miss ≤ ∑ i ∈ s, ∑ ω ∈ B i, lam i ω) :
    miss ≤ ∑ i ∈ s, b i
      + (∑ i ∈ s, √(b i)) * √((∑ i ∈ s, √(b i) * η i) / ∑ i ∈ s, √(b i)) := by
  have h := miss_le_finset_perStage s lam nu B b η miss hnu hlam1 hnu1 H hb hunion
  rw [Finset.sum_add_distrib] at h
  have cs := sum_sqrt_mul_le_finset s b η hη
  rw [sqrt_mul_sqrt_eq_mul_sqrt_div (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)] at cs
  linarith

/-- Countable Cauchy–Schwarz: Σ' √η_i √b_i ≤ √(Σ' √b_i) · √(Σ' √b_i η_i)
(η_i ≥ 0, √b and √b·η summable). -/
theorem tsum_sqrt_mul_le (b η : ℕ → ℝ) (hη : ∀ i, 0 ≤ η i)
    (ssb : Summable fun i => √(b i)) (sbη : Summable fun i => √(b i) * η i) :
    ∑' i, √(η i) * √(b i) ≤ √(∑' i, √(b i)) * √(∑' i, √(b i) * η i) := by
  refine tsum_le_of_sum_le' (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun s => ?_
  refine (sum_sqrt_mul_le_finset s b η fun i _ => hη i).trans ?_
  exact mul_le_mul
    (Real.sqrt_le_sqrt (ssb.sum_le_tsum s fun i _ => Real.sqrt_nonneg _))
    (Real.sqrt_le_sqrt (sbη.sum_le_tsum s fun i _ => mul_nonneg (Real.sqrt_nonneg _) (hη i)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- √η √b ≤ (√b + √b η)/2, giving summability of √η_i √b_i for free. -/
theorem sqrt_mul_sqrt_le_half (b η : ℝ) (hη : 0 ≤ η) :
    √η * √b ≤ (√b + √b * η) / 2 := by
  have h1 : √η ≤ (1 + η) / 2 := by
    nlinarith [sq_nonneg (√η - 1), Real.sq_sqrt hη]
  nlinarith [Real.sqrt_nonneg b]

/-- **Countable assembly, weighted-mean form.** Per-stage χ² ≤ η_i (η_i ≥ 0), b and √b and
√b·η summable. With η̄ = Σ' √b_i η_i / Σ' √b_i:
miss ≤ Σ' b_i + (Σ' √b_i) · √η̄. -/
theorem miss_le_tsum_meanEta {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b η : ℕ → ℝ) (miss : ℝ)
    (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (hη : ∀ i, 0 ≤ η i)
    (H : ∀ i, chiSqDiv (lam i) (nu i) ≤ η i) (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ b i)
    (sb : Summable b) (ssb : Summable fun i => √(b i))
    (sbη : Summable fun i => √(b i) * η i)
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) :
    miss ≤ (∑' i, b i)
      + (∑' i, √(b i)) * √((∑' i, √(b i) * η i) / ∑' i, √(b i)) := by
  have ssηb : Summable fun i => √(η i) * √(b i) :=
    ((ssb.add sbη).div_const 2).of_nonneg_of_le
      (fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun i => sqrt_mul_sqrt_le_half (b i) (η i) (hη i))
  have h := miss_le_tsum_perStage lam nu B b η miss hlam hnu hlam1 hnu1 H hb sb ssηb hunion
  have cs := tsum_sqrt_mul_le b η hη ssb sbη
  rw [sqrt_mul_sqrt_eq_mul_sqrt_div (tsum_nonneg fun i => Real.sqrt_nonneg _)] at cs
  linarith

/-- Hit form of the weighted-mean bound. -/
theorem hit_ge_of_chiSq_meanEta {Ωs : ℕ → Type*} [∀ i, Fintype (Ωs i)]
    (lam nu : ∀ i, Ωs i → ℝ) (B : ∀ i, Finset (Ωs i)) (b η : ℕ → ℝ) (hit miss : ℝ)
    (hlam : ∀ i ω, 0 ≤ lam i ω)
    (hnu : ∀ i ω, 0 < nu i ω) (hlam1 : ∀ i, ∑ ω, lam i ω = 1) (hnu1 : ∀ i, ∑ ω, nu i ω = 1)
    (hη : ∀ i, 0 ≤ η i)
    (H : ∀ i, chiSqDiv (lam i) (nu i) ≤ η i) (hb : ∀ i, ∑ ω ∈ B i, nu i ω ≤ b i)
    (sb : Summable b) (ssb : Summable fun i => √(b i))
    (sbη : Summable fun i => √(b i) * η i)
    (hunion : miss ≤ ∑' i, ∑ ω ∈ B i, lam i ω) (htot : hit + miss = 1) :
    1 - ((∑' i, b i)
      + (∑' i, √(b i)) * √((∑' i, √(b i) * η i) / ∑' i, √(b i))) ≤ hit ∧
    ((∑' i, b i) + (∑' i, √(b i)) * √((∑' i, √(b i) * η i) / ∑' i, √(b i)) < 1
      → 0 < hit) := by
  have h := miss_le_tsum_meanEta lam nu B b η miss hlam hnu hlam1 hnu1 hη H hb sb ssb sbη
    hunion
  exact ⟨by linarith, fun hS => by linarith⟩

end CollatzConjecture.ChiSqStageDescent
