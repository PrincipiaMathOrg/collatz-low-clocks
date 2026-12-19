import Mathlib

/-!
# Gamma tilt identity, Frechet range, and merger dip bound

Source: note `n-9a35ba33e4` sections 1-3, delegate
`lean-93371af7e5d9`.  Abstract-`p` version (preferred in the
delegate): no claim about `p = log_3 2` is made or needed.

What is proved, sorry-free:

1. `oa_card`: for `x` in `Finset.range 16`, the odd-bit count
   `oa x` (number of set bits among the low 4 bits, i.e. the
   parity-vector weight determining the first 4 Collatz steps)
   takes values `0,1,2,3,4` with counts `1,4,6,4,1`.
2. Tilt normalization: with `r = p / (1 - p)`, `0 < p < 1`, the
   weights `C(4,k) r^k` normalize to `Binomial(4,p)`:
   `C(4,k) r^k / (1 + r)^4 = C(4,k) p^k (1-p)^(4-k)`
   (`tilt_normalize`), these probabilities sum to `1`
   (`binomial4_sum`), and their mean is `4p` (`binomial4_mean`).
3. `frechet`: in a probability space, measurable `A, B` with
   `P(A) = qa`, `P(B) = qh` satisfy
   `max 0 (qa + qh - 1) <= P(A cap B) <= min qa qh` (real values).
4. `merger_dip`: for reals with `0 <= Gm <= M < 1`, `0 <= G <= 1`,
   `Gm <= G`, and `M - Gm <= 1 - G`,
   `|(G - Gm) / (1 - M) - G| <= M / (1 - M)`.

Not claimed: the gamma predictor aggregate (auditor gap: it
assumes a common phase), uniform `tau_g`/`cond_g`, `F' > 0`,
StepOnS, or Collatz.  No axioms beyond the standard ones.
-/

open Finset MeasureTheory

namespace CollatzConjecture.GammaTiltFrechetMerger

/-- Odd-bit count of the low 4 bits of `x`. -/
def oa (x : ℕ) : ℕ :=
  ((List.range 4).filter (fun i => x.testBit i)).length

/-- The counts of `oa` over `x ∈ [16]` are `(1, 4, 6, 4, 1)`. -/
theorem oa_card (k : ℕ) (hk : k ≤ 4) :
    ((Finset.range 16).filter (fun x => oa x = k)).card
      = Nat.choose 4 k := by
  interval_cases k <;> decide

/-- Tilt normalization: `C(4,k) r^k / (1+r)^4` with
`r = p / (1-p)` is the `Binomial(4,p)` mass. -/
theorem tilt_normalize {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : k ≤ 4) :
    (Nat.choose 4 k : ℝ) * (p / (1 - p)) ^ k
        / (1 + p / (1 - p)) ^ 4
      = (Nat.choose 4 k : ℝ) * p ^ k * (1 - p) ^ (4 - k) := by
  have h1 : (1 : ℝ) - p ≠ 0 := by linarith
  interval_cases k <;> field_simp <;> ring

/-- The `Binomial(4,p)` masses sum to `1`. -/
theorem binomial4_sum (p : ℝ) :
    ∑ k ∈ Finset.range 5,
        (Nat.choose 4 k : ℝ) * p ^ k * (1 - p) ^ (4 - k) = 1 := by
  norm_num [Finset.sum_range_succ, show Nat.choose 4 2 = 6 from rfl] <;> ring

/-- The `Binomial(4,p)` mean is `4p`. -/
theorem binomial4_mean (p : ℝ) :
    ∑ k ∈ Finset.range 5,
        (k : ℝ) * ((Nat.choose 4 k : ℝ) * p ^ k * (1 - p) ^ (4 - k))
      = 4 * p := by
  norm_num [Finset.sum_range_succ, show Nat.choose 4 2 = 6 from rfl] <;> ring

/-- Frechet range for the intersection probability. -/
theorem frechet {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {qa qh : ℝ} (hqa : (μ A).toReal = qa) (hqh : (μ B).toReal = qh) :
    max 0 (qa + qh - 1) ≤ (μ (A ∩ B)).toReal
      ∧ (μ (A ∩ B)).toReal ≤ min qa qh := by
  have htop : ∀ s : Set Ω, μ s ≠ ⊤ := fun s => measure_ne_top μ s
  have hleA : (μ (A ∩ B)).toReal ≤ qa := by
    rw [← hqa]
    exact ENNReal.toReal_mono (htop A)
      (measure_mono Set.inter_subset_left)
  have hleB : (μ (A ∩ B)).toReal ≤ qh := by
    rw [← hqh]
    exact ENNReal.toReal_mono (htop B)
      (measure_mono Set.inter_subset_right)
  have hunion : (μ (A ∪ B)).toReal ≤ 1 := by
    have h := measure_mono (μ := μ) (Set.subset_univ (A ∪ B))
    rw [measure_univ] at h
    calc (μ (A ∪ B)).toReal ≤ (1 : ENNReal).toReal :=
          ENNReal.toReal_mono (by simp) h
      _ = 1 := by simp
  have hsum : (μ (A ∪ B)).toReal + (μ (A ∩ B)).toReal = qa + qh := by
    have h := measure_union_add_inter (μ := μ) (s := A) (t := B) hB
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (htop _) (htop _),
      ENNReal.toReal_add (htop _) (htop _), hqa, hqh] at h2
    exact h2
  constructor
  · apply max_le
    · exact ENNReal.toReal_nonneg
    · linarith
  · exact le_min hleA hleB

/-- Merger dip bound. -/
theorem merger_dip {G Gm M : ℝ}
    (hGm0 : 0 ≤ Gm) (hGmM : Gm ≤ M) (hM1 : M < 1)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hGmG : Gm ≤ G)
    (_hphase : M - Gm ≤ 1 - G) :
    |(G - Gm) / (1 - M) - G| ≤ M / (1 - M) := by
  have hM0 : 0 ≤ M := le_trans hGm0 hGmM
  have hden : (0 : ℝ) < 1 - M := by linarith
  have heq : (G - Gm) / (1 - M) - G = (G * M - Gm) / (1 - M) := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hden, div_le_div_iff₀ hden hden]
  apply mul_le_mul_of_nonneg_right _ hden.le
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hM0 (sub_nonneg.mpr hG1)]
  · nlinarith [mul_le_mul_of_nonneg_right hG1 hM0]

end CollatzConjecture.GammaTiltFrechetMerger
