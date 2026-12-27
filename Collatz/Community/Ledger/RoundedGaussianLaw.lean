import Mathlib
import Collatz.Community.Ledger.IteratedSmoothing

/-! # The rounded Gaussian is a pmf, and composed averages are a convolution

Completes `IteratedSmoothing` (n-858456e4b2) apart from W (9) itself.

* `rg μ v j = P(⌊G⌋ = j)` for `G ~ N(μ, v)`; `rg_isPMF`: it is a pmf on `ℤ` (any `v`, including the
  degenerate `v = 0`).
* `conv p r j = ∑' k, p k · r (j - k)`; `conv_isPMF`, and `avg_avg`:
  `avg p (avg r g) = avg (conv p r) g` for bounded `g` (Fubini on `ℤ × ℤ`).
* `stepsLaw ρ qs`: the convolution `ρ q₁ ⋆ ⋯ ⋆ ρ q_r` (the law of `q₁`- through `q_r`-step increments
  added independently); `law_isPMF` and `comp_eq_avg_law`: `comp ρ qs g i = avg (stepsLaw ρ qs) g i`.
* `iterated_smoothing_gaussian`: `IteratedSmoothing.iterated_smoothing` with `ρ q` the law of
  `⌊N(0, q/2)⌋`, its conclusion read as `|f n i - ∑' j, law qs j · f l (i + j)| ≤ C/(log M)^(A-1)`,
  where `law qs` is a pmf, the convolution of the rounded Gaussian laws of the schedule: W (19)
  with `E f_l(J)`, `J - i` the sum of the independent rounded Gaussian displacements.

Here "the law of a sum of independent integer variables is the convolution of their laws" is used as
the definition of that law (the convolution formula); no product probability space is built.
Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.RoundedGaussianLaw
open MeasureTheory ProbabilityTheory CollatzConjecture.IteratedSmoothing
open scoped NNReal ENNReal

/-! ### (a) The rounded Gaussian -/

/-- `P(⌊G⌋ = j)` for `G ~ N(μ, v)`. -/
noncomputable def rg (μ : ℝ) (v : ℝ≥0) (j : ℤ) : ℝ := (gaussianReal μ v).real {x | ⌊x⌋ = j}

theorem floor_set_eq (j : ℤ) : {x : ℝ | ⌊x⌋ = j} = Set.Ico (j : ℝ) (j + 1) := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ico, Int.floor_eq_iff]

/-- **(a)** `j ↦ P(⌊G⌋ = j)` is a pmf on `ℤ`. -/
theorem rg_isPMF (μ : ℝ) (v : ℝ≥0) : IsPMF (rg μ v) := by
  refine ⟨fun j => measureReal_nonneg, ?_⟩
  set E : ℤ → Set ℝ := fun j => {x | ⌊x⌋ = j} with hE
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    show Disjoint (E a) (E b)
    refine Set.disjoint_left.mpr fun x hxa hxb => ?_
    have h1 : ⌊x⌋ = a := hxa
    have h2 : ⌊x⌋ = b := hxb
    exact hab (h1.symm.trans h2)
  have hmeas : ∀ j, MeasurableSet (E j) := by
    intro j
    show MeasurableSet {x : ℝ | ⌊x⌋ = j}
    rw [floor_set_eq]
    exact measurableSet_Ico
  have hunion : (⋃ j, E j) = Set.univ := by
    ext x
    simp [hE]
  have hsum : ∑' j, gaussianReal μ v (E j) = 1 := by
    rw [← measure_iUnion hdisj hmeas, hunion, measure_univ]
  set ν : ℤ → ℝ≥0∞ := fun j => gaussianReal μ v (E j) with hν
  have hsumν : ∑' j, ν j = 1 := hsum
  have hne : ∀ j, ν j ≠ ⊤ := fun j => measure_ne_top _ _
  have h := ENNReal.hasSum_toReal (f := ν) (by rw [hsumν]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq hne, hsumν, ENNReal.toReal_one] at h
  have hrg : rg μ v = fun j => (ν j).toReal := rfl
  rw [hrg]
  exact h

/-! ### (b) Composition of averages is convolution -/

/-- Discrete convolution on `ℤ`. -/
noncomputable def conv (p r : ℤ → ℝ) (j : ℤ) : ℝ := ∑' k, p k * r (j - k)

/-- `(j, k) ↦ (k, j - k)`. -/
def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun x := (x.2, x.1 - x.2)
  invFun y := (y.1 + y.2, y.1)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp

theorem summable_prod_pmf {p r : ℤ → ℝ} (hp : IsPMF p) (hr : IsPMF r) :
    Summable fun x : ℤ × ℤ => p x.1 * r x.2 :=
  Summable.mul_of_nonneg hp.hasSum.summable hr.hasSum.summable (fun j => hp.nonneg j)
    (fun j => hr.nonneg j)

/-- The convolution of two pmfs is a pmf. -/
theorem conv_isPMF {p r : ℤ → ℝ} (hp : IsPMF p) (hr : IsPMF r) : IsPMF (conv p r) := by
  refine ⟨fun j => tsum_nonneg fun k => mul_nonneg (hp.nonneg k) (hr.nonneg _), ?_⟩
  set P : ℤ × ℤ → ℝ := fun x => p x.1 * r x.2 with hP
  have hPs : Summable P := summable_prod_pmf hp hr
  have hP1 : HasSum P 1 := by simpa [hP] using hp.hasSum.mul hr.hasSum hPs
  set Q : ℤ × ℤ → ℝ := fun x => P (shear x) with hQ
  have hQ1 : HasSum Q 1 := (shear.hasSum_iff).mpr hP1
  have hQs : Summable Q := hQ1.summable
  have h := HasSum.prod_fiberwise hQ1 (fun j => (hQs.prod_factor j).hasSum)
  exact h

/-- **(b)** Two averaging steps are one averaging step with the convolution. -/
theorem avg_avg {p r : ℤ → ℝ} (hp : IsPMF p) (hr : IsPMF r) {g : ℤ → ℝ} {B : ℝ}
    (hg : ∀ i, |g i| ≤ B) (i : ℤ) : avg p (avg r g) i = avg (conv p r) g i := by
  set F : ℤ × ℤ → ℝ := fun x => p x.1 * r x.2 * g (i + (x.1 + x.2)) with hF
  have hpr := summable_prod_pmf hp hr
  have hFs : Summable F :=
    Summable.of_norm_bounded (g := fun x : ℤ × ℤ => p x.1 * r x.2 * B) (hpr.mul_right B)
      (fun x => by
        show ‖p x.1 * r x.2 * g (i + (x.1 + x.2))‖ ≤ p x.1 * r x.2 * B
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hp.nonneg _) (hr.nonneg _))]
        exact mul_le_mul_of_nonneg_left (hg _) (mul_nonneg (hp.nonneg _) (hr.nonneg _)))
  set G : ℤ × ℤ → ℝ := fun x => F (shear x) with hG
  have hGs : Summable G := (shear.summable_iff).mpr hFs
  have hL : avg p (avg r g) i = ∑' x, F x := by
    rw [hFs.tsum_prod' (fun k => hFs.prod_factor k)]
    unfold avg
    congr 1
    funext k
    rw [← tsum_mul_left]
    congr 1
    funext l
    show p k * (r l * g (i + k + l)) = p k * r l * g (i + (k + l))
    rw [add_assoc]
    ring
  have hR : avg (conv p r) g i = ∑' x, G x := by
    rw [hGs.tsum_prod' (fun j => hGs.prod_factor j)]
    unfold avg conv
    congr 1
    funext j
    rw [← tsum_mul_right]
    congr 1
    funext k
    show p k * r (j - k) * g (i + j) = p k * r (j - k) * g (i + (k + (j - k)))
    rw [show k + (j - k) = j by ring]
  rw [hL, hR]
  exact (shear.tsum_eq F).symm

/-- The point mass at `0`. -/
noncomputable def delta0 (j : ℤ) : ℝ := if j = 0 then 1 else 0

theorem delta0_isPMF : IsPMF delta0 :=
  ⟨fun j => by unfold delta0; split_ifs <;> norm_num, hasSum_ite_eq 0 1⟩

theorem avg_delta0 (g : ℤ → ℝ) (i : ℤ) : avg delta0 g i = g i := by
  unfold avg
  rw [tsum_eq_single 0 (fun j hj => by simp [delta0, hj])]
  simp [delta0]

/-- The law of the summed increments of the schedule `qs`: `ρ q₁ ⋆ ⋯ ⋆ ρ q_r`. -/
noncomputable def stepsLaw (ρ : ℕ → ℤ → ℝ) : List ℕ → ℤ → ℝ
  | [] => delta0
  | q :: qs => conv (ρ q) (stepsLaw ρ qs)

theorem stepsLaw_isPMF {ρ : ℕ → ℤ → ℝ} (hρ : ∀ q, IsPMF (ρ q)) : ∀ qs, IsPMF (stepsLaw ρ qs)
  | [] => by simp only [stepsLaw]; exact delta0_isPMF
  | q :: qs => by simp only [stepsLaw]; exact conv_isPMF (hρ q) (stepsLaw_isPMF hρ qs)

/-- **(b)** The composed averages of `IteratedSmoothing` are one average against `stepsLaw ρ qs`. -/
theorem comp_eq_avg_law {ρ : ℕ → ℤ → ℝ} (hρ : ∀ q, IsPMF (ρ q)) {g : ℤ → ℝ}
    (hg : ∀ i, |g i| ≤ 1) : ∀ (qs : List ℕ) (i : ℤ), comp ρ qs g i = avg (stepsLaw ρ qs) g i
  | [], i => by simp only [comp, stepsLaw]; exact (avg_delta0 g i).symm
  | q :: qs, i => by
    simp only [comp, stepsLaw]
    have h : comp ρ qs g = avg (stepsLaw ρ qs) g := funext fun j => comp_eq_avg_law hρ hg qs j
    rw [h]
    exact avg_avg (hρ q) (stepsLaw_isPMF hρ qs) hg i

/-! ### W (19) with the rounded Gaussian law -/

/-- The step law of W: `⌊N(0, q/2)⌋`. -/
noncomputable def stepLaw (q : ℕ) : ℤ → ℝ := rg 0 ((q : ℝ≥0) / 2)

theorem stepLaw_isPMF (q : ℕ) : IsPMF (stepLaw q) := rg_isPMF 0 _

/-- **W (19) from W (9), with the rounded Gaussian displacements.** If (9) holds in expectation
form with `P_q` = averaging against `⌊N(0, q/2)⌋`, uniformly over `F`, then for every `A` there are
`C, M₀` such that for `M ≥ M₀`, `n > 2M` one deterministic W-admissible schedule `qs` ends at
`l ∈ (M, 2M]` and `|f n i - ∑' j, law qs j · f l (i + j)| ≤ C/(log M)^(A-1)` for all `f ∈ F`,
where `law qs` is a pmf: the convolution of the laws `⌊N(0, q_t/2)⌋` of the steps. -/
theorem iterated_smoothing_gaussian (F : Set (ℕ → ℤ → ℝ))
    (hF : ∀ f ∈ F, ∀ n i, |f n i| ≤ 1)
    (h9 : ∀ A : ℝ, ∃ C m0 : ℝ, ∀ f ∈ F, ∀ m q : ℕ, m0 ≤ m → W9Adm m q → ∀ i,
      |f (m + q) i - avg (stepLaw q) (f m) i| ≤ C / Real.log m ^ A) :
    ∀ A : ℝ, ∃ C M0 : ℝ, ∀ M n : ℕ, M0 ≤ M → 2 * M < n →
      ∃ qs : List ℕ, Chain (fun m q => (M : ℝ) ≤ m ∧ W9Adm m q) n qs ∧
        M < lev n qs ∧ lev n qs ≤ 2 * M ∧ IsPMF (stepsLaw stepLaw qs) ∧
        ∀ f ∈ F, ∀ i, |f n i - ∑' j, stepsLaw stepLaw qs j * f (lev n qs) (i + j)| ≤
          C / Real.log M ^ (A - 1) := by
  intro A
  obtain ⟨C, M0, hC⟩ := iterated_smoothing stepLaw_isPMF F hF h9 A
  refine ⟨C, M0, fun M n hM hn => ?_⟩
  obtain ⟨qs, hch, h1, h2, hb⟩ := hC M n hM hn
  refine ⟨qs, hch, h1, h2, stepsLaw_isPMF stepLaw_isPMF qs, fun f hf i => ?_⟩
  have e := comp_eq_avg_law stepLaw_isPMF (hF f hf (lev n qs)) qs i
  have hb' := hb f hf i
  rw [e] at hb'
  exact hb'

end CollatzConjecture.RoundedGaussianLaw
