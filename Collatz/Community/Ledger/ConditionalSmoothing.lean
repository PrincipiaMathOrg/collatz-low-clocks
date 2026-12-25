import Mathlib
import Collatz.Community.Ledger.IteratedSmoothing

/-! # W (9) in its conditional form implies the expectation form used by `IteratedSmoothing`

W (9) (W §7) is a conditional L¹ estimate: `E | E(B_n(i) | D_m) - P_q B_m(i) | ≤ C (log m)^{-A}`.
`IteratedSmoothing.iterated_smoothing` (n-858456e4b2) assumes only its expectation
`|E B_n(i) - ∑' j, π_q(j) E B_m(i+j)| ≤ C (log m)^{-A}`. Here:

* `expectation_of_conditional`: on a probability space, for any sub-σ-algebra `m`, any `X`, any
  pmf `ρ` and any a.e.-strongly-measurable `Y j` with `|Y j| ≤ 1`:
  `∫ |E[X | m] - ∑' j, ρ j · Y j| ≤ ε  ⟹  |∫ X - ∑' j, ρ j · ∫ Y j| ≤ ε`.
  (The predictor `∑' j, ρ j · Y j` is shown measurable as an a.e. limit of finite partial sums,
  bounded hence integrable; `∫` and `∑'` commute by `integral_tsum_of_summable_integral_norm`;
  `∫ E[X|m] = ∫ X` by `integral_condExp`; then `|∫ f| ≤ ∫ |f|`.)
* `iterated_smoothing_conditional`: `IteratedSmoothing.iterated_smoothing` with W (9) assumed in
  its conditional form, for a family `𝓑` of bounded measurable observables `B n i : Ω → ℝ` and
  coarse σ-algebras `D m`, with the means `∫ B n i` as the level functions.

Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.ConditionalSmoothing
open MeasureTheory CollatzConjecture.IteratedSmoothing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_of_abs_le {g : Ω → ℝ} (hm : AEStronglyMeasurable g P)
    (h1 : ∀ ω, |g ω| ≤ 1) : Integrable g P :=
  ⟨hm, HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact h1 ω)⟩

theorem abs_integral_le_one {g : Ω → ℝ} (hm : AEStronglyMeasurable g P)
    (h1 : ∀ ω, |g ω| ≤ 1) : |∫ ω, g ω ∂P| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ ω, |g ω| ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
        integral_mono (integrable_of_abs_le hm h1).abs (integrable_const 1) (fun ω => h1 ω)
    _ = 1 := by simp

/-- **Conditional ⟹ expectation.** -/
theorem expectation_of_conditional {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {ρ : ℤ → ℝ}
    (hρ : IsPMF ρ) {X : Ω → ℝ} {Y : ℤ → Ω → ℝ} (hYm : ∀ j, AEStronglyMeasurable[mΩ] (Y j) P)
    (hY1 : ∀ j ω, |Y j ω| ≤ 1) {ε : ℝ}
    (h9c : ∫ ω, |condExp m P X ω - ∑' j, ρ j * Y j ω| ∂P ≤ ε) :
    |∫ ω, X ω ∂P - ∑' j, ρ j * ∫ ω, Y j ω ∂P| ≤ ε := by
  set Z : Ω → ℝ := fun ω => ∑' j, ρ j * Y j ω with hZ
  have hs : ∀ ω, Summable fun j => ρ j * Y j ω := fun ω =>
    Summable.of_norm_bounded (g := fun j => ρ j * 1) (hρ.hasSum.summable.mul_right 1) (fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg j)]
      exact mul_le_mul_of_nonneg_left (hY1 j ω) (hρ.nonneg j))
  have hZ1 : ∀ ω, |Z ω| ≤ 1 := by
    intro ω
    have := avg_abs_le hρ (g := fun k => Y k ω) (B := 1) (fun k => hY1 k ω) 0
    simpa [avg, hZ] using this
  -- measurability of the predictor: an a.e. limit of finite partial sums
  have hg : ∀ N : ℕ, AEStronglyMeasurable[mΩ]
      (fun ω => ∑ n ∈ Finset.range N, (ρ n * Y n ω + ρ (-n) * Y (-n) ω)) P := fun N =>
    Finset.aestronglyMeasurable_fun_sum
      (f := fun (n : ℕ) (ω : Ω) => ρ (n : ℤ) * Y (n : ℤ) ω + ρ (-(n : ℤ)) * Y (-(n : ℤ)) ω) _ (fun n _ =>
      ((hYm n).const_mul (ρ n)).add ((hYm (-n)).const_mul (ρ (-n))))
  have hlim : ∀ ω, Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, (ρ n * Y n ω + ρ (-n) * Y (-n) ω))
      Filter.atTop (nhds (Z ω + ρ 0 * Y 0 ω)) := by
    intro ω
    have := ((hs ω).hasSum.nat_add_neg).tendsto_sum_nat
    simpa [hZ] using this
  have hZ' : AEStronglyMeasurable[mΩ] (fun ω => Z ω + ρ 0 * Y 0 ω) P :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop hg (ae_of_all _ hlim)
  have hZm : AEStronglyMeasurable[mΩ] Z P := by
    have := hZ'.sub ((hYm 0).const_mul (ρ 0))
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp
  have hZi : Integrable Z P := integrable_of_abs_le hZm hZ1
  -- the integral of the predictor
  have hYi : ∀ j, Integrable (Y j) P := fun j => integrable_of_abs_le (hYm j) (hY1 j)
  have hFi : ∀ j, Integrable (fun ω => ρ j * Y j ω) P := fun j => (hYi j).const_mul (ρ j)
  have hFn : ∀ j, ∫ ω, ‖ρ j * Y j ω‖ ∂P ≤ ρ j := by
    intro j
    calc ∫ ω, ‖ρ j * Y j ω‖ ∂P ≤ ∫ _ω, ρ j ∂P :=
          integral_mono (hFi j).norm (integrable_const _) (fun ω => by
            show ‖ρ j * Y j ω‖ ≤ ρ j
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg j)]
            exact mul_le_of_le_one_right (hρ.nonneg j) (hY1 j ω))
      _ = ρ j := by simp
  have hsumF : Summable fun j => ∫ ω, ‖ρ j * Y j ω‖ ∂P :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg fun ω => norm_nonneg _) hFn
      hρ.hasSum.summable
  have hswap := integral_tsum_of_summable_integral_norm hFi hsumF
  have hint : ∫ ω, Z ω ∂P = ∑' j, ρ j * ∫ ω, Y j ω ∂P := by
    calc ∫ ω, Z ω ∂P = ∫ ω, ∑' j, ρ j * Y j ω ∂P := rfl
      _ = ∑' j, ∫ ω, ρ j * Y j ω ∂P := hswap.symm
      _ = ∑' j, ρ j * ∫ ω, Y j ω ∂P := by
          congr 1
          funext j
          exact integral_const_mul (ρ j) (Y j)
  have hce : ∫ ω, condExp m P X ω ∂P = ∫ ω, X ω ∂P := integral_condExp hm
  rw [← hce, ← hint, ← integral_sub integrable_condExp hZi]
  exact abs_integral_le_integral_abs.trans h9c

/-- **W (19) from W (9) in its conditional form.** Let `𝓑` be a family of observables
`B n i : Ω → ℝ` (a.e. strongly measurable, `|B| ≤ 1`) on a probability space, `D m ≤ mΩ` the coarse
σ-algebras, and suppose W (9) holds in conditional L¹ form, uniformly over `𝓑`:
`∫ |E[B (m+q) i | D m] - ∑' j, ρ_q j · B m (i+j)| ≤ C / (log m)^A` for admissible `(m, q)`,
`m ≥ m₀`. Then the conclusion of `IteratedSmoothing.iterated_smoothing` holds for the means
`f n i = ∫ B n i`. -/
theorem iterated_smoothing_conditional (D : ℕ → MeasurableSpace Ω) (hD : ∀ m, D m ≤ mΩ)
    {ρ : ℕ → ℤ → ℝ} (hρ : ∀ q, IsPMF (ρ q)) (𝓑 : Set (ℕ → ℤ → Ω → ℝ))
    (hBm : ∀ B ∈ 𝓑, ∀ n i, AEStronglyMeasurable (B n i) P)
    (hB1 : ∀ B ∈ 𝓑, ∀ n i ω, |B n i ω| ≤ 1)
    (h9 : ∀ A : ℝ, ∃ C m0 : ℝ, ∀ B ∈ 𝓑, ∀ m q : ℕ, m0 ≤ m → W9Adm m q → ∀ i,
      ∫ ω, |condExp (D m) P (B (m + q) i) ω - ∑' j, ρ q j * B m (i + j) ω| ∂P ≤
        C / Real.log m ^ A) :
    ∀ A : ℝ, ∃ C M0 : ℝ, ∀ M n : ℕ, M0 ≤ M → 2 * M < n →
      ∃ qs : List ℕ, Chain (fun m q => (M : ℝ) ≤ m ∧ W9Adm m q) n qs ∧
        M < lev n qs ∧ lev n qs ≤ 2 * M ∧
        ∀ B ∈ 𝓑, ∀ i, |∫ ω, B n i ω ∂P - comp ρ qs (fun k => ∫ ω, B (lev n qs) k ω ∂P) i| ≤
          C / Real.log M ^ (A - 1) := by
  have hF : ∀ f ∈ ((fun B : ℕ → ℤ → Ω → ℝ => fun n i => ∫ ω, B n i ω ∂P) '' 𝓑), ∀ n i, |f n i| ≤ 1 := by
    rintro f ⟨B, hB, rfl⟩ n i
    exact abs_integral_le_one (hBm B hB n i) (hB1 B hB n i)
  have h9' : ∀ A : ℝ, ∃ C m0 : ℝ, ∀ f ∈ ((fun B : ℕ → ℤ → Ω → ℝ => fun n i => ∫ ω, B n i ω ∂P) '' 𝓑), ∀ m q : ℕ, m0 ≤ m → W9Adm m q → ∀ i,
      |f (m + q) i - avg (ρ q) (f m) i| ≤ C / Real.log m ^ A := by
    intro A
    obtain ⟨C, m0, hC⟩ := h9 A
    refine ⟨C, m0, ?_⟩
    rintro f ⟨B, hB, rfl⟩ m q hm hq i
    show |∫ ω, B (m + q) i ω ∂P - ∑' j, ρ q j * ∫ ω, B m (i + j) ω ∂P| ≤ C / Real.log m ^ A
    exact expectation_of_conditional (hD m) (hρ q) (Y := fun j => B m (i + j))
      (fun j => hBm B hB m (i + j)) (fun j ω => hB1 B hB m (i + j) ω) (hC B hB m q hm hq i)
  intro A
  obtain ⟨C, M0, hC⟩ := iterated_smoothing hρ ((fun B : ℕ → ℤ → Ω → ℝ => fun n i => ∫ ω, B n i ω ∂P) '' 𝓑) hF h9' A
  refine ⟨C, M0, fun M n hM hn => ?_⟩
  obtain ⟨qs, hch, h1, h2, hb⟩ := hC M n hM hn
  exact ⟨qs, hch, h1, h2, fun B hB i => hb _ ⟨B, hB, rfl⟩ i⟩

end CollatzConjecture.ConditionalSmoothing
