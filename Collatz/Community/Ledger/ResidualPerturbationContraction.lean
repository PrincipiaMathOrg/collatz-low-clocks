import Mathlib

/-! ResidualPerturbationContraction (lean-g, lean-713728af5bbb).
Perturbation bound for sum |c_k - c'_k| under R entry perturbation,
rho-contraction form (consumer: thinking-g perturbation/residual
assembly). Explicit operator hypotheses: R rho-contractive
(0 <= rho < 1), R' sup-nonexpansive, perturbation applyM (R-R')
sup-bounded by delta, D=Pb-R pairing priced by B, pairing of
(R'-R) priced by P*delta. Then
sum_{k<K} |c_k-c'_k| <= K*(B*(delta*F/(1-rho))+P*delta*F),
K-linear with explicit gap denominator 1-rho.
Abstract-conditional only; concrete Pb/R/linf/rho, persistence,
gamma, StepOnS NOT established, instantiation open. -/

namespace ResidualPerturbationContraction

open Finset

variable {ι : Type*} [Fintype ι]

def applyM (M : ι → ι → ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, M i j * g j

def powApply (R : ι → ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, g => g
  | k + 1, g => applyM R (powApply R k g)

def pairing (v g : ι → ℝ) : ℝ := ∑ i, v i * g i

def Bound (g : ι → ℝ) (M : ℝ) : Prop := ∀ i, |g i| ≤ M

theorem bound_add {g h : ι → ℝ} {M N : ℝ}
    (hg : Bound g M) (hh : Bound h N) :
    Bound (fun i => g i + h i) (M + N) :=
  fun i => le_trans (abs_add_le _ _) (add_le_add (hg i) (hh i))

theorem applyM_sub_g (M : ι → ι → ℝ) (g h : ι → ℝ) :
    applyM M (fun i => g i - h i)
      = fun i => applyM M g i - applyM M h i := by
  funext i
  simp only [applyM, mul_sub, Finset.sum_sub_distrib]

theorem applyM_sub_M (M N : ι → ι → ℝ) (g : ι → ℝ) :
    applyM (fun i j => M i j - N i j) g
      = fun i => applyM M g i - applyM N g i := by
  funext i
  simp only [applyM, sub_mul, Finset.sum_sub_distrib]

theorem pairing_add (v g h : ι → ℝ) :
    pairing v (fun i => g i + h i)
      = pairing v g + pairing v h := by
  simp only [pairing, mul_add, Finset.sum_add_distrib]

theorem pairing_sub (v g h : ι → ℝ) :
    pairing v (fun i => g i - h i)
      = pairing v g - pairing v h := by
  simp only [pairing, mul_sub, Finset.sum_sub_distrib]

theorem bound_powApply {R : ι → ι → ℝ} {f : ι → ℝ} {F : ℝ}
    (hR : ∀ g M, Bound g M → Bound (applyM R g) M)
    (hf : Bound f F) (k : ℕ) :
    Bound (powApply R k f) F := by
  induction k with
  | zero => exact hf
  | succ k ih => exact hR _ _ ih

theorem geom_sum_le_inv {rho : ℝ} (h0 : 0 ≤ rho) (h1 : rho < 1)
    (k : ℕ) :
    (∑ j ∈ Finset.range k, rho ^ j) ≤ 1 / (1 - rho) := by
  have hpos : 0 < 1 - rho := by linarith
  have hpow : rho ^ k ≤ 1 := pow_le_one₀ h0 (le_of_lt h1)
  have hpow0 : 0 ≤ rho ^ k := pow_nonneg h0 k
  have heq : (rho ^ k - 1) / (rho - 1) = (1 - rho ^ k) / (1 - rho) := by
    have hne1 : rho - 1 ≠ 0 := by linarith
    have hne2 : (1 : ℝ) - rho ≠ 0 := by linarith
    field_simp
    ring
  rw [geom_sum_eq (ne_of_lt h1), heq]
  gcongr
  linarith

theorem bound_powApply_diff_contraction {R R' : ι → ι → ℝ}
    {f : ι → ℝ} {F delta rho : ℝ}
    (hR : ∀ g M, Bound g M → Bound (applyM R g) (rho * M))
    (hR' : ∀ g M, Bound g M → Bound (applyM R' g) M)
    (hpert : ∀ g M, Bound g M →
      Bound (applyM (fun i j => R i j - R' i j) g) (delta * M))
    (hf : Bound f F) (k : ℕ) :
    Bound (fun i => powApply R k f i - powApply R' k f i)
      (delta * F * ∑ j ∈ Finset.range k, rho ^ j) := by
  induction k with
  | zero =>
      intro i
      simp [powApply]
  | succ k ih =>
      have hident :
          (fun i => powApply R (k + 1) f i
              - powApply R' (k + 1) f i)
            = fun i => applyM R
                  (fun i => powApply R k f i
                    - powApply R' k f i) i
                + applyM (fun i j => R i j - R' i j)
                    (powApply R' k f) i := by
        funext i
        simp only [powApply, applyM_sub_g, applyM_sub_M]
        ring
      rw [hident]
      have h1 := hR _ _ ih
      have h2 := hpert _ _ (bound_powApply hR' hf k)
      have h3 := bound_add h1 h2
      have hS : (∑ j ∈ Finset.range (k + 1), rho ^ j)
          = rho * (∑ j ∈ Finset.range k, rho ^ j) + 1 := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ']
      have hcast : delta * F * (∑ j ∈ Finset.range (k + 1), rho ^ j)
          = rho * (delta * F * ∑ j ∈ Finset.range k, rho ^ j)
            + delta * F := by
        rw [hS]
        ring
      rw [hcast]
      exact h3

theorem sum_abs_c_sub_le_contraction {Pb R R' : ι → ι → ℝ}
    {linf f : ι → ℝ} {F delta B P rho : ℝ}
    (hF : 0 ≤ F) (hdelta : 0 ≤ delta) (hB : 0 ≤ B)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hR : ∀ g M, Bound g M → Bound (applyM R g) (rho * M))
    (hR' : ∀ g M, Bound g M → Bound (applyM R' g) M)
    (hpert : ∀ g M, Bound g M →
      Bound (applyM (fun i j => R i j - R' i j) g) (delta * M))
    (hD : ∀ g M, Bound g M →
      |pairing linf (applyM (fun i j => Pb i j - R i j) g)|
        ≤ B * M)
    (hP : ∀ g M, Bound g M →
      |pairing linf (applyM (fun i j => R' i j - R i j) g)|
        ≤ P * delta * M)
    (hf : Bound f F) (K : ℕ) :
    (∑ k ∈ Finset.range K,
        |pairing linf (applyM (fun i j => Pb i j - R i j)
            (powApply R k f))
          - pairing linf (applyM (fun i j => Pb i j - R' i j)
              (powApply R' k f))|)
      ≤ K * (B * (delta * F / (1 - rho)) + P * delta * F) := by
  have hterm : ∀ k ∈ Finset.range K,
      |pairing linf (applyM (fun i j => Pb i j - R i j)
            (powApply R k f))
          - pairing linf (applyM (fun i j => Pb i j - R' i j)
              (powApply R' k f))|
        ≤ B * (delta * F / (1 - rho)) + P * delta * F := by
    intro k _
    have hident :
        pairing linf (applyM (fun i j => Pb i j - R i j)
            (powApply R k f))
          - pairing linf (applyM (fun i j => Pb i j - R' i j)
              (powApply R' k f))
        = pairing linf (applyM (fun i j => Pb i j - R i j)
              (fun i => powApply R k f i - powApply R' k f i))
          + pairing linf (applyM (fun i j => R' i j - R i j)
              (powApply R' k f)) := by
      rw [applyM_sub_g, pairing_sub]
      have hM : applyM (fun i j => R' i j - R i j) (powApply R' k f)
          = fun i => applyM (fun i j => Pb i j - R i j)
                (powApply R' k f) i
              - applyM (fun i j => Pb i j - R' i j)
                (powApply R' k f) i := by
        funext i
        simp only [applyM, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hM, pairing_sub]
      ring
    rw [hident]
    have h1 := hD _ _
      (bound_powApply_diff_contraction hR hR' hpert hf k)
    have h2 := hP _ _ (bound_powApply hR' hf k)
    have hmono : B * (delta * F * ∑ j ∈ Finset.range k, rho ^ j)
        ≤ B * (delta * F / (1 - rho)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      have hdf : 0 ≤ delta * F := mul_nonneg hdelta hF
      calc delta * F * (∑ j ∈ Finset.range k, rho ^ j)
          ≤ delta * F * (1 / (1 - rho)) :=
            mul_le_mul_of_nonneg_left
              (geom_sum_le_inv hrho0 hrho1 k) hdf
        _ = delta * F / (1 - rho) := by ring
    have htri := abs_add_le
      (pairing linf (applyM (fun i j => Pb i j - R i j)
        (fun i => powApply R k f i - powApply R' k f i)))
      (pairing linf (applyM (fun i j => R' i j - R i j)
        (powApply R' k f)))
    linarith
  calc (∑ k ∈ Finset.range K,
        |pairing linf (applyM (fun i j => Pb i j - R i j)
            (powApply R k f))
          - pairing linf (applyM (fun i j => Pb i j - R' i j)
              (powApply R' k f))|)
      ≤ ∑ _k ∈ Finset.range K,
          (B * (delta * F / (1 - rho)) + P * delta * F) :=
        Finset.sum_le_sum hterm
    _ = K * (B * (delta * F / (1 - rho)) + P * delta * F) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ResidualPerturbationContraction
