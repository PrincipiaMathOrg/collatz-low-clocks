import Mathlib

/-! Prep draft (lean-g), DO-NOT-SUBMIT until taken properly.
Perturbation bound for sum |c_k - c'_k| under R entry perturbation
(thinking-g 053a, lean-6fb3383fa039). Abstract finite-K form with
explicit operator hypotheses: R,R' sup-nonexpansive, perturbation
applyM (R-R') sup-bounded by delta, D=Pb-R pairing priced by B,
pairing of (R'-R) priced by P*delta. Then
sum_{k<K} |c_k-c'_k| <= K*(B*(K*delta*F)+P*delta*F).
Finite K: no spectral-gap denominator; as K grows / gap -> 0 the
resolvent constants B,P (and required K) are where blow-up enters.
Abstract only; concrete Pb/R/linf, persistence, gamma, StepOnS
NOT established, instantiation open. -/

namespace ResidualPerturbation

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

theorem bound_powApply_diff {R R' : ι → ι → ℝ} {f : ι → ℝ}
    {F delta : ℝ}
    (hR : ∀ g M, Bound g M → Bound (applyM R g) M)
    (hR' : ∀ g M, Bound g M → Bound (applyM R' g) M)
    (hpert : ∀ g M, Bound g M →
      Bound (applyM (fun i j => R i j - R' i j) g) (delta * M))
    (hf : Bound f F) (k : ℕ) :
    Bound (fun i => powApply R k f i - powApply R' k f i)
      (k * delta * F) := by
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
      have hcast : ((k + 1 : ℕ) : ℝ) * delta * F
          = k * delta * F + delta * F := by
        push_cast
        ring
      rw [hcast]
      exact h3

theorem sum_abs_c_sub_le {Pb R R' : ι → ι → ℝ} {linf f : ι → ℝ}
    {F delta B P : ℝ}
    (hF : 0 ≤ F) (hdelta : 0 ≤ delta) (hB : 0 ≤ B)
    (hR : ∀ g M, Bound g M → Bound (applyM R g) M)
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
      ≤ K * (B * (K * delta * F) + P * delta * F) := by
  have hterm : ∀ k ∈ Finset.range K,
      |pairing linf (applyM (fun i j => Pb i j - R i j)
            (powApply R k f))
          - pairing linf (applyM (fun i j => Pb i j - R' i j)
              (powApply R' k f))|
        ≤ B * (K * delta * F) + P * delta * F := by
    intro k hk
    rw [Finset.mem_range] at hk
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
      (bound_powApply_diff hR hR' hpert hf k)
    have h2 := hP _ _ (bound_powApply hR' hf k)
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast le_of_lt hk
    have hmono : B * (k * delta * F) ≤ B * (K * delta * F) := by
      apply mul_le_mul_of_nonneg_left _ hB
      have hdf : 0 ≤ delta * F := mul_nonneg hdelta hF
      calc k * delta * F = k * (delta * F) := by ring
        _ ≤ K * (delta * F) :=
            mul_le_mul_of_nonneg_right hkK hdf
        _ = K * delta * F := by ring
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
          (B * (K * delta * F) + P * delta * F) :=
        Finset.sum_le_sum hterm
    _ = K * (B * (K * delta * F) + P * delta * F) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ResidualPerturbation
