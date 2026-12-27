import Mathlib

/-!
# Fourier correlation identity for ball excess (abstract finite core)

Part `lean-f76cd146f27b`, from note `n-13a279de19`.  Abstract finite Fourier
core only: Fourier inversion on `Z/3^t` for the law of `D^H` and the scaling
identity identifying the `3 ∣ j` sub-sum with the level `t-1` term are explicit
hypotheses (`hinv`, `hsub` below), not proved here.  From those we derive

1. the primitive-frequency formula
   `F = (3/2) 3^{-t} ∑_{3∤j} Psi(2^H j) conj(Psi j) phase j`,
2. `B = (3/2) 3^{-t} ∑_{3∤j} ‖Psi j‖^2` as the `H = 0`, trivial-phase case,
3. `‖F‖ ≤ B` for any unit-modulus phases, given the permutation invariance
   `∑_{3∤j} ‖Psi(2^H j)‖^2 = ∑_{3∤j} ‖Psi j‖^2`
   (in the concrete setting `j ↦ 2^H j` permutes primitive residues mod `3^t`).

No ratio-vanishing, no `S_s`/`E_s` bound, and neither Collatz open step is
claimed.  `Psi`, the phases and the residue set are abstract.
-/

namespace FourierBallExcess

open Finset Complex

variable {S : Finset ℤ} {Psi : ℤ → ℂ} {t H : ℕ}

/-- Primitive residues in `S`. -/
def prim (S : Finset ℤ) : Finset ℤ := S.filter (fun j => ¬ (3 : ℤ) ∣ j)

/-- `B_{t+1}` of equation (2). -/
noncomputable def Bval (S : Finset ℤ) (Psi : ℤ → ℂ) (t : ℕ) : ℝ :=
  (3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹ * ∑ j ∈ prim S, ‖Psi j‖ ^ 2

/-- (1) Primitive-sum formula from Fourier inversion (`hinv`) and the scaling
identity (`hsub`: half the level `t-1` term is the `3 ∣ j` sub-sum, which is
the content of `Psi_t(3j') = Psi_{t-1}(j')` plus reindexing). -/
theorem prim_formula {p pPrev : ℂ} {phase : ℤ → ℂ}
    (hinv : p = ((3 : ℝ) ^ t)⁻¹ • ∑ j ∈ S, Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j)
    (hsub : (1 / 2 : ℂ) * pPrev =
      ((3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹ : ℂ) *
        ∑ j ∈ S.filter (fun j => (3 : ℤ) ∣ j), Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j) :
    (3 / 2 : ℂ) * p - (1 / 2 : ℂ) * pPrev =
      ((3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹ : ℂ) *
        ∑ j ∈ prim S, Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun j => (3 : ℤ) ∣ j)
    (fun j => Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j)
  rw [hsub]
  have hc : ((3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹ : ℂ) = (3 / 2 : ℂ) * (((3 : ℝ) ^ t)⁻¹ : ℂ) := by
    push_cast; ring
  rw [hinv, hc]
  have hprim : prim S = S.filter (fun j => ¬ (3 : ℤ) ∣ j) := rfl
  rw [hprim]
  have hsmul : (3 / 2 : ℂ) * (((3 : ℝ) ^ t)⁻¹ • ∑ j ∈ S, Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j)
      = (3 / 2 : ℂ) * (((3 : ℝ) ^ t)⁻¹ : ℂ) *
        ∑ j ∈ S, Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j := by
    simp [Complex.real_smul]; push_cast; ring
  rw [hsmul, ← hsplit]
  ring

/-- (2) The `H = 0`, trivial-phase case is `B_{t+1}` (as a real cast). -/
theorem B_eq_F_zero :
    ((3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹ : ℂ) *
        ∑ j ∈ prim S, Psi (2 ^ 0 * j) * starRingEnd ℂ (Psi j) * 1
      = (Bval S Psi t : ℂ) := by
  unfold Bval
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- (3) Correlation bound `‖F‖ ≤ B` for unit phases, given permutation
invariance of `∑_{3∤j} ‖Psi(2^H j)‖^2`.  Cauchy–Schwarz on primitive
frequencies, as in note `n-13a279de19` equation (3). -/
theorem norm_F_le_B {phase : ℤ → ℂ} (hphase : ∀ j, ‖phase j‖ = 1)
    (hperm : ∑ j ∈ prim S, ‖Psi (2 ^ H * j)‖ ^ 2 = ∑ j ∈ prim S, ‖Psi j‖ ^ 2) :
    ‖((3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹ : ℂ) *
        ∑ j ∈ prim S, Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j‖
      ≤ Bval S Psi t := by
  have hfactor : (0 : ℝ) ≤ (3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹ := by positivity
  have hnorm : ‖((3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹ : ℂ) *
        ∑ j ∈ prim S, Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j‖
      = ((3 / 2 : ℝ) * ((3 : ℝ) ^ t)⁻¹) *
        ‖∑ j ∈ prim S, Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j‖ := by
    simp [norm_mul, Complex.norm_real, abs_of_nonneg (show (0:ℝ) ≤ 3/2 by norm_num),
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) t))]
  rw [hnorm]
  unfold Bval
  apply mul_le_mul_of_nonneg_left _ hfactor
  calc ‖∑ j ∈ prim S, Psi (2 ^ H * j) * starRingEnd ℂ (Psi j) * phase j‖
      ≤ ∑ j ∈ prim S, ‖Psi (2 ^ H * j)‖ * ‖Psi j‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
        simp [norm_mul, hphase j, norm_star]
    _ ≤ Real.sqrt ((∑ j ∈ prim S, ‖Psi (2 ^ H * j)‖ ^ 2) *
          (∑ j ∈ prim S, ‖Psi j‖ ^ 2)) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (prim S)
          (fun j => ‖Psi (2 ^ H * j)‖) (fun j => ‖Psi j‖)
        have hnn : (0 : ℝ) ≤ ∑ j ∈ prim S, ‖Psi (2 ^ H * j)‖ * ‖Psi j‖ :=
          Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        exact Real.le_sqrt_of_sq_le hcs
    _ = ∑ j ∈ prim S, ‖Psi j‖ ^ 2 := by
        rw [hperm, Real.sqrt_mul_self (Finset.sum_nonneg fun j _ => sq_nonneg _)]

end FourierBallExcess
