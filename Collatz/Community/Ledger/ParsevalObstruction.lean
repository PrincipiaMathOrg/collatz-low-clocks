import Mathlib

/-!
# Parseval obstruction, shift averaging, uniform-τ counterexample, Φ periodicity

Standalone formalization of the proved mechanisms in think106
(`worker-w10a-think106/REPORT.md`, §§2–4), for Principia Collatz Lean part
`lean-044f1b249596` "Formalize Parseval obstruction shift averaging".
Prior landed file: `Collatz/Community/Ledger/ConvexityKernel.lean`
(Parseval on `Fin 512` for a distribution); here the modulus `M` is general
(think106 uses `M = 2^(t+9)`) and the Fourier transform is of a *set* `A`
of residues (the injective image of surviving words, `W = |A|`).

What is proved:

* **Parseval (§3).** For `F(j) = ∑_{a∈A} ω^{ja}`, `ω = e^{2πi/M}`,
  `∑_j ‖F(j)‖² = M·|A|` exactly.
* **Absolute-value obstruction (§3).** If `‖F(j)‖ ≤ Φ_j·|A|` for all `j`
  and `∑_j Φ_j² ≤ S`, then `M ≤ |A|·S`.  Hence when `|A|·S < M`
  (think106: `S = exp(0.03t)`, `|A| ≤ λ^t`, `M = 2^(t+9)`, so
  `M/|A| ≥ 512·exp(0.034688t) > S` for large `t`) no summable
  absolute-value Fourier bound exists: the allowable-loss statement is
  exactly phase cancellation in the shifted sum, not decay of `|F|`.
  The bound `|A| ≤ λ^t` itself is a hypothesis-side input, not proved here.
* **Shift formula and averaging (§3).** With
  `N_c = #{(a,b) ∈ A×A : a - b = c}` in `ZMod M`,
  `N_c = M⁻¹ ∑_j ‖F(j)‖² ω^{-jc}` (complex identity), `∑_c N_c = |A|²`,
  so the average over shifts is exactly `|A|²/M`, and the number of
  shifts with `N_c > T` is at most `|A|²/T` (Markov).  Averaging over
  shifts is free; the specific shift `c = 3^o τ` is everything.
* **Uniform-τ counterexample (§2).** At shift `c = 0`, `N_0 = |A|`
  (diagonal pairs only).  For `M = 2^(t+9)` and `τ = 2^(t+9)`,
  `3^o·τ ≡ 0 (mod M)`, so an injective word-residue map has deep count
  exactly `W`, which exceeds any target `S·W²/M` with `M > S·W`.
  Equidistribution uniform in `τ` is therefore false as stated; a
  `C(τ)` factor / burn-in / Ψ-weighting is necessary (think106 §2).
* **Φ periodicity (§4).** `Φ_j = ∑_e p_e ω_{512}^{je}` for integer `j`
  is `512`-periodic, `Φ_{512k} = 1` for a distribution `p`; hence
  "`Φ_j` decays as `j → ∞`" is impossible unless trivial, and the
  correct twisted target is a uniform bound on a weighted average of
  `Φ_j` over `j mod 512`, not decay in `j`.

What is NOT proved: corrected equidistribution
`N_deep ≤ C(τ)exp(0.03t)WW'/2^(t+9)poly(t)`, the twisted bound
`sup_t B_t(1) ≤ 0.05`, averaged `p00_9 ≤ 0.10`, exponential `D_t`
decay, and the downstream block-contraction / PAIR-lite / StepOnS
links.  Neither `noDivergentOrbit` nor `noNontrivialCycle` is
discharged.  No callback claim is made.
-/

namespace CollatzConjecture.ParsevalObstruction

open Finset Complex

/-! ## 1. Roots of unity, orthogonality, Parseval for a set of residues -/

/-- The primitive `M`-th root of unity `ω_M = e^{2πi/M}`. -/
noncomputable def ωM (M : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (M : ℕ))

theorem isPrimitiveRoot_ωM {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (ωM M) M :=
  Complex.isPrimitiveRoot_exp M (by omega)

theorem ωM_ne_zero {M : ℕ} (hM : 0 < M) : ωM M ≠ 0 :=
  (isPrimitiveRoot_ωM hM).ne_zero (by omega)

theorem norm_ωM {M : ℕ} (hM : 0 < M) : ‖ωM M‖ = 1 := by
  unfold ωM
  rw [Complex.norm_exp]
  simp

theorem ωM_zpow_M {M : ℕ} (hM : 0 < M) : ωM M ^ ((M : ℕ) : ℤ) = 1 :=
  ((isPrimitiveRoot_ωM hM).zpow_eq_one_iff_dvd _).mpr (dvd_refl _)

theorem conj_ωM {M : ℕ} (hM : 0 < M) :
    (starRingEnd ℂ) (ωM M) = (ωM M)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ωM hM]
  norm_num

theorem conj_ωM_zpow {M : ℕ} (hM : 0 < M) (k : ℤ) :
    (starRingEnd ℂ) (ωM M ^ k) = ωM M ^ (-k) := by
  have h : (starRingEnd ℂ) (ωM M ^ k) = ((starRingEnd ℂ) (ωM M)) ^ k :=
    map_zpow₀ (starRingEnd ℂ) (ωM M) k
  rw [h, conj_ωM hM, inv_zpow, ← zpow_neg]

/-- Orthogonality: `∑_{j<M} ω^{jd} = M` if `M ∣ d`, else `0`. -/
theorem sum_ωM_pow {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ j : Fin M, ωM M ^ ((j.val : ℤ) * d)
      = if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hrewrite : ∀ j : Fin M,
      ωM M ^ ((j.val : ℤ) * d) = (ωM M ^ d) ^ (j.val : ℤ) := by
    intro j
    rw [← zpow_mul, mul_comm]
  rw [sum_congr rfl (fun j _ => hrewrite j)]
  by_cases hd : (M : ℤ) ∣ d
  · rw [if_pos hd]
    have hωd : ωM M ^ d = 1 :=
      ((isPrimitiveRoot_ωM hM).zpow_eq_one_iff_dvd d).mpr hd
    simp [hωd]
  · rw [if_neg hd]
    have hωd : ωM M ^ d ≠ 1 := by
      intro h1
      exact hd (((isPrimitiveRoot_ωM hM).zpow_eq_one_iff_dvd d).mp h1)
    have hgeom : ∑ j : Fin M, (ωM M ^ d) ^ j.val
        = ((ωM M ^ d) ^ M - 1) / (ωM M ^ d - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (ωM M ^ d) ^ i) M]
      exact geom_sum_eq hωd M
    have hpow : (ωM M ^ d) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, ωM_zpow_M hM,
        one_zpow]
    have hcast : ∀ j : Fin M, (ωM M ^ d) ^ (j.val : ℤ)
        = (ωM M ^ d) ^ j.val :=
      fun j => by rw [zpow_natCast]
    rw [sum_congr rfl (fun j _ => hcast j), hgeom, hpow]
    simp

/-- Fourier transform of a set `A` of residues mod `M`:
`F_A(j) = ∑_{a∈A} ω_M^{ja}`.  In think106, `A = {R_p mod 2^(t+9)}`,
`|A| = W` by injectivity. -/
noncomputable def F {M : ℕ} (A : Finset (Fin M)) (j : Fin M) : ℂ :=
  ∑ a ∈ A, ωM M ^ ((j.val : ℤ) * (a.val : ℤ))

/-- Expansion of `‖F_A(j)‖²` as a double sum over pairs. -/
theorem norm_sq_F_expand {M : ℕ} (hM : 0 < M) (A : Finset (Fin M))
    (j : Fin M) :
    ((‖F A j‖ ^ 2 : ℝ) : ℂ)
      = ∑ a ∈ A, ∑ b ∈ A,
          ωM M ^ ((j.val : ℤ) * ((a.val : ℤ) - (b.val : ℤ))) := by
  have hnorm : ((‖F A j‖ ^ 2 : ℝ) : ℂ)
      = F A j * (starRingEnd ℂ) (F A j) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  unfold F
  rw [map_sum, Finset.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [conj_ωM_zpow hM]
  have hωne := ωM_ne_zero hM
  rw [← zpow_add₀ hωne]
  congr 1
  ring

/-- **Parseval for a set of residues** (think106 §3):
`∑_j ‖F_A(j)‖² = M·|A|` exactly.  The average of `‖F_A(j)‖²/|A|²`
over the full period is `1/|A|`: absolute Fourier decay summable
over the full period is impossible (see `absolute_obstruction`). -/
theorem parseval_set {M : ℕ} (hM : 0 < M) (A : Finset (Fin M)) :
    ∑ j : Fin M, ‖F A j‖ ^ 2 = (M : ℝ) * (A.card : ℝ) := by
  have hcomplex : ((∑ j : Fin M, ‖F A j‖ ^ 2 : ℝ) : ℂ)
      = (((M : ℝ) * (A.card : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_sq_F_expand hM]
    rw [sum_comm]
    have hswap : (∑ a ∈ A, ∑ j : Fin M, ∑ b ∈ A,
          ωM M ^ ((j.val : ℤ) * ((a.val : ℤ) - (b.val : ℤ))))
        = ∑ a ∈ A, ∑ b ∈ A, ∑ j : Fin M,
            ωM M ^ ((j.val : ℤ) * ((a.val : ℤ) - (b.val : ℤ))) := by
      refine sum_congr rfl fun a _ => sum_comm
    rw [hswap]
    simp_rw [sum_ωM_pow hM]
    have hdiag : ∀ a b : Fin M,
        (if (M : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) then (M : ℂ) else 0)
        = if a = b then (M : ℂ) else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simp
      · have hndvd : ¬ (M : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) := by
          intro hdvd
          apply hab
          have hcast : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod M) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd _ M]
            exact hdvd
          push_cast at hcast
          have hEq : (a.val : ZMod M) = (b.val : ZMod M) :=
            sub_eq_zero.mp hcast
          have hmodeq : a.val ≡ b.val [MOD M] :=
            (ZMod.natCast_eq_natCast_iff a.val b.val M).mp hEq
          exact Fin.ext (hmodeq.eq_of_lt_of_lt a.isLt b.isLt)
        simp [hab, hndvd]
    simp_rw [hdiag]
    have hcollapse : ∀ a ∈ A,
        (∑ b ∈ A, if a = b then (M : ℂ) else 0) = (M : ℂ) := by
      intro a ha
      rw [sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hcon
        exact absurd ha hcon
    rw [sum_congr rfl hcollapse]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  exact_mod_cast hcomplex

/-- Trivial pointwise bound `‖F_A(j)‖ ≤ |A|` (injectivity bound). -/
theorem norm_F_le_card {M : ℕ} (hM : 0 < M) (A : Finset (Fin M))
    (j : Fin M) : ‖F A j‖ ≤ (A.card : ℝ) := by
  unfold F
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ a ∈ A, ‖ωM M ^ ((j.val : ℤ) * (a.val : ℤ))‖
      ≤ ∑ _a ∈ A, (1 : ℝ) := by
        refine sum_le_sum fun a _ => ?_
        rw [norm_zpow, norm_ωM hM]
        simp
    _ = (A.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Absolute contribution of any frequency set `J`:
`∑_{j∈J} ‖F_A(j)‖² ≤ |J|·|A|²`.  Low frequencies `|j| ≤ J` are
affordable absolutely; the high-frequency phase sum is the content
(think106 §3). -/
theorem sum_norm_sq_le {M : ℕ} (hM : 0 < M) (A : Finset (Fin M))
    (J : Finset (Fin M)) :
    ∑ j ∈ J, ‖F A j‖ ^ 2 ≤ (J.card : ℝ) * (A.card : ℝ) ^ 2 := by
  calc ∑ j ∈ J, ‖F A j‖ ^ 2
      ≤ ∑ _j ∈ J, (A.card : ℝ) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        have h := norm_F_le_card hM A j
        have hnn : (0 : ℝ) ≤ ‖F A j‖ := norm_nonneg _
        nlinarith [sq_nonneg ((A.card : ℝ) - ‖F A j‖)]
    _ = (J.card : ℝ) * (A.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## 2. The absolute-value obstruction -/

/-- **Parseval obstruction** (think106 §3).  If an absolute-value bound
`‖F_A(j)‖ ≤ Φ_j·|A|` holds at every frequency with `∑_j Φ_j² ≤ S`,
then `M ≤ |A|·S`.  In think106, `M = 2^(t+9)`, `|A| = W ≤ λ^t`,
`S = exp(0.03t)`, and `M/|A| ≥ 512·exp(0.034688t) > S` for large `t`,
so no such `Φ` exists: alpha Fourier decay must revive at high
frequencies, and the allowable loss is exactly phase cancellation
at the specific shift, not absolute decay. -/
theorem absolute_obstruction {M : ℕ} (hM : 0 < M) {A : Finset (Fin M)}
    (hA : 0 < A.card) {Φ : Fin M → ℝ} {S : ℝ}
    (hΦ : ∀ j, ‖F A j‖ ≤ Φ j * (A.card : ℝ))
    (hS : ∑ j, (Φ j) ^ 2 ≤ S) :
    (M : ℝ) ≤ (A.card : ℝ) * S := by
  have hparse := parseval_set hM A
  have hle : ∑ j, ‖F A j‖ ^ 2
      ≤ (∑ j, (Φ j) ^ 2) * (A.card : ℝ) ^ 2 := by
    rw [Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    have h := hΦ j
    have hnn : (0 : ℝ) ≤ ‖F A j‖ := norm_nonneg _
    have hcard : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    nlinarith [mul_le_mul h h hnn (le_trans hnn h)]
  rw [hparse] at hle
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
  have hS' : (∑ j, (Φ j) ^ 2) * (A.card : ℝ) ^ 2
      ≤ S * (A.card : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hS (sq_nonneg _)
  have key : (M : ℝ) * (A.card : ℝ) ≤ S * (A.card : ℝ) ^ 2 :=
    le_trans hle hS'
  have hkey : (M : ℝ) * (A.card : ℝ)
      ≤ (S * (A.card : ℝ)) * (A.card : ℝ) := by
    calc (M : ℝ) * (A.card : ℝ) ≤ S * (A.card : ℝ) ^ 2 := key
      _ = (S * (A.card : ℝ)) * (A.card : ℝ) := by ring
  have hle2 := le_of_mul_le_mul_right hkey hcard_pos
  linarith [hle2]

/-- Contrapositive form: if `|A|·S < M`, there is no absolute-value
bound `‖F_A(j)‖ ≤ Φ_j·|A|` with `∑ Φ_j² ≤ S`.  Do not seek summable
alpha Fourier decay over the full period (think106 §6 guard). -/
theorem no_absolute_bound {M : ℕ} (hM : 0 < M) {A : Finset (Fin M)}
    (hA : 0 < A.card) {S : ℝ} (hMS : (A.card : ℝ) * S < (M : ℝ)) :
    ¬ ∃ Φ : Fin M → ℝ,
      (∀ j, ‖F A j‖ ≤ Φ j * (A.card : ℝ)) ∧ ∑ j, (Φ j) ^ 2 ≤ S := by
  rintro ⟨Φ, hΦ, hS⟩
  have h := absolute_obstruction hM hA hΦ hS
  linarith

/-! ## 3. Shift counts: Fourier formula and averaging -/

/-- Shift count `N_c = #{(a,b) ∈ A×A : a - b = c}` in `ZMod M`.
In think106 (`k = 0`), `N_c` with `c = 3^o τ` is the deep count
`N_deep`: `512 ∣ E` iff `R_q - R_p ≡ 3^o τ (mod 2^(t+9))` up to sign
convention. -/
def Nc {M : ℕ} (A : Finset (Fin M)) (c : ZMod M) : ℕ :=
  ((A ×ˢ A).filter
    (fun p => (p.1.val : ZMod M) - (p.2.val : ZMod M) = c)).card

/-- **Shift-averaging identity** (think106 §3): `∑_c N_c = |A|²`
(each pair contributes to exactly one shift), so the average over
shifts is exactly `|A|²/M`.  Averaging over shifts is free; the
assembly needs the given `τ` at all large block starts. -/
theorem sum_Nc {M : ℕ} [NeZero M] (A : Finset (Fin M)) :
    ∑ c : ZMod M, Nc A c = A.card ^ 2 := by
  unfold Nc
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin M × Fin M =>
      (p.1.val : ZMod M) - (p.2.val : ZMod M))
    (fun p _ => Finset.mem_univ _)]
  rw [Finset.card_product, sq]

/-- Average shift count is exactly `|A|²/M` (real form). -/
theorem average_Nc {M : ℕ} [NeZero M] (hM : 0 < M) (A : Finset (Fin M)) :
    (∑ c : ZMod M, (Nc A c : ℝ)) / (M : ℝ)
      = (A.card : ℝ) ^ 2 / (M : ℝ) := by
  congr 1
  have h := sum_Nc A
  have hcast : ((∑ c : ZMod M, Nc A c : ℕ) : ℝ)
      = ((A.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sum] at hcast
  rw [hcast]
  push_cast
  ring

/-- **Markov bound on bad shifts** (think106 §3): the number of shifts
with `N_c > T` is at most `|A|²/T`.  With `T = S·|A|²/M`, the
proportion of `τ` with loss `> S` is at most `1/S`
(e.g. `S = exp(0.03t)` gives proportion `≤ exp(-0.03t)`). -/
theorem bad_shifts_mul_le {M : ℕ} [NeZero M] (A : Finset (Fin M)) {T : ℝ}
    (hT : 0 < T) :
    ((Finset.univ.filter (fun c : ZMod M => T < (Nc A c : ℝ))).card : ℝ)
        * T
      ≤ (A.card : ℝ) ^ 2 := by
  have hsum : ∑ c : ZMod M, (Nc A c : ℝ) = (A.card : ℝ) ^ 2 := by
    have h := sum_Nc A
    have hcast : ((∑ c : ZMod M, Nc A c : ℕ) : ℝ)
        = ((A.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sum] at hcast
    rw [hcast]
    push_cast
    ring
  calc ((Finset.univ.filter
          (fun c : ZMod M => T < (Nc A c : ℝ))).card : ℝ) * T
      = ∑ _c ∈ Finset.univ.filter
            (fun c : ZMod M => T < (Nc A c : ℝ)), T := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ Finset.univ.filter
            (fun c : ZMod M => T < (Nc A c : ℝ)), (Nc A c : ℝ) := by
        refine sum_le_sum fun c hc => ?_
        have := (Finset.mem_filter.mp hc).2
        linarith
    _ ≤ ∑ c : ZMod M, (Nc A c : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun c _ _ => by positivity)
    _ = (A.card : ℝ) ^ 2 := hsum

/-- **Fourier formula for the shift count** (think106 §3):
`N_c = M⁻¹ ∑_j ‖F_A(j)‖² ω^{-jc}` as a complex identity, where `c` is
represented by `c.val`.  The target loss bound is exactly a
phase-cancellation saving in this sum over its Parseval absolute
bound `|A|`; no absolute-value estimate can supply it
(`absolute_obstruction`). -/
theorem Nc_fourier {M : ℕ} (hM : 0 < M) (A : Finset (Fin M))
    (c : ZMod M) :
    ((Nc A c : ℕ) : ℂ)
      = (M : ℂ)⁻¹ * ∑ j : Fin M,
          ((‖F A j‖ ^ 2 : ℝ) : ℂ)
            * ωM M ^ (-((j.val : ℤ) * (c.val : ℤ))) := by
  haveI : NeZero M := ⟨by omega⟩
  have hωne := ωM_ne_zero hM
  have hexpand : ∀ j : Fin M,
      ((‖F A j‖ ^ 2 : ℝ) : ℂ)
          * ωM M ^ (-((j.val : ℤ) * (c.val : ℤ)))
        = ∑ a ∈ A, ∑ b ∈ A,
            ωM M ^ ((j.val : ℤ)
              * ((a.val : ℤ) - (b.val : ℤ) - (c.val : ℤ))) := by
    intro j
    rw [norm_sq_F_expand hM, Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [← zpow_add₀ hωne]
    congr 1
    ring
  rw [sum_congr rfl (fun j _ => hexpand j), sum_comm]
  have hswap : (∑ a ∈ A, ∑ j : Fin M, ∑ b ∈ A,
        ωM M ^ ((j.val : ℤ)
          * ((a.val : ℤ) - (b.val : ℤ) - (c.val : ℤ))))
      = ∑ a ∈ A, ∑ b ∈ A, ∑ j : Fin M,
          ωM M ^ ((j.val : ℤ)
            * ((a.val : ℤ) - (b.val : ℤ) - (c.val : ℤ))) := by
    refine sum_congr rfl fun a _ => sum_comm
  rw [hswap]
  simp_rw [sum_ωM_pow hM]
  -- The divisibility condition is exactly `a - b = c` in `ZMod M`.
  have hcond : ∀ a b : Fin M,
      ((M : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) - (c.val : ℤ))
        ↔ (a.val : ZMod M) - (b.val : ZMod M) = c := by
    intro a b
    have hcval : ((c.val : ℕ) : ZMod M) = c := ZMod.natCast_zmod_val c
    constructor
    · intro hdvd
      have hcast : (((a.val : ℤ) - (b.val : ℤ) - (c.val : ℤ) : ℤ) : ZMod M)
          = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd _ M]
        exact hdvd
      push_cast at hcast
      simp only [Int.cast_natCast, hcval] at hcast
      exact sub_eq_zero.mp hcast
    · intro hEq
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ M]
      push_cast
      simp only [Int.cast_natCast, hcval]
      have h : (a.val : ZMod M) = c + (b.val : ZMod M) :=
        eq_add_of_sub_eq hEq
      rw [h]
      ring
  have hterm : ∀ a b : Fin M,
      (if (M : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) - (c.val : ℤ)
        then (M : ℂ) else 0)
      = if (a.val : ZMod M) - (b.val : ZMod M) = c
        then (M : ℂ) else 0 := by
    intro a b
    by_cases h : (a.val : ZMod M) - (b.val : ZMod M) = c
    · rw [if_pos ((hcond a b).mpr h), if_pos h]
    · rw [if_neg (fun hd => h ((hcond a b).mp hd)), if_neg h]
  simp_rw [hterm]
  have hcount : (∑ a ∈ A, ∑ b ∈ A,
        if (a.val : ZMod M) - (b.val : ZMod M) = c
        then (M : ℂ) else 0)
      = (M : ℂ) * ((Nc A c : ℕ) : ℂ) := by
    unfold Nc
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_product]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : (a.val : ZMod M) - (b.val : ZMod M) = c <;> simp [h]
  rw [hcount, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hM.ne' : (M : ℂ) ≠ 0), one_mul]

/-! ## 4. Uniform-τ counterexample -/

/-- At shift `0` only diagonal pairs contribute: `N_0 = |A|`. -/
theorem Nc_zero {M : ℕ} (hM : 0 < M) (A : Finset (Fin M)) :
    Nc A 0 = A.card := by
  unfold Nc
  have hfilter : (A ×ˢ A).filter
        (fun p => (p.1.val : ZMod M) - (p.2.val : ZMod M) = 0)
      = A.image (fun a => (a, a)) := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hEq⟩
      have hab : a = b := by
        have hcast : (a.val : ZMod M) = (b.val : ZMod M) :=
          sub_eq_zero.mp hEq
        have hmodeq : a.val ≡ b.val [MOD M] :=
          (ZMod.natCast_eq_natCast_iff a.val b.val M).mp hcast
        exact Fin.ext (hmodeq.eq_of_lt_of_lt a.isLt b.isLt)
      exact ⟨a, ha, rfl, hab⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨hx, hx⟩, by simp⟩
  rw [hfilter, Finset.card_image_of_injOn]
  intro a _ b _ hab
  exact (Prod.mk.injEq a a b b).mp hab |>.1

/-- The resonant shift vanishes: for `M = 2^(t+9)`, `τ = 2^(t+9)`,
`3^o·τ ≡ 0 (mod M)` (think106 §2). -/
theorem resonant_shift_eq_zero (t o : ℕ) :
    ((3 ^ o * 2 ^ (t + 9) : ℕ) : ZMod (2 ^ (t + 9))) = 0 := by
  rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]

/-- **Uniform-τ counterexample, counting core** (think106 §2).  If
`R : ι → Fin M` is injective (word residues mod `M = 2^(t+9)`,
`W = |ι|`) and the shift is resonant (`c = 0`, e.g.
`c = 3^o·2^(t+9)` by `resonant_shift_eq_zero`), then the deep count
is exactly `W` — the diagonal pairs, which have `E = 3^o·512 ≠ 0`
and are counted. -/
theorem deep_count_resonant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (hM : 0 < M) {R : ι → Fin M} (hR : Function.Injective R) :
    Nc (Finset.univ.image R) 0 = Fintype.card ι := by
  rw [Nc_zero hM, Finset.card_image_of_injective _ hR,
    Finset.card_univ]

/-- **Uniform-τ counterexample, loss form** (think106 §2).  A deep
count of exactly `W` exceeds the equidistribution target
`S·W²/M` whenever `M > S·W` (think106: `S = exp(0.03t)·poly(t)`,
`W ≤ λ^t`, `M = 2^(t+9)`, ratio `≥ 512·exp(0.004688t)/poly(t) → ∞`;
the `W ≤ λ^t` input and the `poly(t)` comparison are hypothesis-side,
not proved here).  Hence no bound uniform in `τ` with `τ`-independent
`poly` exists; carry `C(τ)`, a burn-in `T(τ)`, or Ψ-weighting. -/
theorem resonant_exceeds_target {M : ℕ} (hM : 0 < M) {W S : ℝ}
    (hW : 0 < W) (hMS : S * W < (M : ℝ)) :
    S * W ^ 2 / (M : ℝ) < W := by
  rw [div_lt_iff₀ (by exact_mod_cast hM : (0 : ℝ) < (M : ℝ))]
  nlinarith [mul_lt_mul_of_pos_right hMS hW]

/-! ## 5. Φ periodicity (twisted route) -/

/-- Twisted Fourier value at integer frequency `j`:
`Φ_j = ∑_e p_e ω_{512}^{je}`, where `p` is the distribution of
`E mod 512` under the Psi-weighted pair measure and
`S_t(j/512) = Φ_j` (think106 §4). -/
noncomputable def PhiInt (p : Fin 512 → ℝ) (j : ℤ) : ℂ :=
  ∑ e, (p e : ℂ) * ωM 512 ^ (j * (e.val : ℤ))

/-- **Φ is 512-periodic in `j`** (think106 §4): `S_t(j/512)` depends
only on `E mod 512`.  "`Φ_j` decay as `j → ∞`" is impossible unless
`Φ = 0`; the correct target is a uniform bound on a `ĝ`-weighted
average of `Φ_j` over `j mod 512`. -/
theorem PhiInt_periodic (p : Fin 512 → ℝ) (j : ℤ) :
    PhiInt p (j + 512) = PhiInt p j := by
  unfold PhiInt
  refine sum_congr rfl fun e _ => ?_
  have hωne := ωM_ne_zero (by norm_num : (0 : ℕ) < 512)
  have hexp : (j + 512) * (e.val : ℤ)
      = j * (e.val : ℤ) + ((512 : ℕ) : ℤ) * (e.val : ℤ) := by
    push_cast
    ring
  rw [hexp, zpow_add₀ hωne]
  have hper : ωM 512 ^ (((512 : ℕ) : ℤ) * (e.val : ℤ)) = 1 := by
    rw [zpow_mul, ωM_zpow_M (by norm_num : (0 : ℕ) < 512), one_zpow]
  rw [hper, mul_one]

/-- `Φ_0 = 1` for a distribution `p`. -/
theorem PhiInt_zero {p : Fin 512 → ℝ} (hp : ∑ e, p e = 1) :
    PhiInt p 0 = 1 := by
  unfold PhiInt
  simp only [zero_mul, zpow_zero, mul_one]
  rw [← Complex.ofReal_sum, hp, Complex.ofReal_one]

/-- `Φ_{512k} = 1` for every `k`: the value `1` recurs at arbitrarily
large frequencies. -/
theorem PhiInt_at_multiple {p : Fin 512 → ℝ} (hp : ∑ e, p e = 1)
    (k : ℕ) : PhiInt p (512 * (k : ℤ)) = 1 := by
  induction k with
  | zero => simpa using PhiInt_zero hp
  | succ k ih =>
    have hstep : (512 : ℤ) * ((k + 1 : ℕ) : ℤ)
        = 512 * (k : ℤ) + 512 := by push_cast; ring
    rw [hstep, PhiInt_periodic]
    exact ih

/-- **No decay in `j`** (think106 §4 guard): `‖Φ_j‖` is not eventually
`≤ 1/2`, since `Φ_{512k} = 1`.  Any twisted-route proof must bound a
finite-modulus average, not a tail in `j`. -/
theorem PhiInt_not_eventually_small {p : Fin 512 → ℝ}
    (hp : ∑ e, p e = 1) :
    ¬ ∃ J : ℤ, ∀ j : ℤ, J ≤ j → ‖PhiInt p j‖ ≤ 1 / 2 := by
  rintro ⟨J, hJ⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (J : ℝ)
  have hle : J ≤ 512 * (k : ℤ) := by
    have hkJ : J < (k : ℤ) := by exact_mod_cast hk
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    linarith
  have h := hJ _ hle
  rw [PhiInt_at_multiple hp k] at h
  simp at h
  norm_num at h

#print axioms CollatzConjecture.ParsevalObstruction.parseval_set
#print axioms CollatzConjecture.ParsevalObstruction.absolute_obstruction
#print axioms CollatzConjecture.ParsevalObstruction.Nc_fourier
#print axioms CollatzConjecture.ParsevalObstruction.sum_Nc
#print axioms CollatzConjecture.ParsevalObstruction.deep_count_resonant
#print axioms CollatzConjecture.ParsevalObstruction.PhiInt_periodic
#print axioms CollatzConjecture.ParsevalObstruction.PhiInt_not_eventually_small

end CollatzConjecture.ParsevalObstruction
