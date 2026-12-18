import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The 3/7 ratio formula for L2 increments

Part lean-89828012c0e1, formalizing n-938978d7a0 (Theorems 2 and 3) with `p = 1/4`, `q = 3/4`.

* Abstract layer, for any permutation `τ` of a finite set and any `f`:
  `energy_Aop` gives `‖A f‖^2 = (1/7) R(0) + (2/7) ∑_(h ≥ 1) q^h Re R(h)` for the averaging operator
  `(A f)(m) = ∑_g p q^g f(τ^(g+1) m)`; `abs_re_corr_le` gives `|Re R(h)| ≤ R(0)`;
  `energy_le_Aop` gives `‖f‖^2 ≤ 49 ‖A f‖^2`; `poisson_kernel` is the eigenvalue identity
  `|p z / (1 - q z)|^2 = (1/7)(1 + 2 ∑_(h ≥ 1) q^h Re z^h)` on `|z| = 1`; `ratio_tendsto` is the
  dominated-convergence step of Theorem 3.
* Concrete layer: the phases `F` on residues modulo `3^(s+1)` (`τ` = multiplication by `2⁻¹` on units),
  the lift factor `3` (`sum_redU`), `E_succ_formula` / `E_ratio` (Theorem 2, autocorrelation form,
  unconditional since `E_pos`), the Bernoulli phase `Psi` with `IBern_eq : I^Bern = E / 3` and
  `IBern_shift` (independence of `t`), `corr_odd` (`C_h = 0` for odd `h`), and
  `IBern_ratio_tendsto` (Theorem 3: increment ratios tend to `3/7` if every fixed even-shift
  normalized autocorrelation tends to `0`).

Not formalized: Theorem 1 (the finite-`t` limit `I_k(t, o) → I_k^Bern` as `t → ∞`, `o/t → p`), the
identification of `Psi` (written by first-gap conditioning) with the expectation over i.i.d. gaps, the
Fourier-mass form of Theorem 2, and the hypothesis of Theorem 3 itself (autocorrelation decay), which
remains open.
-/

namespace CollatzConjecture.L2IncrementRatio

open Finset Complex Filter Topology

/-! ## The abstract ratio identity -/

section Abstract

variable {M : Type*} [Fintype M]

/-- `w = ∑_h q^h f ∘ τ^h` with `q = 3/4`. -/
noncomputable def wSum (τ : Equiv.Perm M) (f : M → ℂ) (m : M) : ℂ :=
  ∑' h : ℕ, (((3 / 4 : ℝ) ^ h : ℝ) : ℂ) * f ((τ ^ h) m)

/-- The averaging operator `(A f)(m) = ∑_g p q^g f(τ^(g+1) m)`, `p = 1/4`, `q = 3/4`. -/
noncomputable def Aop (τ : Equiv.Perm M) (f : M → ℂ) (m : M) : ℂ :=
  ∑' g : ℕ, (((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ g : ℝ) : ℂ) * f ((τ ^ (g + 1)) m)

/-- Autocorrelation `R(h) = ∑_m conj (f m) f (τ^h m)`. -/
noncomputable def corr (τ : Equiv.Perm M) (f : M → ℂ) (h : ℕ) : ℂ :=
  ∑ m, (starRingEnd ℂ) (f m) * f ((τ ^ h) m)

/-- The energy `∑_m |f m|^2`. -/
noncomputable def energy (f : M → ℂ) : ℝ := ∑ m, normSq (f m)

theorem norm_le_sum (f : M → ℂ) (x : M) : ‖f x‖ ≤ ∑ m, ‖f m‖ :=
  single_le_sum (f := fun m => ‖f m‖) (fun _ _ => norm_nonneg _) (mem_univ x)

theorem summable_wSum_term (τ : Equiv.Perm M) (f : M → ℂ) (m : M) :
    Summable (fun h : ℕ => (((3 / 4 : ℝ) ^ h : ℝ) : ℂ) * f ((τ ^ h) m)) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_right
      (∑ x, ‖f x‖))
  intro h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_le_sum f _) (by positivity)

theorem wSum_shift (τ : Equiv.Perm M) (f : M → ℂ) (m : M) :
    wSum τ f m = f m + ((3 / 4 : ℝ) : ℂ) * wSum τ f (τ m) := by
  unfold wSum
  rw [(summable_wSum_term τ f m).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · congr 1
    ext h
    simp only [pow_succ, Equiv.Perm.mul_apply]
    push_cast
    ring

omit [Fintype M] in
theorem Aop_eq (τ : Equiv.Perm M) (f : M → ℂ) (m : M) :
    Aop τ f m = ((1 / 4 : ℝ) : ℂ) * wSum τ f (τ m) := by
  unfold Aop wSum
  rw [← tsum_mul_left]
  congr 1
  ext g
  simp only [pow_succ, Equiv.Perm.mul_apply]
  push_cast
  ring

theorem re_conj_mul_le (a b : ℂ) :
    ((starRingEnd ℂ) a * b).re ≤ 1 / 2 * (normSq a + normSq b) := by
  have h := normSq_nonneg (a - b)
  rw [normSq_sub] at h
  have e : ((starRingEnd ℂ) a * b).re = (a * (starRingEnd ℂ) b).re := by
    simp [Complex.mul_re]
  linarith

theorem neg_le_re_conj_mul (a b : ℂ) :
    -(1 / 2 * (normSq a + normSq b)) ≤ ((starRingEnd ℂ) a * b).re := by
  have h := normSq_nonneg (a + b)
  rw [normSq_add] at h
  have e : ((starRingEnd ℂ) a * b).re = (a * (starRingEnd ℂ) b).re := by
    simp [Complex.mul_re]
  linarith

theorem energy_comp (τ : Equiv.Perm M) (f : M → ℂ) : energy (fun m => f (τ m)) = energy f :=
  Equiv.sum_comp τ (fun m => normSq (f m))

/-- `|Re R(h)| ≤ R(0)`. -/
theorem abs_re_corr_le (τ : Equiv.Perm M) (f : M → ℂ) (h : ℕ) :
    |(corr τ f h).re| ≤ energy f := by
  have hc : ∑ m, normSq (f ((τ ^ h) m)) = ∑ m, normSq (f m) :=
    Equiv.sum_comp (τ ^ h) (fun m => normSq (f m))
  unfold corr energy
  rw [re_sum, abs_le]
  constructor
  · calc -∑ m, normSq (f m)
        = ∑ m, -(1 / 2 * (normSq (f m) + normSq (f ((τ ^ h) m)))) := by
          rw [sum_neg_distrib, ← mul_sum, sum_add_distrib, hc]
          ring
      _ ≤ _ := sum_le_sum fun m _ => neg_le_re_conj_mul _ _
  · calc ∑ m, ((starRingEnd ℂ) (f m) * f ((τ ^ h) m)).re
        ≤ ∑ m, 1 / 2 * (normSq (f m) + normSq (f ((τ ^ h) m))) :=
          sum_le_sum fun m _ => re_conj_mul_le _ _
      _ = ∑ m, normSq (f m) := by
          rw [← mul_sum, sum_add_distrib, hc]
          ring

theorem corr_zero_re (τ : Equiv.Perm M) (f : M → ℂ) : (corr τ f 0).re = energy f := by
  unfold corr energy
  rw [re_sum]
  apply sum_congr rfl
  intro m _
  simp [Complex.mul_re, normSq_apply]

theorem summable_corr_re (τ : Equiv.Perm M) (f : M → ℂ) :
    Summable (fun h : ℕ => (3 / 4 : ℝ) ^ h * (corr τ f h).re) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_right
      (energy f))
  intro h
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_re_corr_le τ f h) (by positivity)

/-- `Re ⟨f, w⟩ = ∑_h q^h Re R(h)`. -/
theorem re_inner_wSum (τ : Equiv.Perm M) (f : M → ℂ) :
    (∑ m, (starRingEnd ℂ) (f m) * wSum τ f m).re =
      ∑' h : ℕ, (3 / 4 : ℝ) ^ h * (corr τ f h).re := by
  have hs : ∀ m, Summable (fun h : ℕ =>
      (starRingEnd ℂ) (f m) * ((((3 / 4 : ℝ) ^ h : ℝ) : ℂ) * f ((τ ^ h) m))) :=
    fun m => (summable_wSum_term τ f m).mul_left _
  have h1 : ∑ m, (starRingEnd ℂ) (f m) * wSum τ f m =
      ∑' h : ℕ, (((3 / 4 : ℝ) ^ h : ℝ) : ℂ) * corr τ f h := by
    unfold wSum corr
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun m _ => hs m)]
    congr 1
    ext h
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    ring
  have hsum : Summable (fun h : ℕ => (((3 / 4 : ℝ) ^ h : ℝ) : ℂ) * corr τ f h) := by
    have := summable_sum (s := univ) (fun m _ => hs m)
    refine this.congr fun h => ?_
    unfold corr
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    ring
  rw [h1, re_tsum hsum]
  congr 1
  ext h
  rw [re_ofReal_mul]

/-- **Abstract ratio identity.**
`∑_m |A f(m)|^2 = (1/7) R(0) + (2/7) ∑_{h ≥ 1} q^h Re R(h)`, where `p^2 / (1 - q^2) = 1/7`. -/
theorem energy_Aop (τ : Equiv.Perm M) (f : M → ℂ) :
    energy (Aop τ f) = 1 / 7 * energy f +
      2 / 7 * ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) * (corr τ f (h + 1)).re := by
  set W := wSum τ f with hW
  set q : ℝ := 3 / 4 with hq
  -- pointwise identities from `f = W - q W ∘ τ`
  have hf : ∀ m, f m = W m - (q : ℂ) * W (τ m) := fun m => by
    rw [hW, wSum_shift τ f m]
    ring
  have P1 : ∀ m, normSq (f m) =
      normSq (W m) + q ^ 2 * normSq (W (τ m)) - 2 * q * (W m * (starRingEnd ℂ) (W (τ m))).re := by
    intro m
    rw [hf m, normSq_sub, normSq_mul, normSq_ofReal]
    simp only [map_mul, conj_ofReal]
    rw [show W m * ((q : ℂ) * (starRingEnd ℂ) (W (τ m))) =
      (q : ℂ) * (W m * (starRingEnd ℂ) (W (τ m))) by ring, re_ofReal_mul]
    ring
  have P2 : ∀ m, ((starRingEnd ℂ) (f m) * W m).re =
      normSq (W m) - q * (W m * (starRingEnd ℂ) (W (τ m))).re := by
    intro m
    rw [hf m]
    simp only [map_sub, map_mul, conj_ofReal, sub_mul, sub_re]
    rw [show (q : ℂ) * (starRingEnd ℂ) (W (τ m)) * W m =
      (q : ℂ) * (W m * (starRingEnd ℂ) (W (τ m))) by ring, re_ofReal_mul]
    simp [Complex.mul_re, normSq_apply]
  have S1 : energy f = energy W + q ^ 2 * energy (fun m => W (τ m)) -
      2 * q * ∑ m, (W m * (starRingEnd ℂ) (W (τ m))).re := by
    unfold energy
    rw [sum_congr rfl (fun m _ => P1 m), sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have S2 : (∑ m, (starRingEnd ℂ) (f m) * W m).re =
      energy W - q * ∑ m, (W m * (starRingEnd ℂ) (W (τ m))).re := by
    rw [re_sum, sum_congr rfl (fun m _ => P2 m), sum_sub_distrib, ← mul_sum]
    rfl
  have S3 := energy_comp τ W
  have S4 := re_inner_wSum τ f
  rw [← hW] at S4
  have S5 : ∑' h : ℕ, q ^ h * (corr τ f h).re =
      energy f + ∑' h : ℕ, q ^ (h + 1) * (corr τ f (h + 1)).re := by
    rw [(summable_corr_re τ f).tsum_eq_zero_add, pow_zero, one_mul, corr_zero_re]
  have hA : energy (Aop τ f) = 1 / 16 * energy W := by
    have : energy (Aop τ f) = 1 / 16 * energy (fun m => W (τ m)) := by
      unfold energy
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      rw [Aop_eq, normSq_mul, normSq_ofReal]
      ring
    rw [this, S3]
  rw [hA]
  rw [S3] at S1
  rw [S4, S5] at S2
  simp only [hq] at S1 S2 ⊢
  linarith

theorem neg_le_re_mul_conj (a b : ℂ) :
    -(1 / 2 * (normSq a + normSq b)) ≤ (a * (starRingEnd ℂ) b).re := by
  have h := normSq_nonneg (a + b)
  rw [normSq_add] at h
  linarith

theorem normSq_sub_le (a b : ℂ) (q : ℝ) (hq : 0 ≤ q) :
    normSq (a - (q : ℂ) * b) ≤ (1 + q) * (normSq a + q * normSq b) := by
  rw [normSq_sub, normSq_mul, normSq_ofReal]
  simp only [map_mul, conj_ofReal]
  rw [show a * ((q : ℂ) * (starRingEnd ℂ) b) = (q : ℂ) * (a * (starRingEnd ℂ) b) by ring,
    re_ofReal_mul]
  have h := mul_le_mul_of_nonneg_left (neg_le_re_mul_conj a b) hq
  nlinarith

theorem energy_Aop_wSum (τ : Equiv.Perm M) (f : M → ℂ) :
    energy (Aop τ f) = 1 / 16 * energy (wSum τ f) := by
  have : energy (Aop τ f) = 1 / 16 * energy (fun m => wSum τ f (τ m)) := by
    unfold energy
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    rw [Aop_eq, normSq_mul, normSq_ofReal]
    ring
  rw [this, energy_comp]

/-- **Lower bound.** `‖f‖^2 ≤ 49 ‖A f‖^2`: the averaging operator loses at most a factor `49`
(`|λ(ζ)|^2 ≥ 1/49` at `ζ = -1`). -/
theorem energy_le_Aop (τ : Equiv.Perm M) (f : M → ℂ) : energy f ≤ 49 * energy (Aop τ f) := by
  set W := wSum τ f with hW
  have hf : ∀ m, f m = W m - ((3 / 4 : ℝ) : ℂ) * W (τ m) := fun m => by
    rw [hW, wSum_shift τ f m]
    ring
  have S : energy f ≤ ∑ m, (1 + 3 / 4) * (normSq (W m) + 3 / 4 * normSq (W (τ m))) := by
    unfold energy
    refine sum_le_sum fun m _ => ?_
    rw [hf m]
    exact normSq_sub_le _ _ _ (by norm_num)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at S
  have S3 := energy_comp τ W
  unfold energy at S3
  rw [S3] at S
  rw [energy_Aop_wSum, ← hW]
  unfold energy at S ⊢
  linarith

/-- Normalized form: with `C_h = R(h) / R(0)`,
`‖A f‖^2 / ‖f‖^2 = (1/7) (1 + 2 ∑_{h ≥ 1} q^h Re C_h)`. -/
theorem energy_Aop_ratio (τ : Equiv.Perm M) (f : M → ℂ) (hE : energy f ≠ 0) :
    energy (Aop τ f) / energy f = 1 / 7 * (1 + 2 * ∑' h : ℕ,
      (3 / 4 : ℝ) ^ (h + 1) * ((corr τ f (h + 1)).re / energy f)) := by
  rw [energy_Aop]
  have : ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) * ((corr τ f (h + 1)).re / energy f) =
      (∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) * (corr τ f (h + 1)).re) / energy f := by
    rw [← tsum_div_const]
    congr 1
    ext h
    ring
  rw [this]
  field_simp

end Abstract

/-! ## The Poisson kernel (n-938978d7a0 Theorem 2) -/

/-- `|λ(ζ)|^2 = (1/7)(1 + 2 ∑_{h ≥ 1} q^h Re ζ^h)` on the unit circle,
`λ(ζ) = p ζ / (1 - q ζ)` the eigenvalue of the averaging operator. -/
theorem poisson_kernel (z : ℂ) (hz : ‖z‖ = 1) :
    normSq (((1 / 4 : ℝ) : ℂ) * z / (1 - ((3 / 4 : ℝ) : ℂ) * z)) =
      1 / 7 * (1 + 2 * ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) * (z ^ (h + 1)).re) := by
  have hn : normSq z = 1 := by rw [normSq_eq_norm_sq, hz, one_pow]
  have hxy : z.re * z.re + z.im * z.im = 1 := by rw [← normSq_apply]; exact hn
  have hqz : ‖((3 / 4 : ℝ) : ℂ) * z‖ < 1 := by
    rw [norm_mul, hz, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hgeo := (hasSum_geometric_of_norm_lt_one hqz)
  have hsum : ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) * (z ^ (h + 1)).re =
      (((3 / 4 : ℝ) : ℂ) * z / (1 - ((3 / 4 : ℝ) : ℂ) * z)).re := by
    have h1 : HasSum (fun h : ℕ => (((3 / 4 : ℝ) : ℂ) * z) ^ (h + 1))
        ((((3 / 4 : ℝ) : ℂ) * z) * (1 - ((3 / 4 : ℝ) : ℂ) * z)⁻¹) := by
      have := hgeo.mul_left (((3 / 4 : ℝ) : ℂ) * z)
      simpa [pow_succ, mul_comm] using this
    have h2 := Complex.hasSum_re h1
    rw [← div_eq_mul_inv] at h2
    rw [← h2.tsum_eq]
    congr 1
    ext h
    rw [mul_pow, ← ofReal_pow, re_ofReal_mul]
  have hD : normSq (1 - ((3 / 4 : ℝ) : ℂ) * z) = 1 - 3 / 2 * z.re + 9 / 16 := by
    rw [normSq_apply]
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, sub_im, one_im, mul_im]
    linear_combination (9 / 16 : ℝ) * hxy
  have hDpos : 0 < 1 - 3 / 2 * z.re + 9 / 16 := by
    have hx : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
    linarith
  have hre : (((3 / 4 : ℝ) : ℂ) * z / (1 - ((3 / 4 : ℝ) : ℂ) * z)).re =
      (3 / 4 * z.re - 9 / 16) / (1 - 3 / 2 * z.re + 9 / 16) := by
    rw [Complex.div_re, hD]
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, sub_im, one_im, mul_im]
    rw [← add_div]
    congr 1
    linear_combination (-(9 / 16 : ℝ)) * hxy
  have hD0 : (1 - 3 / 2 * z.re + 9 / 16 : ℝ) ≠ 0 := ne_of_gt hDpos
  rw [hsum, normSq_div, normSq_mul, normSq_ofReal, hn, hD, hre]
  rw [show (1 : ℝ) + 2 * ((3 / 4 * z.re - 9 / 16) / (1 - 3 / 2 * z.re + 9 / 16)) =
      (7 / 16) / (1 - 3 / 2 * z.re + 9 / 16) by
    rw [eq_div_iff hD0, add_mul, mul_assoc, div_mul_cancel₀ _ hD0]
    ring]
  ring

/-! ## Theorem 3: conditional limit 3/7 -/

/-- **n-938978d7a0 Theorem 3 (conditional).** If the normalized autocorrelations `c s h ∈ [-1, 1]`
(`= Re C_h^(s)`) tend to `0` for every fixed `h ≥ 1`, then the ratio
`(1/7)(1 + 2 ∑_{h ≥ 1} q^h c s h)` tends to `1/7`, so `3 ·` it tends to `3/7`. -/
theorem ratio_tendsto (c : ℕ → ℕ → ℝ) (hc : ∀ s h, |c s h| ≤ 1)
    (hlim : ∀ h, Tendsto (fun s => c s (h + 1)) atTop (𝓝 0)) :
    Tendsto (fun s => 3 * (1 / 7 * (1 + 2 * ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) * c s (h + 1))))
      atTop (𝓝 (3 / 7)) := by
  have ht : Tendsto (fun s => ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) * c s (h + 1)) atTop
      (𝓝 (∑' _h : ℕ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun h => (3 / 4 : ℝ) ^ (h + 1))
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)
    · intro h
      have := (hlim h).const_mul ((3 / 4 : ℝ) ^ (h + 1))
      simpa using this
    · refine Eventually.of_forall fun s h => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      calc (3 / 4 : ℝ) ^ (h + 1) * |c s (h + 1)| ≤ (3 / 4 : ℝ) ^ (h + 1) * 1 :=
            mul_le_mul_of_nonneg_left (hc s (h + 1)) (by positivity)
        _ = _ := mul_one _
  rw [tsum_zero] at ht
  have := ((ht.const_mul 2).const_add 1).const_mul (1 / 7 : ℝ) |>.const_mul 3
  convert this using 2
  norm_num

/-! ## The concrete phases modulo powers of 3 (n-938978d7a0 Theorem 2) -/

section Concrete

/-- `e(x) = exp(2π i x)`. -/
noncomputable def ePhase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)

theorem normSq_ePhase (x : ℝ) : normSq (ePhase x) = 1 := by
  rw [ePhase, normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem coprime_two_pow (n : ℕ) : Nat.Coprime 2 (3 ^ n) :=
  Nat.Coprime.pow_right n (by decide)

/-- The unit `2` modulo `3^(s+1)`. -/
def two (s : ℕ) : (ZMod (3 ^ (s + 1)))ˣ := ZMod.unitOfCoprime 2 (coprime_two_pow (s + 1))

/-- `2⁻¹` modulo `3^(s+1)`. -/
def inv2 (s : ℕ) : ZMod (3 ^ (s + 1)) := (((two s)⁻¹ : (ZMod (3 ^ (s + 1)))ˣ) : ZMod (3 ^ (s + 1)))

theorem dvd_succ (s : ℕ) : 3 ^ (s + 1) ∣ 3 ^ (s + 1 + 1) := pow_dvd_pow 3 (Nat.le_succ _)

/-- Reduction modulo `3^(s+1)`. -/
def red (s : ℕ) : ZMod (3 ^ (s + 1 + 1)) →+* ZMod (3 ^ (s + 1)) := ZMod.castHom (dvd_succ s) _

/-- Reduction of units. -/
def redU (s : ℕ) : (ZMod (3 ^ (s + 1 + 1)))ˣ →* (ZMod (3 ^ (s + 1)))ˣ :=
  ZMod.unitsMap (dvd_succ s)

theorem redU_val (s : ℕ) (u : (ZMod (3 ^ (s + 1 + 1)))ˣ) :
    ((redU s u : (ZMod (3 ^ (s + 1)))ˣ) : ZMod (3 ^ (s + 1))) = red s u := rfl

/-- The gap weight `p q^g`, `p = 1/4`, `q = 3/4`. -/
noncomputable def wt (g : ℕ) : ℂ := (((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ g : ℝ) : ℂ)

/-- The phases `F_s` of n-938978d7a0 Theorem 2, with the index shifted by one:
`F s` lives modulo `3^(s+1)` (the note's `F_(s+1)`).
`F_1(n) = e(n/3)`, `F_(s+1)(n) = e(n/3^(s+1)) ∑_g p q^g F_s(n 2^(-1-g) mod 3^s)`. -/
noncomputable def F : (s : ℕ) → ZMod (3 ^ (s + 1)) → ℂ
  | 0, n => ePhase ((n.val : ℝ) / 3)
  | s + 1, n => ePhase ((n.val : ℝ) / 3 ^ (s + 2)) *
      ∑' g : ℕ, wt g * F s (red s n * inv2 s ^ (g + 1))

theorem F_zero (n : ZMod (3 ^ (0 + 1))) : F 0 n = ePhase ((n.val : ℝ) / 3) := rfl

theorem F_succ (s : ℕ) (n : ZMod (3 ^ (s + 1 + 1))) :
    F (s + 1) n = ePhase ((n.val : ℝ) / 3 ^ (s + 2)) *
      ∑' g : ℕ, wt g * F s (red s n * inv2 s ^ (g + 1)) := rfl

/-- The Bernoulli phase `Ψ_(s+1)(n) = E[e(u K / 3^(s+1))]` at `n = u 2^t mod 3^(s+1)`, for the
top-down Bernoulli(1/4) model `K = ∑_(r ≤ s) 3^r 2^(I_r)`, `I_0 = t - 1 - G_0`, written by
conditioning on the first gap `G_0` (`P(G_0 = g) = p q^g`): `K = 2^(I_0) + 3 K'`, where `K'` is the
same sum of one fewer term started at `I_0`. -/
noncomputable def Psi : (s : ℕ) → ZMod (3 ^ (s + 1)) → ℂ
  | 0, n => ∑' g : ℕ, wt g * ePhase (((n * inv2 0 ^ (g + 1)).val : ℝ) / 3)
  | s + 1, n => ∑' g : ℕ, wt g * (ePhase (((n * inv2 (s + 1) ^ (g + 1)).val : ℝ) / 3 ^ (s + 2)) *
      Psi s (red s (n * inv2 (s + 1) ^ (g + 1))))

/-- `Ψ = A F` pointwise. -/
theorem Psi_eq (s : ℕ) (n : ZMod (3 ^ (s + 1))) :
    Psi s n = ∑' g : ℕ, wt g * F s (n * inv2 s ^ (g + 1)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show (∑' g : ℕ, wt g * (ePhase (((n * inv2 (s + 1) ^ (g + 1)).val : ℝ) / 3 ^ (s + 2)) *
      Psi s (red s (n * inv2 (s + 1) ^ (g + 1))))) = _
    congr 1
    ext g
    rw [ih, F_succ]

/-- `τ_s`: multiplication by `2⁻¹` on the units modulo `3^(s+1)`. -/
def tau (s : ℕ) : Equiv.Perm (ZMod (3 ^ (s + 1)))ˣ := Equiv.mulRight (two s)⁻¹

theorem tau_pow_apply (s h : ℕ) (u : (ZMod (3 ^ (s + 1)))ˣ) :
    (((tau s ^ h) u : (ZMod (3 ^ (s + 1)))ˣ) : ZMod (3 ^ (s + 1))) = (u : ZMod _) * inv2 s ^ h := by
  simp only [tau, inv2, Equiv.pow_mulRight, Equiv.coe_mulRight, Units.val_mul,
    Units.val_pow_eq_pow_val]

/-- `f_s`: the phase `F s` on units. -/
noncomputable def fU (s : ℕ) (u : (ZMod (3 ^ (s + 1)))ˣ) : ℂ := F s u

theorem Psi_unit (s : ℕ) (u : (ZMod (3 ^ (s + 1)))ˣ) : Psi s u = Aop (tau s) (fU s) u := by
  rw [Psi_eq]
  unfold Aop fU
  congr 1
  ext g
  rw [tau_pow_apply]
  rfl

theorem F_succ_unit (s : ℕ) (u : (ZMod (3 ^ (s + 1 + 1)))ˣ) :
    F (s + 1) u = ePhase (((u : ZMod (3 ^ (s + 1 + 1))).val : ℝ) / 3 ^ (s + 2)) *
      Aop (tau s) (fU s) (redU s u) := by
  rw [F_succ, ← Psi_eq, ← redU_val, Psi_unit]

/-- `E_s = ∑_(n unit mod 3^(s+1)) |F_s(n)|^2` (the note's `E_(s+1)`). -/
noncomputable def E (s : ℕ) : ℝ := energy (fU s)

/-- The Bernoulli increment `I^Bern = ∑_(u unit mod 3^(s+1)) |Ψ(u 2^t)|^2` (the note's
`I_(s+1)^Bern`), written at `t = 0`; `IBern_shift` shows it does not depend on `t`. -/
noncomputable def IBern (s : ℕ) : ℝ := ∑ u : (ZMod (3 ^ (s + 1)))ˣ, normSq (Psi s u)

theorem IBern_shift (s t : ℕ) :
    ∑ u : (ZMod (3 ^ (s + 1)))ˣ, normSq (Psi s ((u * two s ^ t : (ZMod (3 ^ (s + 1)))ˣ) :
      ZMod (3 ^ (s + 1)))) = IBern s :=
  Equiv.sum_comp (Equiv.mulRight (two s ^ t)) (fun u => normSq (Psi s u))

/-- Fibre counting for a surjective homomorphism of finite groups. -/
theorem sum_comp_of_surjective {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq H] (π : G →* H) (hπ : Function.Surjective π) (φ : H → ℝ) :
    (∑ x, φ (π x)) * Fintype.card H = Fintype.card G * ∑ y, φ y := by
  have key : ∀ ψ : H → ℝ, ∑ x, ψ (π x) = (#{x | π x = 1} : ℝ) * ∑ y, ψ y := by
    intro ψ
    rw [Finset.sum_comp, Finset.image_univ_of_surjective hπ, mul_sum]
    apply sum_congr rfl
    intro y _
    rw [nsmul_eq_mul, MonoidHom.card_fiber_eq_of_mem_range π (hπ y) ⟨1, map_one π⟩]
  have h1 := key (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  rw [key φ, h1]
  ring

theorem card_units_pow (s : ℕ) : Fintype.card (ZMod (3 ^ (s + 1)))ˣ = 3 ^ s * 2 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three]

/-- **Lift factor 3**: every unit modulo `3^(s+1)` has exactly three unit lifts modulo `3^(s+2)`. -/
theorem sum_redU (s : ℕ) (φ : (ZMod (3 ^ (s + 1)))ˣ → ℝ) :
    ∑ u : (ZMod (3 ^ (s + 1 + 1)))ˣ, φ (redU s u) = 3 * ∑ m, φ m := by
  have h := sum_comp_of_surjective (redU s) (ZMod.unitsMap_surjective (dvd_succ s)) φ
  rw [card_units_pow, card_units_pow] at h
  push_cast at h
  have hpos : (0 : ℝ) < 3 ^ s * 2 := by positivity
  apply mul_right_cancel₀ (ne_of_gt hpos)
  rw [h, pow_succ]
  ring

/-- `E_(s+1) = 3 ‖A f_s‖^2`. -/
theorem E_succ (s : ℕ) : E (s + 1) = 3 * energy (Aop (tau s) (fU s)) := by
  unfold E energy
  have h : ∀ u : (ZMod (3 ^ (s + 1 + 1)))ˣ,
      normSq (fU (s + 1) u) = normSq (Aop (tau s) (fU s) (redU s u)) := by
    intro u
    rw [fU, F_succ_unit, normSq_mul, normSq_ePhase, one_mul]
  rw [sum_congr rfl (fun u _ => h u)]
  exact sum_redU s (fun m => normSq (Aop (tau s) (fU s) m))

/-- **`I^Bern = E / 3`** (the note's `I_k^Bern = E_(k+1) / 3`, `k = s + 1`). -/
theorem IBern_eq (s : ℕ) : IBern s = E (s + 1) / 3 := by
  rw [E_succ]
  unfold IBern energy
  rw [sum_congr rfl (fun u _ => by rw [Psi_unit])]
  ring

theorem E_zero : E 0 = 2 := by
  unfold E energy
  simp only [fU, F_zero, normSq_ePhase, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [card_units_pow]
  norm_num

theorem E_pos (s : ℕ) : 0 < E s := by
  induction s with
  | zero => rw [E_zero]; norm_num
  | succ s ih =>
    rw [E_succ]
    have := energy_le_Aop (tau s) (fU s)
    unfold E at ih
    linarith

/-- **n-938978d7a0 Theorem 2, autocorrelation form.**
`E_(s+1) = (3/7) E_s + (6/7) ∑_(h ≥ 1) q^h Re R_s(h)`. -/
theorem E_succ_formula (s : ℕ) :
    E (s + 1) = 3 / 7 * E s + 6 / 7 * ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) *
      (corr (tau s) (fU s) (h + 1)).re := by
  rw [E_succ, energy_Aop]
  unfold E
  ring

/-- **Ratio formula.** `E_(s+1) / E_s = (3/7) (1 + 2 ∑_(h ≥ 1) q^h Re C_h)`,
`C_h = R_s(h) / E_s`; unconditional since `E_s > 0`. -/
theorem E_ratio (s : ℕ) :
    E (s + 1) / E s = 3 / 7 * (1 + 2 * ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) *
      ((corr (tau s) (fU s) (h + 1)).re / E s)) := by
  have hE := (E_pos s).ne'
  rw [E_succ, mul_div_assoc]
  unfold E at hE ⊢
  rw [energy_Aop_ratio _ _ hE]
  ring

theorem IBern_pos (s : ℕ) : 0 < IBern s := by
  rw [IBern_eq]
  exact div_pos (E_pos _) (by norm_num)

/-- `I_(k+1)^Bern / I_k^Bern = (3/7) (1 + 2 ∑_(h ≥ 1) q^h Re C_h^(k+1))`. -/
theorem IBern_ratio (s : ℕ) :
    IBern (s + 1) / IBern s = 3 / 7 * (1 + 2 * ∑' h : ℕ, (3 / 4 : ℝ) ^ (h + 1) *
      ((corr (tau (s + 1)) (fU (s + 1)) (h + 1)).re / E (s + 1))) := by
  rw [IBern_eq, IBern_eq, div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0), E_ratio]

/-- **n-938978d7a0 Theorem 3 for the concrete phases.** If the normalized autocorrelations
`Re C_h^(s) = Re R_s(h) / E_s` tend to `0` for every fixed `h ≥ 1`, then the Bernoulli increment
ratio `I_(k+1)^Bern / I_k^Bern` tends to `3/7`. -/
theorem IBern_ratio_tendsto
    (hlim : ∀ h, Tendsto (fun s => (corr (tau s) (fU s) (h + 1)).re / E s) atTop (𝓝 0)) :
    Tendsto (fun s => IBern (s + 1) / IBern s) atTop (𝓝 (3 / 7)) := by
  have hc : ∀ s h, |(corr (tau s) (fU s) h).re / E s| ≤ 1 := by
    intro s h
    rw [abs_div, abs_of_pos (E_pos s), div_le_one (E_pos s)]
    exact abs_re_corr_le _ _ _
  have := ratio_tendsto (fun s h => (corr (tau s) (fU s) h).re / E s) hc hlim
  have h2 := this.comp (tendsto_add_atTop_nat 1)
  refine Tendsto.congr (fun s => ?_) h2
  simp only [Function.comp]
  rw [IBern_ratio]
  ring

/-! ### Odd-shift autocorrelations vanish -/

theorem ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ePhase_natCast (k : ℕ) : ePhase k = 1 := by
  unfold ePhase
  rw [show (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I) = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I k

theorem ePhase_mod (a m : ℕ) (hm : 0 < m) :
    ePhase (((a % m : ℕ) : ℝ) / m) = ePhase ((a : ℝ) / m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  conv_rhs => rw [← Nat.div_add_mod a m]
  rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_left₀ _ hm', ePhase_add, ePhase_natCast,
    one_mul]

theorem ePhase_mod_pow (a k : ℕ) :
    ePhase (((a % 3 ^ k : ℕ) : ℝ) / 3 ^ k) = ePhase ((a : ℝ) / 3 ^ k) := by
  have := ePhase_mod a (3 ^ k) (by positivity)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem ePhase_mod_three (a : ℕ) : ePhase (((a % 3 : ℕ) : ℝ) / 3) = ePhase ((a : ℝ) / 3) := by
  have := ePhase_mod a 3 (by norm_num)
  rwa [Nat.cast_ofNat] at this

theorem conj_ePhase (x : ℝ) : (starRingEnd ℂ) (ePhase x) = ePhase (-x) := by
  unfold ePhase
  rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
  congr 1
  push_cast
  ring

/-- `ω = e(1/3)`. -/
noncomputable def omega3 : ℂ := ePhase (1 / 3)

theorem omega3_prim : IsPrimitiveRoot omega3 3 := by
  have h : omega3 = Complex.exp (2 * (Real.pi : ℂ) * I / ((3 : ℕ) : ℂ)) := by
    unfold omega3 ePhase
    congr 1
    push_cast
    ring
  rw [h]
  exact Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem omega3_cube : omega3 ^ 3 = 1 := omega3_prim.pow_eq_one

theorem omega3_sum : 1 + omega3 + omega3 ^ 2 = 0 := by
  have := omega3_prim.geom_sum_eq_zero (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero, pow_one, zero_add] at this
  exact this

theorem conj_omega3 : (starRingEnd ℂ) omega3 = omega3 ^ 2 := by
  unfold omega3
  rw [conj_ePhase, sq, ← ePhase_add]
  have : (1 / 3 + 1 / 3 : ℝ) = -(1 / 3) + ((1 : ℕ) : ℝ) := by norm_num
  rw [this, ePhase_add, ePhase_natCast, mul_one]

/-- The additive character `χ(a) = e(a/3)` of `ZMod 3`. -/
noncomputable def chi (a : ZMod 3) : ℂ := ePhase ((a.val : ℝ) / 3)

theorem chi_one : chi 1 = omega3 := by
  unfold chi omega3
  rw [show (1 : ZMod 3).val = 1 from rfl, Nat.cast_one]

theorem chi_two : chi 2 = omega3 ^ 2 := by
  unfold chi omega3
  rw [show (2 : ZMod 3).val = 2 from rfl, sq, ← ePhase_add]
  norm_num

/-- The phase picked up by `T(u) = conj F(u) F(u 2^(-h))` under `u ↦ (1 + 3^(s+1)) u`, `h` odd. -/
noncomputable def rho (a : ZMod 3) : ℂ := (starRingEnd ℂ) (chi a) * chi (a * 2)

theorem rho_sum (a : ZMod 3) (ha : a ≠ 0) : 1 + rho a + rho a * rho a = 0 := by
  have h3 := omega3_cube
  have hs := omega3_sum
  have hcases : ∀ b : ZMod 3, b ≠ 0 → b = 1 ∨ b = 2 := by decide
  rcases hcases a ha with rfl | rfl
  · have : rho 1 = omega3 ^ 2 * omega3 ^ 2 := by
      rw [rho, one_mul, chi_one, chi_two, conj_omega3]
    rw [this]
    linear_combination hs + (omega3 + omega3 ^ 2 * (omega3 ^ 3 + 1)) * h3
  · have : rho 2 = omega3 ^ 4 * omega3 := by
      rw [rho, show (2 * 2 : ZMod 3) = 1 by decide, chi_one, chi_two, map_pow, conj_omega3]
      ring
    rw [this]
    linear_combination hs + (omega3 ^ 2 + omega3 * (omega3 ^ 6 + omega3 ^ 3 + 1)) * h3

/-- `v = 1 + 3^(s+1)` modulo `3^(s+2)`; `v ≡ 1 mod 3^(s+1)`. -/
def vv (s : ℕ) : ZMod (3 ^ (s + 1 + 1)) := 1 + ((3 ^ (s + 1) : ℕ) : ZMod (3 ^ (s + 1 + 1)))

theorem three_dvd_pow (s : ℕ) : 3 ∣ 3 ^ (s + 1 + 1) := dvd_pow_self 3 (Nat.succ_ne_zero _)

/-- Reduction modulo `3`. -/
def r3 (s : ℕ) : ZMod (3 ^ (s + 1 + 1)) →+* ZMod 3 := ZMod.castHom (three_dvd_pow s) _

theorem r3_val (s : ℕ) (x : ZMod (3 ^ (s + 1 + 1))) : (r3 s x).val = x.val % 3 := by
  rw [r3, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

theorem red_vv (s : ℕ) : red s (vv s) = 1 := by
  rw [vv, map_add, map_one, map_natCast, ZMod.natCast_self, add_zero]

theorem r3_vv (s : ℕ) : r3 s (vv s) = 1 := by
  rw [vv, map_add, map_one, map_natCast,
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_pow_self 3 (Nat.succ_ne_zero s)), add_zero]

theorem ePhase_vv (s : ℕ) (x : ZMod (3 ^ (s + 1 + 1))) :
    ePhase ((((vv s * x).val : ℕ) : ℝ) / 3 ^ (s + 2)) =
      ePhase (((x.val : ℕ) : ℝ) / 3 ^ (s + 2)) * chi (r3 s x) := by
  have hx : vv s * x = ((x.val + 3 ^ (s + 1) * x.val : ℕ) : ZMod (3 ^ (s + 1 + 1))) := by
    rw [vv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have e : (x.val + 3 ^ (s + 1) * x.val) % 3 ^ (s + 1 + 1) =
      (x.val + 3 ^ (s + 1) * x.val) % 3 ^ (s + 2) := rfl
  rw [hx, ZMod.val_natCast, e, ePhase_mod_pow, chi, r3_val, ePhase_mod_three, ← ePhase_add]
  congr 1
  push_cast
  field_simp
  ring

theorem F_vv (s : ℕ) (x : ZMod (3 ^ (s + 1 + 1))) :
    F (s + 1) (vv s * x) = chi (r3 s x) * F (s + 1) x := by
  rw [F_succ, F_succ, ePhase_vv, map_mul, red_vv, one_mul]
  ring

theorem coprime_vv (s : ℕ) : Nat.Coprime (1 + 3 ^ (s + 1)) (3 ^ (s + 1 + 1)) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, pow_succ, Nat.add_mul_mod_self_right]
  norm_num

/-- `v` as a unit. -/
def vU (s : ℕ) : (ZMod (3 ^ (s + 1 + 1)))ˣ := ZMod.unitOfCoprime _ (coprime_vv s)

theorem vU_val (s : ℕ) : ((vU s : (ZMod (3 ^ (s + 1 + 1)))ˣ) : ZMod (3 ^ (s + 1 + 1))) = vv s := by
  rw [vU, ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one]
  rfl

theorem r3_inv2 (s : ℕ) : r3 s (inv2 (s + 1)) = 2 := by
  have h : inv2 (s + 1) * ((2 : ℕ) : ZMod (3 ^ (s + 1 + 1))) = 1 := by
    rw [← ZMod.coe_unitOfCoprime 2 (coprime_two_pow (s + 1 + 1))]
    exact Units.inv_mul (two (s + 1))
  have h' := congrArg (r3 s) h
  rw [map_mul, map_natCast, map_one, Nat.cast_ofNat] at h'
  have key : ∀ a : ZMod 3, a * 2 = 1 → a = 2 := by decide
  exact key _ h'

theorem r3_inv2_pow_odd (s h : ℕ) (hh : Odd h) : r3 s (inv2 (s + 1) ^ h) = 2 := by
  obtain ⟨k, rfl⟩ := hh
  rw [map_pow, r3_inv2, pow_succ, pow_mul]
  have : (2 : ZMod 3) ^ 2 = 1 := by decide
  rw [this, one_pow, one_mul]

/-- The summand of the odd-shift autocorrelation. -/
noncomputable def Tcorr (s h : ℕ) (u : (ZMod (3 ^ (s + 1 + 1)))ˣ) : ℂ :=
  (starRingEnd ℂ) (F (s + 1) u) * F (s + 1) ((u : ZMod (3 ^ (s + 1 + 1))) * inv2 (s + 1) ^ h)

theorem Tcorr_vU (s h : ℕ) (hh : Odd h) (u : (ZMod (3 ^ (s + 1 + 1)))ˣ) :
    Tcorr s h (vU s * u) = rho (r3 s u) * Tcorr s h u := by
  unfold Tcorr
  rw [Units.val_mul, vU_val, mul_assoc, F_vv, F_vv, map_mul, map_mul, r3_inv2_pow_odd s h hh, rho]
  ring

theorem r3_vU_mul (s : ℕ) (u : (ZMod (3 ^ (s + 1 + 1)))ˣ) :
    r3 s ((vU s * u : (ZMod (3 ^ (s + 1 + 1)))ˣ) : ZMod (3 ^ (s + 1 + 1))) = r3 s u := by
  rw [Units.val_mul, vU_val, map_mul, r3_vv, one_mul]

/-- **`C_h = 0` for odd `h`** (n-938978d7a0 Theorem 2, last claim): for `s ≥ 1` every odd-shift
autocorrelation of `F_s` on the units modulo `3^(s+1)` vanishes (here: modulus `3^(s+2)`). -/
theorem corr_odd (s h : ℕ) (hh : Odd h) : corr (tau (s + 1)) (fU (s + 1)) h = 0 := by
  have hcorr : corr (tau (s + 1)) (fU (s + 1)) h = ∑ u, Tcorr s h u := by
    unfold corr fU Tcorr
    apply sum_congr rfl
    intro u _
    rw [tau_pow_apply]
  have h1 : ∑ u, Tcorr s h (vU s * u) = ∑ u, Tcorr s h u :=
    Equiv.sum_comp (Equiv.mulLeft (vU s)) (Tcorr s h)
  have h2 : ∑ u, Tcorr s h (vU s * (vU s * u)) = ∑ u, Tcorr s h u :=
    (Equiv.sum_comp (Equiv.mulLeft (vU s)) (fun w => Tcorr s h (vU s * w))).trans h1
  have hz : ∀ u, Tcorr s h u + Tcorr s h (vU s * u) + Tcorr s h (vU s * (vU s * u)) = 0 := by
    intro u
    rw [Tcorr_vU s h hh (vU s * u), Tcorr_vU s h hh u, r3_vU_mul]
    have ha : r3 s (u : ZMod (3 ^ (s + 1 + 1))) ≠ 0 := ((Units.isUnit u).map (r3 s)).ne_zero
    linear_combination (Tcorr s h u) * rho_sum _ ha
  have hsum := sum_congr rfl (fun u (_ : u ∈ (univ : Finset (ZMod (3 ^ (s + 1 + 1)))ˣ)) => hz u)
  rw [sum_add_distrib, sum_add_distrib, h1, h2, sum_const_zero] at hsum
  rw [hcorr]
  linear_combination hsum / 3

/-- With odd shifts vanishing, the ratio formula only sees even shifts. -/
theorem corr_re_odd (s h : ℕ) (hh : Odd h) : (corr (tau (s + 1)) (fU (s + 1)) h).re = 0 := by
  rw [corr_odd s h hh, zero_re]

end Concrete

#print axioms energy_Aop
#print axioms energy_le_Aop
#print axioms sum_redU
#print axioms E_succ_formula
#print axioms E_ratio
#print axioms IBern_eq
#print axioms IBern_ratio_tendsto
#print axioms corr_odd
#print axioms energy_Aop_ratio
#print axioms abs_re_corr_le
#print axioms poisson_kernel
#print axioms ratio_tendsto

end CollatzConjecture.L2IncrementRatio
