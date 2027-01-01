import Collatz.Community.Ledger.RatPlacesHeights

/-!
# break-B7 Lemma S: the dichotomy behind the effective descent

From `schmidt_rat_two_three` (lean-118; the lsernau statement `schmidt_subspace_effective` taken as
the hypothesis `SchmidtSubspaceEffective`). For a non-zero integer vector `x ∈ ℤⁿ` and forms
`L` (at ∞), `M₂` (at 2), `M₃` (at 3) from a set of `R` rational forms with `h(1 : l) ≤ η`:
either `x` lies on a rational hyperplane `y ⬝ x = 0` with `h(y) ≤ 4ⁿ(n+1)²(1+η)`, or
`P(x) ≥ H₀^{−(n+ε)} ‖x‖^{−ε}`, `ε = 1/(t+1)`, `log H₀ = C(n,R,t)(1 + η + log 6)`.
No primitivity of `x` is assumed (gcd reduction: `P(g x₀) ≥ P(x₀)`), and no lower bound on `‖x‖`
(small-solution trick: apply the statement with `H := H₀`). critic-336 §(3) confirmed both steps.
-/

namespace CollatzConjecture.Ledger.RunArcLemmaS

open CollatzConjecture.Ledger.RatPlacesHeights Finset Height

/-- The constant `C(n, R, t)` of `schmidt_subspace_effective` (with `d = 1`). -/
noncomputable def Cst (n R t : ℕ) : ℝ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 * (Nat.log 2 ((1 + 1) * (t + 1)) + 1) ^ 3)

/-- `P(x) = ∏|Lᵢ x| · ∏|M₂ᵢ x|₂ · ∏|M₃ᵢ x|₃`. -/
noncomputable def Pprod {n : ℕ} (L M₂ M₃ : Fin n → Fin n → ℚ) (x : Fin n → ℤ) : ℝ :=
  (∏ i, |((L i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) : ℚ) : ℝ)|) *
    ((∏ i, ((padicNorm 2 (M₂ i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x)) : ℚ) : ℝ)) *
      ∏ i, ((padicNorm 3 (M₃ i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x)) : ℚ) : ℝ))

/-- `‖x‖ = max |xⱼ|`. -/
noncomputable def nrm {n : ℕ} (x : Fin n → ℤ) : ℝ := ((⨆ j, |x j| : ℤ) : ℝ)

theorem padicNorm_natCast_eq (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    ((padicNorm p (k : ℚ) : ℚ) : ℝ) = ((p : ℝ) ^ multiplicity p k)⁻¹ := by
  rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hk), padicValRat.of_nat, zpow_neg,
    zpow_natCast]
  push_cast; rfl

/-- `|g| · |g|₂ · |g|₃ ≥ 1` for a non-zero integer `g`. -/
theorem one_le_abs_mul_padicNorm {g : ℤ} (hg : g ≠ 0) :
    1 ≤ |(g : ℝ)| * ((padicNorm 2 (g : ℚ) : ℚ) : ℝ) * ((padicNorm 3 (g : ℚ) : ℚ) : ℝ) := by
  have hk : g.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hg
  have hn : ∀ p : ℕ, padicNorm p (g : ℚ) = padicNorm p (g.natAbs : ℚ) := by
    intro p
    have e : ((g.natAbs : ℕ) : ℚ) = |(g : ℚ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
    rw [e]
    rcases abs_choice (g : ℚ) with h | h
    · rw [h]
    · rw [h, padicNorm.neg]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [hn 2, hn 3, padicNorm_natCast_eq 2 hk, padicNorm_natCast_eq 3 hk,
    show |(g : ℝ)| = (g.natAbs : ℝ) by rw [Nat.cast_natAbs]; push_cast; rfl]
  have hdvd : 2 ^ multiplicity 2 g.natAbs * 3 ^ multiplicity 3 g.natAbs ∣ g.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow _ _ (by norm_num)) (pow_multiplicity_dvd 2 _) (pow_multiplicity_dvd 3 _)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd
  have hle' : ((2 : ℝ) ^ multiplicity 2 g.natAbs * 3 ^ multiplicity 3 g.natAbs) ≤ g.natAbs := by
    exact_mod_cast hle
  have h2 : (0 : ℝ) < 2 ^ multiplicity 2 g.natAbs := by positivity
  have h3 : (0 : ℝ) < 3 ^ multiplicity 3 g.natAbs := by positivity
  push_cast at hle' ⊢
  rw [mul_assoc, ← mul_inv, le_mul_inv_iff₀ (by positivity), one_mul]
  exact hle'

/-- Scaling: `P(g x₀) = (|g| |g|₂ |g|₃)ⁿ P(x₀)`, hence `P(x₀) ≤ P(g x₀)` for `g ≠ 0`. -/
theorem Pprod_nonneg {n : ℕ} (L M₂ M₃ : Fin n → Fin n → ℚ) (x : Fin n → ℤ) :
    0 ≤ Pprod L M₂ M₃ x := by
  unfold Pprod
  refine mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg ?_ ?_) <;>
    exact prod_nonneg fun _ _ => by exact_mod_cast padicNorm.nonneg _

theorem Pprod_smul_ge {n : ℕ} (L M₂ M₃ : Fin n → Fin n → ℚ) (x₀ : Fin n → ℤ) {g : ℤ}
    (hg : g ≠ 0) : Pprod L M₂ M₃ x₀ ≤ Pprod L M₂ M₃ (fun j => g * x₀ j) := by
  have hdot : ∀ l : Fin n → ℚ, l ⬝ᵥ (((↑) : ℤ → ℚ) ∘ fun j => g * x₀ j) =
      (g : ℚ) * (l ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x₀)) := by
    intro l
    rw [show (((↑) : ℤ → ℚ) ∘ fun j => g * x₀ j) = (g : ℚ) • (((↑) : ℤ → ℚ) ∘ x₀) by
      ext j; simp, dotProduct_smul, smul_eq_mul]
  have key : Pprod L M₂ M₃ (fun j => g * x₀ j) =
      (|(g : ℝ)| * ((padicNorm 2 (g : ℚ) : ℚ) : ℝ) * ((padicNorm 3 (g : ℚ) : ℚ) : ℝ)) ^ n *
        Pprod L M₂ M₃ x₀ := by
    unfold Pprod
    simp only [hdot, padicNorm.mul, Rat.cast_mul, Rat.cast_intCast, abs_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [key]
  have h1 := one_le_abs_mul_padicNorm hg
  have h0 := Pprod_nonneg L M₂ M₃ x₀
  calc Pprod L M₂ M₃ x₀ = 1 * Pprod L M₂ M₃ x₀ := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ h1) h0

theorem nrm_nonneg {n : ℕ} [NeZero n] (x : Fin n → ℤ) : 0 ≤ nrm x := by
  unfold nrm
  have : |x 0| ≤ ⨆ j, |x j| := le_ciSup (f := fun j => |x j|) (Finite.bddAbove_range _) 0
  exact_mod_cast (abs_nonneg _).trans this

theorem one_le_nrm {n : ℕ} [NeZero n] {x : Fin n → ℤ} (hx : x ≠ 0) : 1 ≤ nrm x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  unfold nrm
  have : |x j| ≤ ⨆ j, |x j| := le_ciSup (f := fun j => |x j|) (Finite.bddAbove_range _) j
  have : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
  exact_mod_cast (by omega : (1 : ℤ) ≤ ⨆ j, |x j|)

theorem nrm_smul_ge {n : ℕ} [NeZero n] (x₀ : Fin n → ℤ) {g : ℤ} (hg : g ≠ 0) :
    nrm x₀ ≤ nrm (fun j => g * x₀ j) := by
  unfold nrm
  have : (⨆ j, |x₀ j|) ≤ ⨆ j, |g * x₀ j| := by
    refine ciSup_le fun j => le_trans ?_ (le_ciSup (f := fun j => |g * x₀ j|) (Finite.bddAbove_range _) j)
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hg)
  exact_mod_cast this

/-- **Lemma S of break-B7 (PROVED given `SchmidtSubspaceEffective`).** -/
theorem lemmaS (hS : SchmidtSubspaceEffective) {n R : ℕ} [NeZero n]
    (forms : Finset (Fin n → ℚ)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) ≤ η)
    (L M₂ M₃ : Fin n → Fin n → ℚ)
    (L_mem : ∀ i, L i ∈ forms) (M₂_mem : ∀ i, M₂ i ∈ forms) (M₃_mem : ∀ i, M₃ i ∈ forms)
    (L_ind : LinearIndependent ℚ L) (M₂_ind : LinearIndependent ℚ M₂)
    (M₃_ind : LinearIndependent ℚ M₃) (t : ℕ) {x : Fin n → ℤ} (hx : x ≠ 0) :
    (∃ y : Fin n → ℚ, y ≠ 0 ∧ y ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = 0 ∧
        logHeight y ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η)) ∨
      Real.exp (Cst n R t * (1 + η + Real.log 6)) ^ (-(n + 1 / (t + 1)) : ℝ) *
          nrm x ^ (-(1 / (t + 1)) : ℝ) ≤ Pprod L M₂ M₃ x := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  -- primitive part
  obtain ⟨x₀, hx₀, hgcd⟩ := Finset.extract_gcd (s := (univ : Finset (Fin n))) x univ_nonempty
  set g := (univ : Finset (Fin n)).gcd x
  have hg : g ≠ 0 := by
    intro h0
    apply hx; funext j; rw [hx₀ j (mem_univ j), h0, zero_mul]; rfl
  have hxe : x = fun j => g * x₀ j := funext fun j => hx₀ j (mem_univ j)
  have hx₀ne : x₀ ≠ 0 := by
    intro h0; apply hx; rw [hxe, h0]; funext j; simp
  have hP := Pprod_smul_ge L M₂ M₃ x₀ hg
  have hN := nrm_smul_ge x₀ hg
  rw [← hxe] at hP hN
  have hN0 := one_le_nrm hx₀ne
  have hN1 := one_le_nrm hx
  -- constants
  set ε : ℝ := 1 / (t + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hη : 0 ≤ η := by
    have := height_le (L 0) (L_mem 0); exact (logHeight_nonneg _).trans this
  set K := Cst n R t * (1 + η + Real.log 6)
  have hK : 0 ≤ K := by
    have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    unfold K Cst; positivity
  set H₀ := Real.exp K
  have hH₀ : 1 ≤ H₀ := Real.one_le_exp hK
  have hH₀pow : H₀ ^ (-(n + ε) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hH₀ (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hPx₀ := Pprod_nonneg L M₂ M₃ x₀
  have hNn : 0 < nrm x₀ ^ n := by positivity
  -- apply schmidt_rat_two_three in either regime
  have apply_SE : ∀ H : ℝ, nrm x₀ ≤ H → K ≤ Real.log H →
      Pprod L M₂ M₃ x₀ / nrm x₀ ^ n ≤ H ^ (-(n + ε) : ℝ) → False := by
    intro H hle hlarge hsmall
    obtain ⟨y, hy0, hyx, hyh⟩ := schmidt_rat_two_three hS forms card height_le L M₂ M₃ L_mem
      M₂_mem M₃_mem L_ind M₂_ind M₃_ind t hgcd hle
      (by
        have : Pprod L M₂ M₃ x₀ / nrm x₀ ^ n = (∏ i, |((L i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x₀) : ℚ) : ℝ)|) /
            ((⨆ j, |x₀ j| : ℤ) : ℝ) ^ n *
            ((∏ i, ((padicNorm 2 (M₂ i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x₀)) : ℚ) : ℝ)) *
              ∏ i, ((padicNorm 3 (M₃ i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x₀)) : ℚ) : ℝ)) := by
          unfold Pprod nrm; ring
        rw [← this]; exact hsmall)
      (by simpa [K, Cst] using hlarge)
    refine absurd hyh (not_le.mpr (ha y hy0 ?_))
    rw [hxe, show (((↑) : ℤ → ℚ) ∘ fun j => g * x₀ j) = (g : ℚ) • (((↑) : ℤ → ℚ) ∘ x₀) by
      ext j; simp, dotProduct_smul, hyx, smul_zero]
  have hnε : (-(n + ε) : ℝ) = -(n : ℝ) + -ε := by ring
  rcases le_or_gt H₀ (nrm x₀) with hbig | hsmall
  · -- H := ‖x₀‖
    refine apply_SE (nrm x₀) le_rfl ((Real.le_log_iff_exp_le (by linarith)).mpr hbig) ?_
    have hN0pos : 0 < nrm x₀ := by linarith
    have h1 : Pprod L M₂ M₃ x₀ < nrm x₀ ^ (-ε) := by
      calc Pprod L M₂ M₃ x₀ ≤ Pprod L M₂ M₃ x := hP
        _ < H₀ ^ (-(n + ε) : ℝ) * nrm x ^ (-ε) := hb
        _ ≤ 1 * nrm x ^ (-ε) := mul_le_mul_of_nonneg_right hH₀pow (by positivity)
        _ = nrm x ^ (-ε) := one_mul _
        _ ≤ nrm x₀ ^ (-ε) := Real.rpow_le_rpow_of_nonpos hN0pos hN (by linarith)
    rw [div_le_iff₀ hNn, hnε, Real.rpow_add hN0pos, ← Real.rpow_natCast,
      Real.rpow_neg hN0pos.le (n : ℝ), mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hN0pos _).ne', one_mul]
    exact h1.le
  · -- H := H₀
    refine apply_SE H₀ hsmall.le (by rw [Real.log_exp]) ?_
    have hN1n : 1 ≤ nrm x₀ ^ n := one_le_pow₀ hN0
    have h1 : Pprod L M₂ M₃ x₀ ≤ H₀ ^ (-(n + ε) : ℝ) :=
      calc Pprod L M₂ M₃ x₀ ≤ Pprod L M₂ M₃ x := hP
        _ ≤ H₀ ^ (-(n + ε) : ℝ) * nrm x ^ (-ε) := hb.le
        _ ≤ H₀ ^ (-(n + ε) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
              (by positivity)
        _ = _ := mul_one _
    calc Pprod L M₂ M₃ x₀ / nrm x₀ ^ n ≤ Pprod L M₂ M₃ x₀ := div_le_self hPx₀ hN1n
      _ ≤ _ := h1

end CollatzConjecture.Ledger.RunArcLemmaS
