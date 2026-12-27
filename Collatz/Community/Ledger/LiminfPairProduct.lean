import Mathlib

/-! Liminf pair-average bridge and phi strong-convexity variance
form (delegate lean-76cea305c7b7; source n-090a96c640 secs.2,4).
(a) Eventual pair-sum lower bound gives exponential product decay
and product tendsto 0; the eventual bound is extracted from
Filter.liminf of the pair average being positive. Distinct from
PairBlockPackage.pair_product_le_exp (uniform all-k hypothesis).
(b) phi(g) = a*g/(1-(1-a)*g), a in (0,1): average of phi over a
finite family in [0,1] is at least phi of the average plus
a*(1-a)*Var, Var the average squared deviation. -/

namespace CollatzConjecture.LiminfPairProduct

open Filter Finset

/-- Product monotonicity for nonnegative real factors. -/
theorem prod_le_prod_of_nonneg {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      have hf' : ∀ i ∈ s, 0 ≤ f i :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfg' : ∀ i ∈ s, f i ≤ g i :=
        fun i hi => hfg i (Finset.mem_insert_of_mem hi)
      have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg hf'
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hf' hfg')
        hprod_nn (le_trans (hf a (Finset.mem_insert_self a s))
          (hfg a (Finset.mem_insert_self a s)))

/-- Product decay from an eventual pair-sum lower bound. -/
theorem pair_product_le_exp_of_eventually {a : ℕ → ℝ} {δ : ℝ} {K : ℕ}
    (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) (hδ : 0 < δ)
    (hK : ∀ k ≥ K, δ ≤ a (2 * k) + a (2 * k + 1)) :
    ∀ N ≥ K, ∏ k ∈ range N, (1 - a (2 * k)) * (1 - a (2 * k + 1))
      ≤ Real.exp (δ * K) * Real.exp (-δ * N) := by
  intro N hN
  have hfactor : ∀ k : ℕ, (1 - a (2 * k)) * (1 - a (2 * k + 1))
      ≤ Real.exp (-(a (2 * k) + a (2 * k + 1))) := by
    intro k
    have h1 : (1 : ℝ) - a (2 * k) ≤ Real.exp (-a (2 * k)) := by
      have h := Real.add_one_le_exp (-a (2 * k))
      linarith [h]
    have h2 : (1 : ℝ) - a (2 * k + 1) ≤ Real.exp (-a (2 * k + 1)) := by
      have h := Real.add_one_le_exp (-a (2 * k + 1))
      linarith [h]
    have hnn2 : (0 : ℝ) ≤ 1 - a (2 * k + 1) := by
      linarith [ha1 (2 * k + 1)]
    calc (1 - a (2 * k)) * (1 - a (2 * k + 1))
        ≤ Real.exp (-a (2 * k)) * Real.exp (-a (2 * k + 1)) :=
          mul_le_mul h1 h2 hnn2 (Real.exp_nonneg _)
      _ = Real.exp (-(a (2 * k) + a (2 * k + 1))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hprod : ∏ k ∈ range N, (1 - a (2 * k)) * (1 - a (2 * k + 1))
      ≤ Real.exp (-∑ k ∈ range N, (a (2 * k) + a (2 * k + 1))) := by
    have hle : ∏ k ∈ range N, (1 - a (2 * k)) * (1 - a (2 * k + 1))
        ≤ ∏ k ∈ range N, Real.exp (-(a (2 * k) + a (2 * k + 1))) := by
      apply prod_le_prod_of_nonneg
      · intro k _
        exact mul_nonneg (by linarith [ha1 (2 * k)])
          (by linarith [ha1 (2 * k + 1)])
      · intro k _
        exact hfactor k
    refine le_trans hle (le_of_eq ?_)
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hsum : ((N : ℝ) - K) * δ
      ≤ ∑ k ∈ range N, (a (2 * k) + a (2 * k + 1)) := by
    have hsub : ∑ k ∈ Ico K N, (a (2 * k) + a (2 * k + 1))
        ≤ ∑ k ∈ range N, (a (2 * k) + a (2 * k + 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro k _ _
        exact add_nonneg (ha0 _) (ha0 _)
    have hconst : ∑ k ∈ Ico K N, δ
        ≤ ∑ k ∈ Ico K N, (a (2 * k) + a (2 * k + 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact hK k hk.1
    have hcard : ∑ k ∈ Ico K N, δ = ((N : ℝ) - K) * δ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub hN]
    linarith [hsub, hconst, hcard]
  calc ∏ k ∈ range N, (1 - a (2 * k)) * (1 - a (2 * k + 1))
      ≤ Real.exp (-∑ k ∈ range N, (a (2 * k) + a (2 * k + 1))) :=
        hprod
    _ ≤ Real.exp (-(((N : ℝ) - K) * δ)) :=
        Real.exp_le_exp.mpr (neg_le_neg hsum)
    _ = Real.exp (δ * K) * Real.exp (-δ * N) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring

/-- Product tends to 0 under the eventual pair-sum lower bound. -/
theorem pair_product_tendsto_zero {a : ℕ → ℝ} {δ : ℝ} {K : ℕ}
    (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) (hδ : 0 < δ)
    (hK : ∀ k ≥ K, δ ≤ a (2 * k) + a (2 * k + 1)) :
    Tendsto (fun N => ∏ k ∈ range N, (1 - a (2 * k)) * (1 - a (2 * k + 1)))
      atTop (nhds 0) := by
  apply squeeze_zero' (f := fun N =>
    ∏ k ∈ range N, (1 - a (2 * k)) * (1 - a (2 * k + 1)))
    (g := fun N => Real.exp (δ * K) * Real.exp (-δ * N))
  · filter_upwards with N
    apply Finset.prod_nonneg
    intro k _
    exact mul_nonneg (by linarith [ha1 (2 * k)])
      (by linarith [ha1 (2 * k + 1)])
  · filter_upwards [eventually_ge_atTop K] with N hN
    exact pair_product_le_exp_of_eventually ha0 ha1 hδ hK N hN
  · have hlim : Tendsto (fun N : ℕ => δ * N) atTop atTop := by
      simpa [mul_comm] using
        Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun N : ℕ => Real.exp (-(δ * N))) atTop
        (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlim
    have hmul := hexp.const_mul (Real.exp (δ * K))
    simp only [mul_zero] at hmul
    refine hmul.congr (fun N => ?_)
    rw [neg_mul]

/-- Eventual pair-sum lower bound extracted from positive liminf of
the pair average (delegate (a), liminf form). -/
theorem eventually_pair_sum_of_liminf_pos {a : ℕ → ℝ} {L : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (hL : 0 < L)
    (hlim : Filter.liminf (fun k => (a (2 * k) + a (2 * k + 1)) / 2)
      atTop = L) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ,
      ∀ k ≥ K, δ ≤ a (2 * k) + a (2 * k + 1) := by
  refine ⟨L, hL, ?_⟩
  by_contra hcon
  push_neg at hcon
  -- hcon : ∀ K, ∃ k ≥ K, a (2k) + a (2k+1) < L
  have hfreq : ∃ᶠ k in atTop, (a (2 * k) + a (2 * k + 1)) / 2 ≤ L / 2 := by
    rw [Filter.frequently_atTop]
    intro K
    obtain ⟨k, hkK, hk⟩ := hcon K
    exact ⟨k, hkK, by linarith [hk]⟩
  have hbound : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun k => (a (2 * k) + a (2 * k + 1)) / 2) :=
    Filter.isBoundedUnder_of ⟨0, fun k => by
      have hnn := add_nonneg (ha0 (2 * k)) (ha0 (2 * k + 1))
      show (a (2 * k) + a (2 * k + 1)) / 2 ≥ 0
      linarith [hnn]⟩
  have hle : Filter.liminf (fun k => (a (2 * k) + a (2 * k + 1)) / 2)
      atTop ≤ L / 2 :=
    Filter.liminf_le_of_le hbound (fun b hb => by
      by_contra hblt
      push_neg at hblt
      obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hb).exists
      linarith [hk1, hk2, hblt])
  rw [hlim] at hle
  linarith [hL, hle]

/-- The phi function of delegate (b). -/
noncomputable def phi (a g : ℝ) : ℝ :=
  a * g / (1 - (1 - a) * g)

/-- Pointwise strong-convexity inequality for phi: tangent line at
`mu` plus `a * (1 - a) * (g - mu)^2`. -/
theorem phi_ge_tangent_add {a g mu : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    phi a mu + a / (1 - (1 - a) * mu) ^ 2 * (g - mu)
        + a * (1 - a) * (g - mu) ^ 2
      ≤ phi a g := by
  have hden_g : (0 : ℝ) < 1 - (1 - a) * g := by nlinarith [ha0, ha1, hg0, hg1]
  have hden_mu : (0 : ℝ) < 1 - (1 - a) * mu := by
    nlinarith [ha0, ha1, hmu0, hmu1]
  have hden_g_le : 1 - (1 - a) * g ≤ 1 := by nlinarith [ha1, hg0]
  have hden_mu_le : 1 - (1 - a) * mu ≤ 1 := by nlinarith [ha1, hmu0]
  have hidentity : phi a g
      = phi a mu + a / (1 - (1 - a) * mu) ^ 2 * (g - mu)
        + a * (1 - a) * (g - mu) ^ 2
          / ((1 - (1 - a) * g) * (1 - (1 - a) * mu) ^ 2) := by
    have hne_g' : (1 - g + g * a) ≠ 0 :=
      fun h => ne_of_gt hden_g (by linear_combination h)
    unfold phi
    field_simp [ne_of_gt hden_g, ne_of_gt hden_mu,
      pow_ne_zero 2 (ne_of_gt hden_mu),
      mul_ne_zero (ne_of_gt hden_g) (pow_ne_zero 2 (ne_of_gt hden_mu))]
    linear_combination (a * mu ^ 2 + g - mu ^ 2)
      * inv_mul_cancel₀ hne_g'
  rw [hidentity]
  have hfrac : a * (1 - a) * (g - mu) ^ 2
      ≤ a * (1 - a) * (g - mu) ^ 2
        / ((1 - (1 - a) * g) * (1 - (1 - a) * mu) ^ 2) := by
    have hnum : (0 : ℝ) ≤ a * (1 - a) * (g - mu) ^ 2 := by
      positivity
    have hden_pos : (0 : ℝ)
        < (1 - (1 - a) * g) * (1 - (1 - a) * mu) ^ 2 := by positivity
    have hden_le : (1 - (1 - a) * g) * (1 - (1 - a) * mu) ^ 2 ≤ 1 := by
      have h1 : (1 - (1 - a) * mu) ^ 2 ≤ 1 := by
        nlinarith [hden_mu, hden_mu_le]
      nlinarith [hden_g, hden_g_le, h1, sq_nonneg (1 - (1 - a) * mu)]
    rw [le_div_iff₀ hden_pos]
    nlinarith [hnum, hden_le, hden_pos]
  linarith [hfrac]

/-- Phi Jensen-variance form (delegate (b)): average of phi over a
finite family in `[0,1]` is at least phi of the average plus
`a * (1 - a) * Var`. -/
theorem avg_phi_ge {ι : Type*} [Fintype ι] [Nonempty ι] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {g : ι → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) :
    phi a ((∑ i, g i) / Fintype.card ι)
        + a * (1 - a)
          * ((∑ i, (g i - (∑ j, g j) / Fintype.card ι) ^ 2)
            / Fintype.card ι)
      ≤ (∑ i, phi a (g i)) / Fintype.card ι := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set mu : ℝ := (∑ i, g i) / n with hmu
  have hn0 : (0 : ℝ) < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  have hmu0 : 0 ≤ mu := by
    rw [hmu]
    apply div_nonneg _ (le_of_lt hn0)
    exact Finset.sum_nonneg (fun i _ => hg0 i)
  have hmu1 : mu ≤ 1 := by
    rw [hmu, div_le_one hn0]
    calc ∑ i, g i ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hg1 i)
      _ = n := by simp [hn]
  have hpoint : ∀ i : ι, phi a mu
        + a / (1 - (1 - a) * mu) ^ 2 * (g i - mu)
        + a * (1 - a) * (g i - mu) ^ 2
      ≤ phi a (g i) :=
    fun i => phi_ge_tangent_add ha0 ha1 (hg0 i) (hg1 i) hmu0 hmu1
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hconst : ∑ _i : ι, phi a mu = n * phi a mu := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  have hlin : ∑ i : ι, a / (1 - (1 - a) * mu) ^ 2 * (g i - mu) = 0 := by
    rw [← Finset.mul_sum]
    have hsum_mu : ∑ i : ι, (g i - mu) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hn]
      have hdiv : n * ((∑ i, g i) / n) = ∑ i, g i := by
        field_simp [ne_of_gt hn0]
      rw [hmu, hdiv, sub_self]
    rw [hsum_mu, mul_zero]
  have hvar : ∑ i : ι, a * (1 - a) * (g i - mu) ^ 2
      = a * (1 - a) * ∑ i : ι, (g i - mu) ^ 2 := by
    rw [Finset.mul_sum]
  rw [hconst, hlin, hvar] at hsum
  rw [le_div_iff₀ hn0]
  have hgoal : (phi a mu + a * (1 - a)
        * ((∑ i, (g i - mu) ^ 2) / n)) * n
      = n * phi a mu + a * (1 - a) * ∑ i, (g i - mu) ^ 2 := by
    field_simp [ne_of_gt hn0]
  rw [hgoal]
  linarith [hsum]

#print axioms pair_product_le_exp_of_eventually
#print axioms pair_product_tendsto_zero
#print axioms eventually_pair_sum_of_liminf_pos
#print axioms phi_ge_tangent_add
#print axioms avg_phi_ge

end CollatzConjecture.LiminfPairProduct
