import Collatz.Community.Ledger.PacketPriceShiftAux

/-!
# anton's shifted linear form (4), no moving coefficients, from `SubspaceHyp`

Mathematics: anton (n-0cc5c6763d, §3, equation (4)), checked by joshuaalsalihi
(n-e761b10615). Lean: lean-184, following lean-183's plan.

`shifted`: along an ultrafilter `F` on `ℕ` and a scale `L → ∞`, let `u_j = 2^{a_j} 3^{b_j}`
(`|a_j|, |b_j| ≤ A L`), integers `1 ≤ Y_i ≤ e^{AL}` with one constant generator `Y_{i₁} ≡ 1`
and `Y_{i₀} → ∞`, fixed rationals `c_j`, and
`Z = Y_{i₀} + ∑_j c_j u_j Y_{idx j}` with every term (`c_j ≠ 0`) at most
`e^{-ε₀ L} Y_{i₀}`. Then for every `ε > 0`, eventually `e^{-εL} ≤ |Z|_2 ∏_i Y_i`.

Proof (lean-183's plan): limits `λ`; a box radius `R` with `N(R) ≤ (1+θ) N(R-1)`; an
independent set `T₀` of `N(R-1)` units; the greedy basis `B` of the generators
`Y_i U^t` (`t ∈ [-R,R]^k`) by real size, containing the starting coordinates
`Y_{i₀} U^t` (`t ∈ T₀`, hypothesis from `level_indep`); the triangular replacement
`Y_{i₀} U^t ↦ Z U^t` at the place `2`; one `SubspaceHyp` call. The product of the forms is
`≤ (∏ Y_i)^{N(R)} |Z|_2^{N(R-1)} ≤ e^{-εL/2}` under the violation, while the height is
`e^{O(L)}`; a hyperplane holding eventually contradicts the independence of `B`.

Relative to `SubspaceHyp` (explicit hypothesis, NOT an axiom). No sorry, no native_decide.
-/

noncomputable section
open Filter Topology Submodule
open scoped BigOperators

namespace PacketWindow
namespace Price

open Setup

set_option maxHeartbeats 4000000 in
/-- **anton's (4)**, our form. Relative to `SubspaceHyp`. -/
theorem shifted (hsub : SubspaceHyp) (F : Ultrafilter ℕ) {L : ℕ → ℝ}
    (hL : Tendsto L (F : Filter ℕ) atTop) {k m : ℕ} (a b : Fin k → ℕ → ℤ) (A : ℝ)
    (hab : ∀ᶠ n in (F : Filter ℕ), ∀ j, |(a j n : ℝ)| ≤ A * L n ∧ |(b j n : ℝ)| ≤ A * L n)
    (Y : Fin m → ℕ → ℤ) (hY1 : ∀ i n, 1 ≤ Y i n)
    (hYA : ∀ᶠ n in (F : Filter ℕ), ∀ i, (Y i n : ℝ) ≤ Real.exp (A * L n))
    (i0 i1 : Fin m) (hi1 : ∀ n, Y i1 n = 1)
    (hi0 : Tendsto (fun n => Y i0 n) (F : Filter ℕ) atTop)
    (idx : Fin k → Fin m) (c : Fin k → ℚ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hsmall : ∀ j, c j ≠ 0 → ∀ᶠ n in (F : Filter ℕ),
      ((u23 (a j n) (b j n) : ℚ) : ℝ) * (Y (idx j) n : ℝ) ≤
        Real.exp (-(ε₀ * L n)) * (Y i0 n : ℝ))
    (Z : ℕ → ℚ)
    (hZ : ∀ᶠ n in (F : Filter ℕ),
      Z n = (Y i0 n : ℚ) + ∑ j, c j * (u23 (a j n) (b j n) * (Y (idx j) n : ℚ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in (F : Filter ℕ),
      Real.exp (-(ε * L n)) ≤ (((padicNorm 2 (Z n)) : ℚ) : ℝ) * ∏ i, (Y i n : ℝ) := by
  classical
  by_contra hcon
  have hbad := Ultrafilter.eventually_not.mpr hcon
  simp only [not_le] at hbad
  have hL0 : ∀ᶠ n in (F : Filter ℕ), 0 ≤ L n := hL.eventually (eventually_ge_atTop 0)
  -- 1. limits
  obtain ⟨lY, lu, hlim⟩ := exists_lams F hL a b A hab Y hY1 hYA
  set lam : Fin m × (Fin k → ℤ) → ℝ := fun p => lY p.1 + ∑ j, (p.2 j : ℝ) * lu j with hlamdef
  have hlim' : ∀ p, Tendsto (fun n => Real.log |((gf Y a b p n : ℚ) : ℝ)| / L n)
      (F : Filter ℕ) (𝓝 (lam p)) := hlim
  have hlamsmall : ∀ j, c j ≠ 0 → ∀ t,
      lam (idx j, t + Pi.single j 1) ≤ lam (i0, t) - ε₀ := by
    intro j hj t
    have hev : ∀ᶠ n in (F : Filter ℕ),
        Real.log |((gf Y a b (idx j, t + Pi.single j 1) n : ℚ) : ℝ)| / L n ≤
          Real.log |((gf Y a b (i0, t) n : ℚ) : ℝ)| / L n - ε₀ := by
      filter_upwards [hsmall j hj, hL.eventually (eventually_gt_atTop 0)] with n hn hl
      have hU : 0 < |((Uf a b t n : ℚ) : ℝ)| :=
        abs_pos.mpr (by exact_mod_cast Uf_ne a b t n)
      have hYi : (0 : ℝ) < (Y i0 n : ℝ) := by
        have := hY1 i0 n; exact_mod_cast (show 0 < Y i0 n by omega)
      have hYj : (0 : ℝ) < (Y (idx j) n : ℝ) := by
        have := hY1 (idx j) n; exact_mod_cast (show 0 < Y (idx j) n by omega)
      have e1 : |((gf Y a b (idx j, t + Pi.single j 1) n : ℚ) : ℝ)| =
          (((u23 (a j n) (b j n) : ℚ) : ℝ) * (Y (idx j) n : ℝ)) * |((Uf a b t n : ℚ) : ℝ)| := by
        simp only [gf, Uf_add_single, Rat.cast_mul, abs_mul, Rat.cast_intCast, abs_of_pos hYj,
          abs_of_pos (show (0 : ℝ) < ((u23 (a j n) (b j n) : ℚ) : ℝ) by
            exact_mod_cast u23_pos _ _)]
        ring
      have e2 : |((gf Y a b (i0, t) n : ℚ) : ℝ)| = (Y i0 n : ℝ) * |((Uf a b t n : ℚ) : ℝ)| := by
        simp only [gf, Rat.cast_mul, abs_mul, Rat.cast_intCast, abs_of_pos hYi]
      have hle : |((gf Y a b (idx j, t + Pi.single j 1) n : ℚ) : ℝ)| ≤
          Real.exp (-(ε₀ * L n)) * |((gf Y a b (i0, t) n : ℚ) : ℝ)| := by
        rw [e1, e2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hn hU.le
      have hpos : 0 < |((gf Y a b (idx j, t + Pi.single j 1) n : ℚ) : ℝ)| :=
        abs_pos.mpr (by exact_mod_cast gf_ne Y hY1 a b _ n)
      have hpos2 : 0 < |((gf Y a b (i0, t) n : ℚ) : ℝ)| :=
        abs_pos.mpr (by exact_mod_cast gf_ne Y hY1 a b _ n)
      have hlog := Real.log_le_log hpos hle
      rw [Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp] at hlog
      rw [le_sub_iff_add_le, div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
      linarith
    exact le_of_tendsto_of_tendsto (hlim' _) ((hlim' _).sub_const ε₀) hev
  -- 2. the box radius
  set M : ℝ := m * |A| with hMdef
  have hM : 0 ≤ M := by positivity
  set θ : ℝ := ε / (2 * (M + 1)) with hθdef
  have hθ : 0 < θ := by positivity
  have hMθ : M * θ ≤ ε / 2 := by
    rw [hθdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨R, hR1, hRθ⟩ := exists_small_step (Nbox F a b) k (Nbox_pos F a b 0) (Nbox_le F a b)
    θ hθ
  -- 3. the starting units
  obtain ⟨T0, hT0box, hT0ind, hT0card⟩ := exists_T0 F a b (R - 1)
  set S : Finset (Fin m × (Fin k → ℤ)) := Finset.univ ×ˢ box k R with hSdef
  set g := gG F Y a b with hgdef
  set G : Finset (Germ (F : Filter ℕ) ℚ) := S.image g with hGdef
  set w := wt S g lam with hwdef
  set Rs : Set (Germ (F : Filter ℕ) ℚ) := (fun t => g (i0, t)) '' (T0 : Set (Fin k → ℤ))
    with hRsdef
  have hT0S : ∀ t ∈ T0, (i0, t) ∈ S := fun t ht =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, box_mono (Nat.sub_le R 1) (hT0box ht)⟩
  have hRsG : Rs ⊆ (G : Set _) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hGdef, Finset.coe_image]
    exact ⟨_, hT0S t ht, rfl⟩
  have hinj : ∀ p ∈ S, ∀ q ∈ S, g p = g q → lam p = lam q :=
    fun p _ q _ hpq => lam_unique F _ _ hpq (hlim' p) (hlim' q)
  have hwe : ∀ p ∈ S, w (g p) = lam p := fun p hp => wt_eq S g lam hinj hp
  have hginj : ∀ t ∈ T0, ∀ t' ∈ T0, g (i0, t) = g (i0, t') → t = t' := by
    intro t ht t' ht' h
    apply hT0ind.injOn (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr ht')
    simp only [uG]
    rw [Germ.coe_eq]
    filter_upwards [Germ.coe_eq.mp h] with n hn
    simp only [gf] at hn
    have hY0 : (Y i0 n : ℚ) ≠ 0 := by
      have := hY1 i0 n; exact_mod_cast (show Y i0 n ≠ 0 by omega)
    exact mul_left_cancel₀ hY0 hn
  -- 4. greedy basis
  obtain ⟨B, hBG, hRB, hBind, hGB, hbelow⟩ := greedy (K := ℚ) w G Rs hRsG
    (greedy_hyp hsub F hL a b A hab Y hY1 i0 S lam hlim' T0 hT0S hT0ind)
  have hBfin : B.Finite := G.finite_toSet.subset hBG
  set Bf := hBfin.toFinset with hBfdef
  have hBfc : (Bf : Set (Germ (F : Filter ℕ) ℚ)) = B := hBfin.coe_toFinset
  have hBind' : LinearIndepOn ℚ id (Bf : Set (Germ (F : Filter ℕ) ℚ)) := by rw [hBfc]; exact hBind
  have hBG' : ∀ v ∈ Bf, v ∈ G := fun v hv => by
    have : v ∈ (Bf : Set _) := hv
    rw [hBfc] at this
    exact Finset.mem_coe.mp (hBG this)
  -- 5. triangular replacement
  let μ : Germ (F : Filter ℕ) ℚ → Germ (F : Filter ℕ) ℚ := fun v =>
    if h : ∃ t ∈ T0, g (i0, t) = v then
      ((fun n => Z n * Uf a b h.choose n : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) else v
  have hμval : ∀ t ∈ T0, μ (g (i0, t)) =
      ((fun n => Z n * Uf a b t n : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) := by
    intro t ht
    have h : ∃ t' ∈ T0, g (i0, t') = g (i0, t) := ⟨t, ht, rfl⟩
    have hct : h.choose = t := hginj _ h.choose_spec.1 _ ht h.choose_spec.2
    simp only [μ, dif_pos h, hct]
  have hμ : ∀ r ∈ Rs, r ∈ Bf → μ r - r ∈ span ℚ (below w (Bf : Set _) (w r)) := by
    rintro _ ⟨t, ht, rfl⟩ -
    have hwr : w (g (i0, t)) = lam (i0, t) := hwe _ (hT0S t ht)
    have hdiff : μ (g (i0, t)) - g (i0, t) = ∑ j, c j • g (idx j, t + Pi.single j 1) := by
      rw [hμval t ht]
      simp only [hgdef, gG]
      rw [germ_sum, ← Germ.coe_sub, Germ.coe_eq]
      filter_upwards [hZ] with n hn
      simp only [Pi.sub_apply]
      rw [hn]
      simp only [gf, Uf_add_single]
      rw [add_mul, add_sub_cancel_left, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdiff, hBfc]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : c j = 0
    · rw [hj, zero_smul]; exact zero_mem _
    · apply smul_mem
      apply hbelow
      apply subset_span
      have hmem : (idx j, t + Pi.single j 1) ∈ S :=
        Finset.mem_product.mpr ⟨Finset.mem_univ _, add_single_mem_box hR1 (hT0box ht) j⟩
      refine ⟨?_, ?_⟩
      · rw [hGdef, Finset.coe_image]; exact ⟨_, hmem, rfl⟩
      · rw [hwr, hwe _ hmem]
        have := hlamsmall j hj t
        linarith
  have htri := tri (K := ℚ) w Bf hBind' Rs μ hμ
  -- 6. the Subspace call
  let ι := ↥(Bf : Set (Germ (F : Filter ℕ) ℚ))
  let pre : Germ (F : Filter ℕ) ℚ → Fin m × (Fin k → ℤ) := fun v =>
    if h : ∃ t ∈ T0, g (i0, t) = v then (i0, h.choose)
    else if h' : ∃ p ∈ S, g p = v then h'.choose else (i0, 0)
  have hpre : ∀ v ∈ G, g (pre v) = v ∧ pre v ∈ S := by
    intro v hv
    by_cases h : ∃ t ∈ T0, g (i0, t) = v
    · simp only [pre, dif_pos h]
      exact ⟨h.choose_spec.2, hT0S _ h.choose_spec.1⟩
    · have h' : ∃ p ∈ S, g p = v := by
        rw [hGdef, Finset.mem_image] at hv; exact hv
      simp only [pre, dif_neg h, dif_pos h']
      exact ⟨h'.choose_spec.2, h'.choose_spec.1⟩
  have hpreRs : ∀ t ∈ T0, pre (g (i0, t)) = (i0, t) := by
    intro t ht
    have h : ∃ t' ∈ T0, g (i0, t') = g (i0, t) := ⟨t, ht, rfl⟩
    simp only [pre, dif_pos h, hginj _ h.choose_spec.1 _ ht h.choose_spec.2]
  have hκG : ∀ κ : ι, (κ : Germ (F : Filter ℕ) ℚ) ∈ G := fun κ => hBG' _ κ.2
  have hgpre : ∀ κ : ι, g (pre κ) = κ := fun κ => (hpre _ (hκG κ)).1
  have hpreS : ∀ κ : ι, pre κ ∈ S := fun κ => (hpre _ (hκG κ)).2
  have hprebox : ∀ κ : ι, (pre κ).2 ∈ box k R := fun κ =>
    (Finset.mem_product.mp (hpreS κ)).2
  let x : ℕ → ι → ℚ := fun n κ => gf Y a b (pre κ) n
  let φ : ι → ℕ → ℚ := fun κ n =>
    if (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs then Z n * Uf a b (pre κ).2 n else gf Y a b (pre κ) n
  let fam : ι → Germ (F : Filter ℕ) ℚ := fun κ =>
    if (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs then μ κ else κ
  have hfamφ : ∀ κ : ι, fam κ = ((φ κ : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) := by
    intro κ
    by_cases hR : (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs
    · obtain ⟨t, ht, hκt⟩ := id hR
      simp only [fam, φ, if_pos hR]
      rw [← hκt, hμval t ht, hpreRs t ht]
    · simp only [fam, φ, if_neg hR]
      conv_lhs => rw [← hgpre κ]
      rfl
  have hfam_span : ∀ κ : ι, fam κ ∈ span ℚ (Set.range (fun κ' : ι => (κ' : Germ (F : Filter ℕ) ℚ))) := by
    intro κ
    rw [Subtype.range_coe]
    by_cases hR : (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs
    · simp only [fam, if_pos hR]
      have h1 := hμ _ hR κ.2
      have h2 : span ℚ (below w (Bf : Set _) (w κ)) ≤ span ℚ (Bf : Set _) :=
        span_mono (below_subset w _ _)
      have := add_mem (h2 h1) (subset_span κ.2 : (κ : Germ (F : Filter ℕ) ℚ) ∈ span ℚ (Bf : Set _))
      simpa using this
    · simp only [fam, if_neg hR]
      exact subset_span κ.2
  choose Mx hMx using fun κ => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hfam_span κ)
  have htri' : LinearIndependent ℚ fam := htri
  have hMind : LinearIndependent ℚ Mx := by
    have hcomp : (Fintype.linearCombination ℚ (fun κ : ι => (κ : Germ (F : Filter ℕ) ℚ))) ∘ Mx
        = fam := by
      funext bb
      rw [Function.comp_apply, Fintype.linearCombination_apply]
      exact hMx bb
    exact LinearIndependent.of_comp _ (hcomp ▸ htri')
  have hform : ∀ᶠ n in (F : Filter ℕ), ∀ b : ι, ∑ κ, Mx b κ * x n κ = φ b n := by
    refine Filter.eventually_all.mpr fun bb => ?_
    have h := hMx bb
    rw [hfamφ bb] at h
    have h' : ∑ κ : ι, Mx bb κ • (κ : Germ (F : Filter ℕ) ℚ) =
        ∑ κ : ι, Mx bb κ • ((gf Y a b (pre κ) : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) := by
      refine Finset.sum_congr rfl fun κ _ => ?_
      exact congrArg _ (hgpre κ).symm
    rw [h', germ_sum, Germ.coe_eq] at h
    exact h
  -- the count of replaced coordinates
  have hcardR : (Finset.univ.filter (fun κ : ι => (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs)).card =
      Nbox F a b (R - 1) := by
    rw [← hT0card]
    refine Finset.card_nbij (s := Finset.univ.filter (fun κ : ι => (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs))
      (t := T0) (fun κ => (pre κ).2) ?_ ?_ ?_
    · intro κ hκ
      have hR : (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs := (Finset.mem_filter.mp hκ).2
      obtain ⟨t, ht, hκt⟩ := hR
      show (pre κ).2 ∈ T0
      rw [← hκt, hpreRs t ht]; exact ht
    · intro κ hκ κ' hκ' he
      have hR : (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs := (Finset.mem_filter.mp hκ).2
      have hR' : (κ' : Germ (F : Filter ℕ) ℚ) ∈ Rs := (Finset.mem_filter.mp hκ').2
      obtain ⟨t, ht, hκt⟩ := hR
      obtain ⟨t', ht', hκt'⟩ := hR'
      simp only at he
      rw [← hκt, hpreRs t ht, ← hκt', hpreRs t' ht'] at he
      apply Subtype.ext
      rw [← hκt, ← hκt']
      simp only at he
      rw [he]
    · intro t ht
      have hmem : g (i0, t) ∈ (Bf : Set _) := by rw [hBfc]; exact hRB ⟨t, ht, rfl⟩
      refine ⟨⟨g (i0, t), hmem⟩, ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨t, ht, rfl⟩
      · show (pre (g (i0, t))).2 = t
        rw [hpreRs t ht]
  have hcount : ∀ i, (Finset.univ.filter (fun κ : ι => (pre κ).1 = i)).card ≤ Nbox F a b R :=
    count_le F a b Y (fun κ : ι => (κ : Germ (F : Filter ℕ) ℚ)) hBind' (fun κ => pre κ)
      hgpre R hprebox
  -- card ≥ 2
  have hcard : 2 ≤ Fintype.card ι := by
    have hp := pair_indep F a b Y i0 i1 hi1 hi0
    have h2 := finrank_span_eq_card hp
    have hle : span ℚ (Set.range ![g (i1, 0), g (i0, 0)]) ≤ span ℚ (Bf : Set _) := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      have hmem : ∀ p ∈ S, g p ∈ span ℚ (Bf : Set _) := by
        intro p hp
        rw [hBfc]
        apply hGB
        rw [hGdef, Finset.coe_image]; exact ⟨p, hp, rfl⟩
      fin_cases i
      · exact hmem _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, zero_mem_box k R⟩)
      · exact hmem _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, zero_mem_box k R⟩)
    have h3 := Submodule.finrank_mono hle
    have h4 := finrank_image_eq id Bf (by simpa using hBind')
    rw [Set.image_id] at h4
    rw [h2, h4, Fintype.card_fin] at h3
    simpa [ι] using h3
  -- forms
  let Linf : ι → ι → ℚ := fun κ => Pi.single κ 1
  let Lp : ℕ → ι → ι → ℚ := fun p => if p = 2 then Mx else Linf
  have hLinf : LinearIndependent ℚ Linf := by
    convert (Pi.basisFun ℚ ι).linearIndependent using 1
    funext κ; simp [Linf, Pi.basisFun_apply]
  have hLp : ∀ p ∈ ({2, 3} : Finset ℕ), LinearIndependent ℚ (Lp p) := by
    intro p _
    by_cases hp : p = 2
    · simp only [Lp, if_pos hp]; exact hMind
    · simp only [Lp, if_neg hp]; exact hLinf
  -- height constant
  set K0 : ℝ := |A| + 3 * k * R * |A| with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  set Kh : ℝ := 6 * Fintype.card ι * K0 with hKh
  have hKh0 : 0 ≤ Kh := by positivity
  set ε' : ℝ := ε / (4 * (Kh + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨Λ, hΛ0, hΛ⟩ := hsub ι hcard {2, 3}
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num) Linf Lp hLinf hLp ε' hε'
  have hev : ∀ᶠ n in (F : Filter ℕ), ∃ l ∈ Λ, ∑ i, l i * x n i = 0 := by
    filter_upwards [hbad, hform, hab, hYA, hL0] with n hbn hfn habn hYn hl
    apply hΛ (x n)
    · intro κ q hq hqS
      have hq2 : q ≠ 2 := fun h => hqS (by simp [h])
      have hq3 : q ≠ 3 := fun h => hqS (by simp [h])
      haveI := Fact.mk hq
      simp only [x, gf, Uf, padicNorm.mul, pnq hq hq2 hq3, mul_one]
      exact padicNorm.of_int _
    · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hdot1 : ∀ κ, ∑ i, Linf κ i * x n i = x n κ := by
        intro κ; simp [Linf, Pi.single_apply]
      have hdot2 : ∀ κ, ∑ i, Lp 2 κ i * x n i = φ κ n := by
        intro κ; simp only [Lp, if_pos rfl]; exact hfn κ
      have hdot3 : ∀ κ, ∑ i, Lp 3 κ i * x n i = x n κ := by
        intro κ; simp only [Lp, show (3 : ℕ) ≠ 2 by norm_num, if_false]; exact hdot1 κ
      rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
      simp only [hdot1, hdot2, hdot3]
      -- per-coordinate bound
      set z : ℝ := (((padicNorm 2 (Z n)) : ℚ) : ℝ) with hz
      have hz0 : 0 ≤ z := pn_nonneg' _ _
      have hper : ∀ κ : ι, |((x n κ : ℚ) : ℝ)| * (((padicNorm 3 (x n κ)) : ℚ) : ℝ) *
          (((padicNorm 2 (φ κ n)) : ℚ) : ℝ) ≤
            (Y (pre κ).1 n : ℝ) * (if (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs then z else 1) := by
        intro κ
        by_cases hR : (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs
        · obtain ⟨t, ht, hκt⟩ := id hR
          have hpk : pre κ = (i0, t) := by rw [← hκt, hpreRs t ht]
          simp only [φ, x, if_pos hR, gf, Uf]
          rw [hpk]
          exact place_bound _ (hY1 i0 n) (Z n) _ _
        · simp only [φ, x, if_neg hR, gf, Uf, mul_one]
          refine (place_bound _ (hY1 _ n) (Y (pre κ).1 n : ℚ) _ _).trans ?_
          have := pn_int_le 2 (Y (pre κ).1 n)
          have hY0 : (0 : ℝ) ≤ (Y (pre κ).1 n : ℝ) := by
            have := hY1 (pre κ).1 n; exact_mod_cast (show 0 ≤ Y (pre κ).1 n by omega)
          simpa using mul_le_mul_of_nonneg_left this hY0
      have hprod1 : (∏ κ, |((x n κ : ℚ) : ℝ)|) * ((∏ κ, (((padicNorm 2 (φ κ n)) : ℚ) : ℝ)) *
          ∏ κ, (((padicNorm 3 (x n κ)) : ℚ) : ℝ)) ≤
            (∏ κ : ι, (Y (pre κ).1 n : ℝ)) * z ^ Nbox F a b (R - 1) := by
        calc _ = ∏ κ, (|((x n κ : ℚ) : ℝ)| * (((padicNorm 3 (x n κ)) : ℚ) : ℝ) *
              (((padicNorm 2 (φ κ n)) : ℚ) : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
          _ ≤ ∏ κ : ι, ((Y (pre κ).1 n : ℝ) *
              (if (κ : Germ (F : Filter ℕ) ℚ) ∈ Rs then z else 1)) :=
              Finset.prod_le_prod₀ (fun κ _ => mul_nonneg (mul_nonneg (abs_nonneg _)
                (pn_nonneg' _ _)) (pn_nonneg' _ _)) fun κ _ => hper κ
          _ = _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
                Finset.prod_const, hcardR]
      -- the product of the `Y`
      set Q : ℝ := ∏ i, (Y i n : ℝ) with hQ
      have hY1r : ∀ i, (1 : ℝ) ≤ (Y i n : ℝ) := fun i => by exact_mod_cast hY1 i n
      have hQ1 : 1 ≤ Q := Finset.one_le_prod₀ fun i _ => hY1r i
      have hQM : Q ≤ Real.exp (M * L n) := by
        calc Q ≤ ∏ _i : Fin m, Real.exp (|A| * L n) :=
              Finset.prod_le_prod₀ (fun i _ => by linarith [hY1r i]) fun i _ =>
                (hYn i).trans (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_right (le_abs_self A) hl))
          _ = _ := by
              rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ, Fintype.card_fin,
                hMdef]; ring_nf
      have hfib := prod_fiber_le (fun κ : ι => (pre κ).1) (fun i => (Y i n : ℝ)) hY1r
        (Nbox F a b R) hcount
      have hfa := final_arith Q z ε M θ (L n) (Nbox F a b (R - 1)) (Nbox F a b R) hQ1 hQM hz0
        (by rw [mul_comm]; exact hbn.le) (Nbox_pos F a b _) (Nbox_mono F a b (Nat.sub_le R 1))
        hRθ hMθ hM hl hε
      have hprod2 : (∏ κ, |((x n κ : ℚ) : ℝ)|) * ((∏ κ, (((padicNorm 2 (φ κ n)) : ℚ) : ℝ)) *
          ∏ κ, (((padicNorm 3 (x n κ)) : ℚ) : ℝ)) ≤ Real.exp (-(ε / 2 * L n)) :=
        hprod1.trans ((mul_le_mul_of_nonneg_right hfib (pow_nonneg hz0 _)).trans hfa)
      refine hprod2.trans ?_
      -- height
      have hH : Hbig {2, 3} (x n) ≤ Real.exp (Kh * L n) := by
        have hK0L : 0 ≤ K0 * L n := mul_nonneg hK0 hl
        refine (hbig_le (x n) (fun κ => Y (pre κ).1 n)
          (fun κ => ∑ j, (pre κ).2 j * a j n) (fun κ => ∑ j, (pre κ).2 j * b j n)
          (fun κ => rfl) (K0 * L n) hK0L ?_ ?_).trans (le_of_eq ?_)
        · intro κ
          have hY0 : (0 : ℝ) ≤ (Y (pre κ).1 n : ℝ) := by linarith [hY1r (pre κ).1]
          rw [abs_of_nonneg hY0]
          refine (hYn _).trans (Real.exp_le_exp.mpr ?_)
          have : A * L n ≤ |A| * L n := mul_le_mul_of_nonneg_right (le_abs_self A) hl
          have : 0 ≤ 3 * k * R * |A| * L n := by positivity
          rw [hK0def]; nlinarith
        · intro κ
          have hAL : 0 ≤ |A| * L n := by positivity
          have h1 := abs_sum_box_le (hprebox κ) (fun j => a j n) (|A| * L n) hAL
            fun j => (habn j).1.trans (mul_le_mul_of_nonneg_right (le_abs_self A) hl)
          have h2 := abs_sum_box_le (hprebox κ) (fun j => b j n) (|A| * L n) hAL
            fun j => (habn j).2.trans (mul_le_mul_of_nonneg_right (le_abs_self A) hl)
          have : 0 ≤ |A| * L n := hAL
          rw [hK0def]; nlinarith
        · rw [hKh]; ring_nf
      have hH1 : 1 ≤ Hbig {2, 3} (x n) := by
        unfold Hbig
        apply one_le_mul_of_one_le_of_one_le
        · exact Finset.one_le_prod₀ fun _ _ => le_max_left _ _
        · exact Finset.one_le_prod₀ fun _ _ => Finset.one_le_prod₀ fun _ _ => le_max_left _ _
      have hr : Real.exp (Kh * L n) ^ (-ε') ≤ Hbig {2, 3} (x n) ^ (-ε') :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hH (by linarith)
      refine le_trans ?_ hr
      rw [← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have hεb : ε' * Kh ≤ ε / 4 := by
        rw [hε'def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hεb hl]
  obtain ⟨l, hl, hlev⟩ := exists_eventually_of_finset F Λ _ hev
  apply hΛ0 l hl
  have hsum0 : ∑ κ : ι, l κ • (κ : Germ (F : Filter ℕ) ℚ) = 0 := by
    have h' : ∑ κ : ι, l κ • (κ : Germ (F : Filter ℕ) ℚ) =
        ∑ κ : ι, l κ • ((gf Y a b (pre κ) : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) := by
      refine Finset.sum_congr rfl fun κ _ => ?_
      exact congrArg _ (hgpre κ).symm
    rw [h', germ_sum, germ_eq_zero_iff]
    exact hlev
  have hBli : LinearIndependent ℚ (fun κ : ι => (κ : Germ (F : Filter ℕ) ℚ)) := hBind'
  funext κ
  exact (Fintype.linearIndependent_iff.mp hBli) l hsum0 κ

end Price
end PacketWindow

end
