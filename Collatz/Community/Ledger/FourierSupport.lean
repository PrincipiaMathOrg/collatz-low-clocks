import Mathlib
import Collatz.Community.Ledger.FourierIdentity

/-!
# Fourier support clause

Support clause of `lean-763c3b593845` (see `FourierIdentity` for the
identity clause): an `L²` function on the circle `AddCircle LL`
(`LL = log 3`) vanishing a.e. on the arc `Ioo bb LL` (`bb = log 2`) and
not a.e. zero on `Ioo 0 bb` has infinitely many nonzero Fourier
coefficients.  Proved via `L²` Fourier uniqueness (`fourierBasis`,
`hasSum_fourier_series_L2`), finite Fourier support forcing equality
a.e. with a trigonometric polynomial, and a polynomial-roots argument
on the arc.

The `L²` hypothesis is the interface used here: the intended instance
`f_per` from `n-084385a5ae` is bounded measurable on a finite measure
space, hence in `L²`; the purely `L¹` statement is not asserted.
Neither row-314 callback is discharged; Collatz is not proved.
-/

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace FourierSupport

variable {T : ℝ} [Fact (0 < T)]

lemma fourier_one_injective : Function.Injective (fun x : AddCircle T => fourier 1 x) := by
  intro x y h
  change fourier 1 x = fourier 1 y at h
  rw [fourier_one, fourier_one] at h
  have hT : (0 : ℝ) < T := Fact.out
  exact AddCircle.injective_toCircle hT.ne' (Circle.coe_inj.mp h)

lemma fourier_eq_pow (k : ℤ) (x : AddCircle T) : fourier k x = (fourier 1 x) ^ k := by
  have hn : ‖fourier 1 x‖ = 1 := by
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hw : fourier 1 x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hnat : ∀ n : ℕ, fourier (n : ℤ) x = (fourier 1 x) ^ (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [hcast, fourier_add, ih, zpow_add_one₀ hw]
  rcases k with n | n
  · exact hnat n
  · have hneg : Int.negSucc n = -(((n + 1 : ℕ)) : ℤ) := by simp [Int.negSucc_eq]
    have hconj : conj (fourier 1 x) = (fourier 1 x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      norm_num
    calc fourier (Int.negSucc n) x
        = conj (fourier 1 x) ^ (n + 1) := by
          rw [hneg, fourier_neg, hnat (n + 1), zpow_natCast, map_pow]
      _ = (fourier 1 x) ^ (Int.negSucc n) := by
          rw [hneg, hconj, inv_pow, zpow_neg, zpow_natCast]

lemma lp_eq_zero_of_forall_fourierCoeff_eq_zero (F : Lp ℂ 2 (@AddCircle.haarAddCircle T _))
    (h : ∀ n : ℤ, fourierCoeff F n = 0) : F = 0 := by
  have hs := hasSum_fourier_series_L2 F
  simp only [h, zero_smul] at hs
  exact hs.unique hasSum_zero

lemma ae_finset_sum {ι : Type*} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F G : ι → α → ℂ}
    (h : ∀ k ∈ s, F k =ᵐ[μ] G k) : (∑ k ∈ s, F k) =ᵐ[μ] ∑ k ∈ s, G k := by
  classical
  revert h
  induction s using Finset.induction with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact Filter.EventuallyEq.refl _ _
  | insert a s ha ih =>
    intro h
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

/-- Trigonometric polynomial with coefficients `a k` over the finset `s`. -/
noncomputable def trigPoly (s : Finset ℤ) (a : ℤ → ℂ) : AddCircle T → ℂ :=
  fun x => ∑ k ∈ s, a k * fourier k x

lemma coeFn_sum_fourierLp (s : Finset ℤ) (c : ℤ → ℂ) :
    (⇑(∑ k ∈ s, c k • fourierLp 2 k) : AddCircle T → ℂ)
      =ᵐ[@AddCircle.haarAddCircle T _] trigPoly (T := T) s c := by
  calc (⇑(∑ k ∈ s, c k • fourierLp 2 k) : AddCircle T → ℂ)
      =ᵐ[@AddCircle.haarAddCircle T _] ∑ k ∈ s, (⇑(c k • fourierLp 2 k) : AddCircle T → ℂ) :=
        MeasureTheory.Lp.coeFn_finsetSum s _
    _ =ᵐ[@AddCircle.haarAddCircle T _] ∑ k ∈ s, (fun x : AddCircle T => c k * fourier k x) := by
        apply ae_finset_sum
        intro k _
        refine (MeasureTheory.Lp.coeFn_smul (c k) (fourierLp 2 k)).trans ?_
        filter_upwards [coeFn_fourierLp 2 k] with x hx
        show (c k • ⇑(fourierLp 2 k)) x = c k * fourier k x
        rw [Pi.smul_apply, smul_eq_mul, hx]
    _ =ᵐ[@AddCircle.haarAddCircle T _] trigPoly (T := T) s c := by
        apply Filter.EventuallyEq.of_eq
        funext x
        simp only [trigPoly, Finset.sum_apply]

lemma continuous_trigPoly (s : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (trigPoly (T := T) s a) := by
  show Continuous (fun x : AddCircle T => ∑ k ∈ s, a k * fourier k x)
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul (map_continuous (fourier k))

lemma integrable_fourier (k : ℤ) :
    Integrable (⇑(fourier (T := T) k) : AddCircle T → ℂ) (@AddCircle.haarAddCircle T _) :=
  ((MeasureTheory.Lp.memLp (fourierLp 2 k)).integrable (by norm_num)).congr
    (coeFn_fourierLp 2 k)

lemma fourierCoeff_fourier (k n : ℤ) :
    fourierCoeff (⇑(fourier (T := T) k)) n = if n = k then 1 else 0 := by
  calc fourierCoeff (⇑(fourier (T := T) k)) n
      = fourierCoeff (⇑(fourierLp 2 k)) n :=
        congrFun (fourierCoeff_congr_ae (coeFn_fourierLp 2 k).symm) n
    _ = fourierBasis.repr (fourierLp 2 k) n := (fourierBasis_repr _ _).symm
    _ = ⟪fourierBasis n, fourierLp 2 k⟫_ℂ :=
        fourierBasis.repr_apply_apply _ _
    _ = ⟪fourierLp 2 n, fourierLp 2 k⟫_ℂ := by
        rw [show fourierBasis n = fourierLp 2 n from congrFun coe_fourierBasis n]
    _ = if n = k then 1 else 0 := orthonormal_iff_ite.mp orthonormal_fourier n k

lemma fourierCoeff_trigPoly (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    fourierCoeff (trigPoly (T := T) s a) n = ∑ k ∈ s, a k * (if n = k then 1 else 0) := by
  have hint : ∀ k ∈ s, Integrable (fun x : AddCircle T => a k * fourier k x)
      (@AddCircle.haarAddCircle T _) :=
    fun k _ => (integrable_fourier k).const_mul (a k)
  have hfun : trigPoly (T := T) s a = ∑ k ∈ s, (fun x : AddCircle T => a k * fourier k x) := by
    funext x
    simp only [trigPoly, Finset.sum_apply]
  rw [hfun, fourierCoeff.sum s _ hint, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => by rw [fourierCoeff.const_mul, fourierCoeff_fourier])

lemma ae_comp_coe_Ioo {g h : AddCircle T → ℂ} (heq : g =ᵐ[@AddCircle.haarAddCircle T _] h)
    {t a b : ℝ} (hsub : Set.Ioo a b ⊆ Set.Ioc t (t + T)) :
    (fun x : ℝ => g (x : AddCircle T)) =ᵐ[volume.restrict (Set.Ioo a b)]
      (fun x : ℝ => h (x : AddCircle T)) := by
  have hS : (@AddCircle.haarAddCircle T _) {y | ¬g y = h y} = 0 :=
    MeasureTheory.ae_iff.mp heq
  obtain ⟨N, hSN, hNmeas, hNnull⟩ := MeasureTheory.exists_measurable_superset_of_null hS
  show ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo a b)),
    g (x : AddCircle T) = h (x : AddCircle T)
  rw [MeasureTheory.ae_iff]
  show (volume.restrict (Set.Ioo a b)) {x | ¬g (x : AddCircle T) = h (x : AddCircle T)} = 0
  refine le_antisymm ?_ zero_le
  calc (volume.restrict (Set.Ioo a b)) {x | ¬g (x : AddCircle T) = h (x : AddCircle T)}
      ≤ (volume.restrict (Set.Ioo a b)) (((↑) : ℝ → AddCircle T) ⁻¹' N) :=
        measure_mono (Set.preimage_mono hSN)
    _ = volume ((((↑) : ℝ → AddCircle T) ⁻¹' N) ∩ Set.Ioo a b) :=
        MeasureTheory.Measure.restrict_apply (AddCircle.measurable_mk' hNmeas)
    _ ≤ volume ((((↑) : ℝ → AddCircle T) ⁻¹' N) ∩ Set.Ioc t (t + T)) :=
        measure_mono (Set.inter_subset_inter (Set.Subset.refl _) hsub)
    _ = (volume.restrict (Set.Ioc t (t + T))) (((↑) : ℝ → AddCircle T) ⁻¹' N) :=
        (MeasureTheory.Measure.restrict_apply (AddCircle.measurable_mk' hNmeas)).symm
    _ = volume N :=
        (AddCircle.measurePreserving_mk T t).measure_preimage hNmeas.nullMeasurableSet
    _ = 0 := by
        have hvol : (volume : Measure (AddCircle T)) N
            = ENNReal.ofReal T * (@AddCircle.haarAddCircle T _) N := by
          simp only [AddCircle.volume_eq_smul_haarAddCircle,
            MeasureTheory.Measure.smul_apply, smul_eq_mul]
        rw [hvol, hNnull, mul_zero]

lemma eq_zero_of_continuous_ae {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ}
    (h : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), g x = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) :
    g x₀ = 0 := by
  have hopen : IsOpen {x | ¬g x = 0} := by
    have hset : {x | ¬g x = 0} = g ⁻¹' ({0}ᶜ : Set ℂ) := by
      ext x
      simp [Set.mem_compl_singleton_iff]
    rw [hset]
    exact isOpen_compl_singleton.preimage hg
  have hmeas : MeasurableSet {x | ¬g x = 0} := hopen.measurableSet
  have h0 : volume ({x | ¬g x = 0} ∩ Set.Ioo a b) = 0 := by
    have h2 := MeasureTheory.ae_iff.mp h
    rwa [MeasureTheory.Measure.restrict_apply hmeas] at h2
  by_contra hg0
  have hU : IsOpen (Set.Ioo a b ∩ {x | ¬g x = 0}) := isOpen_Ioo.inter hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ ⟨hx₀, hg0⟩
  have hle : volume (Metric.ball x₀ ε) ≤ volume ({x | ¬g x = 0} ∩ Set.Ioo a b) :=
    measure_mono (fun y hy => ⟨(hball hy).2, (hball hy).1⟩)
  rw [Real.volume_ball, h0] at hle
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (mul_pos two_pos hε))) hle

lemma infinite_support {f : AddCircle T → ℂ} (hf : MemLp f 2 (@AddCircle.haarAddCircle T _))
    {a b c d t₁ t₂ : ℝ}
    (hsub₁ : Set.Ioo a b ⊆ Set.Ioc t₁ (t₁ + T)) (hsub₂ : Set.Ioo c d ⊆ Set.Ioc t₂ (t₂ + T))
    (hsubIco : Set.Ioo a b ⊆ Set.Ico a (a + T)) (hab : a < b)
    (hvan : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo a b)), f (x : AddCircle T) = 0)
    (hnz : ¬ ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo c d)), f (x : AddCircle T) = 0) :
    {n | fourierCoeff f n ≠ 0}.Infinite := by
  classical
  by_contra hinf
  rw [Set.not_infinite] at hinf
  set s₀ := hinf.toFinset with hs₀
  set F : Lp ℂ 2 (@AddCircle.haarAddCircle T _) := hf.toLp f with hF
  set PLp : Lp ℂ 2 (@AddCircle.haarAddCircle T _) :=
    ∑ k ∈ s₀, fourierCoeff f k • fourierLp 2 k with hPLp
  have hmem : ∀ k : ℤ, k ∈ s₀ ↔ fourierCoeff f k ≠ 0 := fun k => Set.Finite.mem_toFinset hinf
  have hcoeffF : ∀ n : ℤ, fourierCoeff (F : AddCircle T → ℂ) n = fourierCoeff f n :=
    fun n => congrFun (fourierCoeff_congr_ae (MeasureTheory.MemLp.coeFn_toLp hf)) n
  have hFint : Integrable (F : AddCircle T → ℂ) (@AddCircle.haarAddCircle T _) :=
    (MeasureTheory.Lp.memLp F).integrable (by norm_num)
  have hPint : Integrable (PLp : AddCircle T → ℂ) (@AddCircle.haarAddCircle T _) :=
    (MeasureTheory.Lp.memLp PLp).integrable (by norm_num)
  have hcoeffP : ∀ n : ℤ, fourierCoeff (PLp : AddCircle T → ℂ) n
      = if n ∈ s₀ then fourierCoeff f n else 0 := by
    intro n
    rw [hPLp, fourierCoeff_congr_ae (coeFn_sum_fourierLp s₀ (fourierCoeff f)),
      fourierCoeff_trigPoly]
    by_cases hn : n ∈ s₀
    · rw [if_pos hn]
      rw [Finset.sum_eq_single n
        (fun k _ hk => by rw [if_neg (fun h => hk h.symm), mul_zero])
        (fun hn' => absurd hn hn')]
      simp
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro k hk
      rw [if_neg (fun h => hn (by rw [h]; exact hk)), mul_zero]
  have h0 : ∀ n : ℤ, fourierCoeff (⇑(F - PLp)) n = 0 := by
    intro n
    rw [fourierCoeff_congr_ae (MeasureTheory.Lp.coeFn_sub F PLp)]
    have hsubfun : ((F : AddCircle T → ℂ) - (PLp : AddCircle T → ℂ))
        = (F : AddCircle T → ℂ) + (-1 : ℂ) • (PLp : AddCircle T → ℂ) := by
      ext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
        sub_eq_add_neg]
    rw [hsubfun, congrFun (fourierCoeff.add hFint
      (((MeasureTheory.Lp.memLp ((-1 : ℂ) • PLp)).integrable (by norm_num)).congr
        (MeasureTheory.Lp.coeFn_smul (-1) PLp))) n,
      Pi.add_apply, fourierCoeff.const_smul, hcoeffF n, hcoeffP n]
    by_cases hn : n ∈ s₀
    · rw [if_pos hn, smul_eq_mul]
      simp
    · have hna : fourierCoeff f n = 0 := by
        by_contra hc
        exact hn ((hmem n).mpr hc)
      rw [if_neg hn, hna]
      simp
  have hFP : F = PLp := sub_eq_zero.mp (lp_eq_zero_of_forall_fourierCoeff_eq_zero (F - PLp) h0)
  have hfP : f =ᵐ[@AddCircle.haarAddCircle T _] trigPoly (T := T) s₀ (fourierCoeff f) := by
    refine (MeasureTheory.MemLp.coeFn_toLp hf).symm.trans ?_
    rw [← hF, hFP, hPLp]
    exact coeFn_sum_fourierLp s₀ (fourierCoeff f)
  have hPvan : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo a b)),
      trigPoly (T := T) s₀ (fourierCoeff f) (x : AddCircle T) = 0 :=
    (ae_comp_coe_Ioo hfP hsub₁).symm.trans hvan
  have hP0 : ∀ x ∈ Set.Ioo a b, trigPoly (T := T) s₀ (fourierCoeff f) (x : AddCircle T) = 0 := by
    intro x hx
    exact eq_zero_of_continuous_ae
      ((continuous_trigPoly s₀ (fourierCoeff f)).comp (AddCircle.continuous_mk' T)) hPvan hx
  set N : ℕ := ∑ k ∈ s₀, k.natAbs with hN
  have hbound : ∀ k ∈ s₀, -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := by
    intro k hk
    have h1 : k.natAbs ≤ N := by
      rw [hN]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le i.natAbs) hk
    have h2 : (k.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1
    rw [Int.natCast_natAbs] at h2
    exact abs_le.mp h2
  set R : Polynomial ℂ :=
    ∑ k ∈ s₀, Polynomial.C (fourierCoeff f k) * Polynomial.X ^ (k + (N : ℤ)).toNat with hRdef
  have heval : ∀ x ∈ Set.Ioo a b, R.eval (fourier 1 (x : AddCircle T)) = 0 := by
    intro x hx
    have hw0 : fourier 1 (x : AddCircle T) ≠ 0 := by
      have hn : ‖fourier 1 (x : AddCircle T)‖ = 1 := by
        rw [fourier_apply]
        exact Circle.norm_coe _
      intro h0z
      rw [h0z, norm_zero] at hn
      norm_num at hn
    have hterm : ∀ k ∈ s₀,
        fourierCoeff f k * (fourier 1 (x : AddCircle T)) ^ ((k + (N : ℤ)).toNat)
          = fourierCoeff f k
            * ((fourier 1 (x : AddCircle T)) ^ (N : ℤ) * (fourier 1 (x : AddCircle T)) ^ k) := by
      intro k hk
      have hnonneg : (0 : ℤ) ≤ k + (N : ℤ) := by
        have h := (hbound k hk).1
        omega
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_add₀ hw0]
      ring
    calc R.eval (fourier 1 (x : AddCircle T))
        = ∑ k ∈ s₀, fourierCoeff f k * (fourier 1 (x : AddCircle T)) ^ ((k + (N : ℤ)).toNat) := by
          rw [hRdef, ← Polynomial.coe_evalRingHom, map_sum]
          exact Finset.sum_congr rfl (fun k _ => by
            simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X])
      _ = ∑ k ∈ s₀, fourierCoeff f k
            * ((fourier 1 (x : AddCircle T)) ^ (N : ℤ) * (fourier 1 (x : AddCircle T)) ^ k) :=
          Finset.sum_congr rfl hterm
      _ = (fourier 1 (x : AddCircle T)) ^ (N : ℤ)
            * ∑ k ∈ s₀, fourierCoeff f k * (fourier 1 (x : AddCircle T)) ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = (fourier 1 (x : AddCircle T)) ^ (N : ℤ)
            * trigPoly (T := T) s₀ (fourierCoeff f) (x : AddCircle T) := by
          congr 1
          rw [show trigPoly (T := T) s₀ (fourierCoeff f) (x : AddCircle T)
              = ∑ k ∈ s₀, fourierCoeff f k * fourier k (x : AddCircle T) from rfl]
          exact Finset.sum_congr rfl (fun k _ => by rw [fourier_eq_pow k (x : AddCircle T)])
      _ = 0 := by rw [hP0 x hx, mul_zero]
  have hIooInf : (Set.Ioo a b).Infinite := by
    have hinj : Set.InjOn (fun n : ℕ => a + (b - a) / ((n : ℝ) + 2)) Set.univ := by
      intro n _ m _ hnm
      change a + (b - a) / ((n : ℝ) + 2) = a + (b - a) / ((m : ℝ) + 2) at hnm
      have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
      have h1 : (b - a) / ((n : ℝ) + 2) = (b - a) / ((m : ℝ) + 2) := by linarith [hnm]
      have h2 : ((m : ℝ) + 2) = ((n : ℝ) + 2) := by
        have h3 := (div_eq_div_iff (ne_of_gt (show (0 : ℝ) < (n : ℝ) + 2 by positivity))
          (ne_of_gt (show (0 : ℝ) < (m : ℝ) + 2 by positivity))).mp h1
        exact mul_left_cancel₀ (ne_of_gt hba) h3
      have h4 : (n : ℝ) = (m : ℝ) := by linarith [h2]
      exact_mod_cast h4
    have hmaps : Set.MapsTo (fun n : ℕ => a + (b - a) / ((n : ℝ) + 2)) Set.univ (Set.Ioo a b) := by
      intro n _
      have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
      have hpos : (0 : ℝ) < (b - a) / ((n : ℝ) + 2) := div_pos hba (by positivity)
      have hlt : (b - a) / ((n : ℝ) + 2) < b - a := by
        apply div_lt_self hba
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact Set.mem_Ioo.mpr ⟨by linarith [hpos], by linarith [hlt]⟩
    have hsubimg : (fun n : ℕ => a + (b - a) / ((n : ℝ) + 2)) '' Set.univ ⊆ Set.Ioo a b := by
      intro y hy
      obtain ⟨n, _, rfl⟩ := hy
      exact hmaps (Set.mem_univ n)
    exact (Set.infinite_univ.image hinj).mono hsubimg
  have hinjOn : Set.InjOn (fun x : ℝ => fourier 1 (x : AddCircle T)) (Set.Ioo a b) := by
    intro x₁ hx₁ x₂ hx₂ h
    have hxy : (x₁ : AddCircle T) = (x₂ : AddCircle T) := fourier_one_injective h
    exact AddCircle.injOn_coe_Ico T a (hsubIco hx₁) (hsubIco hx₂) hxy
  have hroots : {w | R.IsRoot w}.Infinite :=
    (hIooInf.image hinjOn).mono (by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact heval x hx)
  have hR0 : R = 0 := by
    by_contra hRne
    exact hroots.not_finite (Polynomial.finite_setOfPred_isRoot hRne)
  have hcoeff0 : ∀ k ∈ s₀, fourierCoeff f k = 0 := by
    intro k hk
    have hck : R.coeff (k + (N : ℤ)).toNat = 0 := by rw [hR0]; simp
    have hsum : R.coeff (k + (N : ℤ)).toNat
        = ∑ j ∈ s₀, (if (k + (N : ℤ)).toNat = (j + (N : ℤ)).toNat
            then fourierCoeff f j else 0) := by
      rw [hRdef]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
    rw [hsum] at hck
    have h1 : ∀ j ∈ s₀, j ≠ k →
        (if (k + (N : ℤ)).toNat = (j + (N : ℤ)).toNat then fourierCoeff f j else 0) = 0 := by
      intro j hj hjk
      rw [if_neg (fun heq => hjk (by
        have hcast : ((k + (N : ℤ)).toNat : ℤ) = ((j + (N : ℤ)).toNat : ℤ) := by
          exact_mod_cast heq
        have hk0 : (0 : ℤ) ≤ k + (N : ℤ) := by
          have h := (hbound k hk).1
          omega
        have hj0 : (0 : ℤ) ≤ j + (N : ℤ) := by
          have h := (hbound j hj).1
          omega
        rw [Int.toNat_of_nonneg hk0, Int.toNat_of_nonneg hj0] at hcast
        omega))]
    have h2 : k ∉ s₀ →
        (if (k + (N : ℤ)).toNat = (k + (N : ℤ)).toNat then fourierCoeff f k else 0) = 0 :=
      fun hk' => absurd hk hk'
    rw [Finset.sum_eq_single k h1 h2] at hck
    simpa using hck
  have hall : ∀ n : ℤ, fourierCoeff f n = 0 := by
    intro n
    by_cases hn : n ∈ s₀
    · exact hcoeff0 n hn
    · by_contra hc
      exact hn ((hmem n).mpr hc)
  have hF0 : F = 0 :=
    lp_eq_zero_of_forall_fourierCoeff_eq_zero F (fun n => by rw [hcoeffF n]; exact hall n)
  have hf0 : f =ᵐ[@AddCircle.haarAddCircle T _] 0 := by
    refine (MeasureTheory.MemLp.coeFn_toLp hf).symm.trans ?_
    rw [← hF, hF0]
    exact MeasureTheory.Lp.coeFn_zero ℂ 2 _
  have hcontra : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo c d)), f (x : AddCircle T) = 0 :=
    ae_comp_coe_Ioo hf0 hsub₂
  exact hnz hcontra

theorem support_clause [Fact (0 < FourierIdentity.LL)]
    {f : AddCircle FourierIdentity.LL → ℂ}
    (hf : MemLp f 2 (@AddCircle.haarAddCircle FourierIdentity.LL _))
    (hvan : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo FourierIdentity.bb FourierIdentity.LL)),
      f (x : AddCircle FourierIdentity.LL) = 0)
    (hnz : ¬ ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo 0 FourierIdentity.bb)),
      f (x : AddCircle FourierIdentity.LL) = 0) :
    {n | fourierCoeff f n ≠ 0}.Infinite := by
  have hbb : 0 < FourierIdentity.bb := FourierIdentity.log2_pos
  have hbbLL : FourierIdentity.bb < FourierIdentity.LL :=
    Real.log_lt_log (by norm_num) (by norm_num)
  refine infinite_support (t₁ := FourierIdentity.bb) (t₂ := 0) hf ?_ ?_ ?_ hbbLL hvan hnz
  · intro x hx
    rw [Set.mem_Ioo] at hx
    rw [Set.mem_Ioc]
    exact ⟨hx.1, by linarith [hx.2, hbb]⟩
  · intro x hx
    rw [Set.mem_Ioo] at hx
    rw [Set.mem_Ioc]
    exact ⟨hx.1, by linarith [hx.2, hbbLL.le]⟩
  · intro x hx
    rw [Set.mem_Ioo] at hx
    rw [Set.mem_Ico]
    exact ⟨le_of_lt hx.1, by linarith [hx.2, hbb]⟩

theorem exists_fourierCoeff_ne_zero_gt [Fact (0 < FourierIdentity.LL)]
    {f : AddCircle FourierIdentity.LL → ℂ}
    (hf : MemLp f 2 (@AddCircle.haarAddCircle FourierIdentity.LL _))
    (hvan : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo FourierIdentity.bb FourierIdentity.LL)),
      f (x : AddCircle FourierIdentity.LL) = 0)
    (hnz : ¬ ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioo 0 FourierIdentity.bb)),
      f (x : AddCircle FourierIdentity.LL) = 0) (N : ℕ) :
    ∃ k : ℤ, N ≤ k.natAbs ∧ fourierCoeff f k ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hInf := support_clause hf hvan hnz
  have hsub : {n | fourierCoeff f n ≠ 0} ⊆ ↑(Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
    intro k hk
    have hlt : k.natAbs < N := by
      by_contra hge
      exact hk (hcon k (Nat.le_of_not_lt hge))
    have h2 : (k.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hlt.le
    rw [Int.natCast_natAbs] at h2
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp h2))
  exact hInf.not_finite ((Finset.finite_toSet _).subset hsub)

end FourierSupport
