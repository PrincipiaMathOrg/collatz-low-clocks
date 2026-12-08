/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Original author: Ralf Stephan. Port/adaptation for the user-requested Principia rational Subspace Theorem.
Vendored from https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
No mathematical novelty or authorship of this library is claimed.
Apache 2.0 license: full copy in RationalSubspaceLibrary01.lean; see also upstream LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
-/
module
public import Mathlib.NumberTheory.Height.Basic
public import Collatz.Community.Ledger.RationalSubspaceLibrary04

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: ArithmeticHeights.PrekopaLeindler; private names suffixed STV21. -/
section SubspaceVendoredSource21
 

public section

open MeasureTheory Set Pointwise

theorem ENNReal.geom_mean_le_arith_mean2_weighted_subspace {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (p₁ p₂ : ENNReal) :
    p₁ ^ w₁ * p₂ ^ w₂ ≤ ENNReal.ofReal w₁ * p₁ + ENNReal.ofReal w₂ * p₂ := by
  rcases eq_or_lt_of_le hw₁ with hz | hpos₁
  · have h₂ : w₂ = 1 := by rw [← hw, ← hz, zero_add]
    rw [← hz, h₂]
    simp
  rcases eq_or_lt_of_le hw₂ with hz | hpos₂
  · have h₁ : w₁ = 1 := by rw [← hw, ← hz, add_zero]
    rw [← hz, h₁]
    simp
  have hc₁ : ENNReal.ofReal w₁ ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos₁]
  have hc₂ : ENNReal.ofReal w₂ ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos₂]
  rcases eq_or_ne p₁ ⊤ with hp | hp
  · rw [hp]
    simp [ENNReal.mul_top hc₁]
  rcases eq_or_ne p₂ ⊤ with hp' | hp'
  · rw [hp']
    simp [ENNReal.mul_top hc₂]
  lift p₁ to NNReal using hp
  lift p₂ to NNReal using hp'
  have e₁ : (w₁.toNNReal : ℝ) = w₁ := Real.coe_toNNReal w₁ hw₁
  have e₂ : (w₂.toNNReal : ℝ) = w₂ := Real.coe_toNNReal w₂ hw₂
  have hsum : w₁.toNNReal + w₂.toNNReal = 1 := by
    apply NNReal.coe_injective
    push_cast [e₁, e₂]
    exact hw
  have hmain := NNReal.geom_mean_le_arith_mean2_weighted w₁.toNNReal w₂.toNNReal p₁ p₂ hsum
  rw [← ENNReal.coe_rpow_of_nonneg _ hw₁, ← ENNReal.coe_rpow_of_nonneg _ hw₂]
  calc ((p₁ ^ w₁ : NNReal) : ENNReal) * ((p₂ ^ w₂ : NNReal) : ENNReal)
      = ((p₁ ^ w₁ * p₂ ^ w₂ : NNReal) : ENNReal) := (ENNReal.coe_mul _ _).symm
    _ ≤ ((w₁.toNNReal * p₁ + w₂.toNNReal * p₂ : NNReal) : ENNReal) := by
        rw [ENNReal.coe_le_coe]
        calc p₁ ^ w₁ * p₂ ^ w₂
            = p₁ ^ (w₁.toNNReal : ℝ) * p₂ ^ (w₂.toNNReal : ℝ) := by rw [e₁, e₂]
          _ ≤ w₁.toNNReal * p₁ + w₂.toNNReal * p₂ := hmain
    _ = ENNReal.ofReal w₁ * p₁ + ENNReal.ofReal w₂ * p₂ := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
        rfl

theorem ENNReal.iSup_rpow {ι : Sort*} (u : ι → ENNReal) {p : ℝ} (hp : 0 < p) :
    (⨆ i, u i) ^ p = ⨆ i, u i ^ p := by
  have h := (ENNReal.orderIsoRpow p hp).map_iSup u
  simp only [ENNReal.orderIsoRpow_apply] at h
  exact h

private theorem Real.volume_add_volume_le_volume_add_of_isCompact_STV21 {s t : Set ℝ} (hs : IsCompact s)
    (ht : IsCompact t) (hsne : s.Nonempty) (htne : t.Nonempty) :
    volume s + volume t ≤ volume (s + t) := by
  set a := sSup s with hadef
  set b := sInf t with hbdef
  have ha : a ∈ s := hs.sSup_mem hsne
  have hb : b ∈ t := ht.sInf_mem htne
  set A : Set ℝ := (· + b) '' s with hA
  set B : Set ℝ := (a + ·) '' t with hB
  have hBm : MeasurableSet B := (ht.image (by fun_prop)).measurableSet
  have hAsub : A ⊆ s + t := by rintro _ ⟨u, hu, rfl⟩; exact Set.add_mem_add hu hb
  have hBsub : B ⊆ s + t := by rintro _ ⟨v, hv, rfl⟩; exact Set.add_mem_add ha hv
  have hinter : A ∩ B ⊆ {a + b} := by
    rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, hx⟩⟩
    have hx' : a + v = u + b := hx
    have h1 : u ≤ a := le_csSup hs.bddAbove hu
    have h2 : b ≤ v := csInf_le ht.bddBelow hv
    change u + b = a + b
    linarith
  have h0 : volume (A ∩ B) = 0 := measure_mono_null hinter (measure_singleton _)
  have hvol : volume (A ∪ B) + volume (A ∩ B) = volume A + volume B :=
    measure_union_add_inter A hBm
  have hAv : volume A = volume s := by simp [hA]
  have hBv : volume B = volume t := by simp [hB]
  calc volume s + volume t = volume A + volume B := by rw [hAv, hBv]
    _ = volume (A ∪ B) := by rw [← hvol, h0, add_zero]
    _ ≤ volume (s + t) := measure_mono (union_subset hAsub hBsub)

theorem Real.volume_add_volume_le_volume_add {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hsne : s.Nonempty) (htne : t.Nonempty) :
    volume s + volume t ≤ volume (s + t) := by
  obtain ⟨x₀, hx₀⟩ := hsne
  obtain ⟨y₀, hy₀⟩ := htne
  rcases eq_or_ne (volume (s + t)) ⊤ with hst | hst
  · simp [hst]
  have hsv : volume s ≠ ⊤ := by
    intro h
    refine hst (top_le_iff.mp ?_)
    have hle : volume ((· + y₀) '' s) ≤ volume (s + t) :=
      measure_mono (by rintro _ ⟨u, hu, rfl⟩; exact Set.add_mem_add hu hy₀)
    simpa [h] using hle
  have htv : volume t ≠ ⊤ := by
    intro h
    refine hst (top_le_iff.mp ?_)
    have hle : volume ((x₀ + ·) '' t) ≤ volume (s + t) :=
      measure_mono (by rintro _ ⟨v, hv, rfl⟩; exact Set.add_mem_add hx₀ hv)
    simpa [h] using hle
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf : (ε : ENNReal) / 2 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne']
  obtain ⟨K, hKs, hKc, hK⟩ := hs.exists_isCompact_lt_add hsv hhalf
  obtain ⟨L, hLt, hLc, hL⟩ := ht.exists_isCompact_lt_add htv hhalf
  set K' : Set ℝ := insert x₀ K with hK'
  set L' : Set ℝ := insert y₀ L with hL'
  have hKK' : volume K ≤ volume K' := measure_mono (Set.subset_insert _ _)
  have hLL' : volume L ≤ volume L' := measure_mono (Set.subset_insert _ _)
  have hcomp := Real.volume_add_volume_le_volume_add_of_isCompact_STV21 (hKc.insert x₀) (hLc.insert y₀)
    ⟨x₀, Set.mem_insert _ _⟩ ⟨y₀, Set.mem_insert _ _⟩
  have hsub : K' + L' ⊆ s + t :=
    Set.add_subset_add (Set.insert_subset hx₀ hKs) (Set.insert_subset hy₀ hLt)
  calc volume s + volume t ≤ (volume K + (ε : ENNReal) / 2) + (volume L + (ε : ENNReal) / 2) :=
        add_le_add hK.le hL.le
    _ = (volume K + volume L) + ((ε : ENNReal) / 2 + (ε : ENNReal) / 2) := by ring
    _ ≤ (volume K' + volume L') + (ε : ENNReal) := by
        rw [ENNReal.add_halves]
        exact add_le_add (add_le_add hKK' hLL') le_rfl
    _ ≤ volume (K' + L') + (ε : ENNReal) := add_le_add hcomp le_rfl
    _ ≤ volume (s + t) + (ε : ENNReal) := add_le_add (measure_mono hsub) le_rfl

private theorem Real.volume_setOf_ofReal_lt_STV21 (c : ENNReal) :
    volume {t : ℝ | 0 < t ∧ ENNReal.ofReal t < c} = c := by
  rcases eq_or_ne c ⊤ with hc | hc
  · subst hc
    have h : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ⊤} = Ioi (0 : ℝ) := by
      ext t; simp [ENNReal.ofReal_lt_top]
    rw [h, Real.volume_Ioi]
  · have h : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < c} = Ioo 0 c.toReal := by
      ext t
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1.le hc).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1.le hc).mpr h2⟩
    rw [h, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hc]

theorem MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  have hS : MeasurableSet {p : α × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 < f p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst))
  set F : α → ℝ → ENNReal := fun x t =>
    Set.indicator {p : α × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 < f p.1} 1 (x, t) with hF
  have hFm : Measurable (Function.uncurry F) := measurable_one.indicator hS
  have h1 : ∀ x, ∫⁻ t, F x t = f x := by
    intro x
    have he : (fun t => F x t) = Set.indicator {t : ℝ | 0 < t ∧ ENNReal.ofReal t < f x} 1 := by
      ext t; simp [hF, Set.indicator_apply]
    have hm : MeasurableSet {t : ℝ | 0 < t ∧ ENNReal.ofReal t < f x} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    rw [he, lintegral_indicator_one hm, Real.volume_setOf_ofReal_lt_STV21]
  have h2 : ∀ t : ℝ, 0 < t → ∫⁻ x, F x t ∂μ = μ {x | ENNReal.ofReal t < f x} := by
    intro t ht
    have he : (fun x => F x t) = Set.indicator {x | ENNReal.ofReal t < f x} 1 := by
      ext x; simp [hF, Set.indicator_apply, ht]
    rw [he, lintegral_indicator_one (measurableSet_lt measurable_const hf)]
  have h3 : ∀ t : ℝ, t ≤ 0 → ∫⁻ x, F x t ∂μ = 0 := by
    intro t ht
    have he : (fun x => F x t) = fun _ => (0 : ENNReal) := by
      ext x; simp [hF, Set.indicator_apply, not_lt.mpr ht]
    rw [he, lintegral_zero]
  calc ∫⁻ x, f x ∂μ = ∫⁻ x, (∫⁻ t, F x t) ∂μ := by simp_rw [h1]
    _ = ∫⁻ t, (∫⁻ x, F x t ∂μ) := lintegral_lintegral_swap hFm.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t => ?_
        rcases lt_or_ge 0 t with ht | ht
        · rw [h2 t ht, Set.indicator_of_mem (mem_Ioi.mpr ht)]
        · rw [h3 t ht, Set.indicator_of_notMem (by simpa using ht)]

private theorem Real.prekopaLeindler_of_le_one_STV21 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ y, g y ≤ 1)
    (hfne : ∀ t : ℝ, 0 < t → t < 1 → {x | ENNReal.ofReal t < f x}.Nonempty)
    (hgne : ∀ t : ℝ, 0 < t → t < 1 → {y | ENNReal.ofReal t < g y}.Nonempty)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    ENNReal.ofReal a * (∫⁻ x, f x) + ENNReal.ofReal b * (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  have hstep : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x}
        + ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y}
        ≤ volume {z | ENNReal.ofReal t < h z} := by
    intro t ht
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hAm : MeasurableSet {x | ENNReal.ofReal t < f x} := measurableSet_lt measurable_const hf
      have hBm : MeasurableSet {y | ENNReal.ofReal t < g y} := measurableSet_lt measurable_const hg
      obtain ⟨x₀, hx₀⟩ := hfne t ht ht1
      obtain ⟨y₀, hy₀⟩ := hgne t ht ht1
      have hc0 : ENNReal.ofReal t ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr ht]
      have hcT : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
      have hcpos : 0 < ENNReal.ofReal t := pos_iff_ne_zero.mpr hc0
      have hsub : a • {x | ENNReal.ofReal t < f x} + b • {y | ENNReal.ofReal t < g y}
          ⊆ {z | ENNReal.ofReal t < h z} := by
        rintro z ⟨p, hp, q, hq, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hp
        obtain ⟨v, hv, rfl⟩ := hq
        change ENNReal.ofReal t < h (a • u + b • v)
        refine lt_of_lt_of_le ?_ (key u v)
        have hsplit : ENNReal.ofReal t = ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ b := by
          rw [← ENNReal.rpow_add _ _ hc0 hcT, hab, ENNReal.rpow_one]
        rw [hsplit]
        have h1 : ENNReal.ofReal t ^ a < f u ^ a := ENNReal.rpow_lt_rpow hu ha
        have h2 : ENNReal.ofReal t ^ b ≤ g v ^ b := ENNReal.rpow_le_rpow hv.le hb.le
        calc ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ b
            = ENNReal.ofReal t ^ b * ENNReal.ofReal t ^ a := mul_comm _ _
          _ < ENNReal.ofReal t ^ b * f u ^ a :=
              ENNReal.mul_lt_mul_right (ENNReal.rpow_pos hcpos hcT).ne'
                (ENNReal.rpow_ne_top_of_nonneg hb.le hcT) h1
          _ = f u ^ a * ENNReal.ofReal t ^ b := mul_comm _ _
          _ ≤ f u ^ a * g v ^ b := by gcongr
      have hBM := Real.volume_add_volume_le_volume_add (hAm.const_smul₀ a) (hBm.const_smul₀ b)
        ⟨a • x₀, ⟨x₀, hx₀, rfl⟩⟩ ⟨b • y₀, ⟨y₀, hy₀, rfl⟩⟩
      have hvA : volume (a • {x | ENNReal.ofReal t < f x})
          = ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x} := by
        rw [Measure.addHaar_smul]; simp [abs_of_pos ha]
      have hvB : volume (b • {y | ENNReal.ofReal t < g y})
          = ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y} := by
        rw [Measure.addHaar_smul]; simp [abs_of_pos hb]
      calc ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x}
            + ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y}
          = volume (a • {x | ENNReal.ofReal t < f x})
            + volume (b • {y | ENNReal.ofReal t < g y}) := by rw [hvA, hvB]
        _ ≤ volume (a • {x | ENNReal.ofReal t < f x} + b • {y | ENNReal.ofReal t < g y}) := hBM
        _ ≤ volume {z | ENNReal.ofReal t < h z} := measure_mono hsub
    · have h1t : (1 : ENNReal) ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.mpr ht1
      have hAe : {x | ENNReal.ofReal t < f x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          absurd hx (not_lt.mpr (le_trans (hf1 x) h1t))
      have hBe : {y | ENNReal.ofReal t < g y} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
          absurd hy (not_lt.mpr (le_trans (hg1 y) h1t))
      simp [hAe, hBe]
  rw [MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hf,
    MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hg,
    MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hh,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_lintegral_add _ _) (lintegral_mono_ae ?_)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact hstep t ht

private theorem Real.prekopaLeindler_of_le_STV21 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {M N : ENNReal} (hM0 : M ≠ 0) (hMT : M ≠ ⊤) (hN0 : N ≠ 0) (hNT : N ≠ ⊤)
    (hfM : ∀ x, f x ≤ M) (hgN : ∀ y, g y ≤ N)
    (hfsup : ∀ t : ℝ, 0 < t → t < 1 → ∃ x, ENNReal.ofReal t * M < f x)
    (hgsup : ∀ t : ℝ, 0 < t → t < 1 → ∃ y, ENNReal.ofReal t * N < g y)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  have hMi : M⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hMT
  have hMiT : M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hM0
  have hNi : N⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hNT
  have hNiT : N⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hN0
  have hMa0 : M ^ a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hM0) hMT).ne'
  have hMaT : M ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le hMT
  have hNb0 : N ^ b ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hN0) hNT).ne'
  have hNbT : N ^ b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hb.le hNT
  set c : ENNReal := (M ^ a * N ^ b)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top hMaT hNbT)
  have hcT : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp [hMa0, hNb0])
  have hcomp : ∀ u v : ENNReal, (M⁻¹ * u) ^ a * (N⁻¹ * v) ^ b = c * (u ^ a * v ^ b) := by
    intro u v
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
      ENNReal.inv_rpow, ENNReal.inv_rpow, hc, ENNReal.mul_inv (Or.inl hMa0) (Or.inl hMaT)]
    ring
  have hunit := Real.prekopaLeindler_of_le_one_STV21 ha hb hab (f := fun x => M⁻¹ * f x)
    (g := fun y => N⁻¹ * g y) (h := fun z => c * h z)
    (measurable_const.mul hf) (measurable_const.mul hg) (measurable_const.mul hh)
    (fun x => by
      calc M⁻¹ * f x ≤ M⁻¹ * M := by gcongr; exact hfM x
        _ = 1 := ENNReal.inv_mul_cancel hM0 hMT)
    (fun y => by
      calc N⁻¹ * g y ≤ N⁻¹ * N := by gcongr; exact hgN y
        _ = 1 := ENNReal.inv_mul_cancel hN0 hNT)
    (fun t ht ht1 => by
      obtain ⟨x, hx⟩ := hfsup t ht ht1
      refine ⟨x, ?_⟩
      have hlt : M⁻¹ * (ENNReal.ofReal t * M) < M⁻¹ * f x :=
        ENNReal.mul_lt_mul_right hMi hMiT hx
      calc ENNReal.ofReal t = M⁻¹ * (ENNReal.ofReal t * M) := by
            rw [mul_comm (ENNReal.ofReal t) M, ← mul_assoc, ENNReal.inv_mul_cancel hM0 hMT,
              one_mul]
        _ < M⁻¹ * f x := hlt)
    (fun t ht ht1 => by
      obtain ⟨y, hy⟩ := hgsup t ht ht1
      refine ⟨y, ?_⟩
      have hlt : N⁻¹ * (ENNReal.ofReal t * N) < N⁻¹ * g y :=
        ENNReal.mul_lt_mul_right hNi hNiT hy
      calc ENNReal.ofReal t = N⁻¹ * (ENNReal.ofReal t * N) := by
            rw [mul_comm (ENNReal.ofReal t) N, ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNT,
              one_mul]
        _ < N⁻¹ * g y := hlt)
    (fun x y => by rw [hcomp]; gcongr; exact key x y)
  rw [lintegral_const_mul' _ _ hMiT, lintegral_const_mul' _ _ hNiT,
    lintegral_const_mul' _ _ hcT] at hunit
  have hAM := ENNReal.geom_mean_le_arith_mean2_weighted_subspace ha.le hb.le hab
    (M⁻¹ * ∫⁻ x, f x) (N⁻¹ * ∫⁻ y, g y)
  rw [hcomp] at hAM
  exact (ENNReal.mul_le_mul_iff_right hc0 hcT).mp (hAM.trans hunit)

theorem Real.prekopaLeindler {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  rcases eq_or_ne (∫⁻ x, f x) 0 with hF0 | hF0
  · rw [hF0, ENNReal.zero_rpow_of_pos ha, zero_mul]; exact zero_le
  rcases eq_or_ne (∫⁻ y, g y) 0 with hG0 | hG0
  · rw [hG0, ENNReal.zero_rpow_of_pos hb, mul_zero]; exact zero_le
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hF0 (by simp [hcon])
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, g y₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hG0 (by simp [hcon])
  set F : ℕ → ℝ → ENNReal := fun n x => min (f x) ((n : ENNReal) + 1) with hFdef
  set G : ℕ → ℝ → ENNReal := fun n y => min (g y) ((n : ENNReal) + 1) with hGdef
  have htopsup : ⨆ n : ℕ, ((n : ENNReal) + 1) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← ENNReal.iSup_natCast]
    exact iSup_mono fun n => le_self_add
  have hFlim : ∀ x, ⨆ n, F n x = f x := by
    intro x
    refine le_antisymm (iSup_le fun n => min_le_left _ _) (le_of_forall_lt fun c hc => ?_)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (htopsup ▸ lt_of_lt_of_le hc le_top :
      c < ⨆ n : ℕ, ((n : ENNReal) + 1))
    exact lt_of_lt_of_le (lt_min hc hn) (le_iSup (fun n => F n x) n)
  have hGlim : ∀ y, ⨆ n, G n y = g y := by
    intro y
    refine le_antisymm (iSup_le fun n => min_le_left _ _) (le_of_forall_lt fun c hc => ?_)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (htopsup ▸ lt_of_lt_of_le hc le_top :
      c < ⨆ n : ℕ, ((n : ENNReal) + 1))
    exact lt_of_lt_of_le (lt_min hc hn) (le_iSup (fun n => G n y) n)
  have hFmono : Monotone F := fun n m hnm x => by
    simp only [hFdef]
    exact min_le_min le_rfl (by gcongr)
  have hGmono : Monotone G := fun n m hnm y => by
    simp only [hGdef]
    exact min_le_min le_rfl (by gcongr)
  have hFmeas : ∀ n, Measurable (F n) := fun n => hf.min measurable_const
  have hGmeas : ∀ n, Measurable (G n) := fun n => hg.min measurable_const
  have hFint : (∫⁻ x, f x) = ⨆ n, ∫⁻ x, F n x := by
    rw [← lintegral_iSup hFmeas hFmono]
    exact lintegral_congr fun x => (hFlim x).symm
  have hGint : (∫⁻ y, g y) = ⨆ n, ∫⁻ y, G n y := by
    rw [← lintegral_iSup hGmeas hGmono]
    exact lintegral_congr fun y => (hGlim y).symm
  have hbdd : ∀ n : ℕ, (∫⁻ x, F n x) ^ a * (∫⁻ y, G n y) ^ b ≤ ∫⁻ z, h z := by
    intro n
    set M : ENNReal := ⨆ x, F n x with hM
    set N : ENNReal := ⨆ y, G n y with hN
    have hMT : M ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp) (iSup_le fun x => ?_ : M ≤ (n : ENNReal) + 1)
      exact min_le_right _ _
    have hNT : N ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp) (iSup_le fun y => ?_ : N ≤ (n : ENNReal) + 1)
      exact min_le_right _ _
    have hM0 : M ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (le_iSup (fun x => F n x) x₀))
      simp only [hFdef, lt_min_iff, pos_iff_ne_zero]
      exact ⟨hx₀, by simp⟩
    have hN0 : N ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (le_iSup (fun y => G n y) y₀))
      simp only [hGdef, lt_min_iff, pos_iff_ne_zero]
      exact ⟨hy₀, by simp⟩
    refine Real.prekopaLeindler_of_le_STV21 ha hb hab (hFmeas n) (hGmeas n) hh hM0 hMT hN0 hNT
      (fun x => le_iSup (fun x => F n x) x) (fun y => le_iSup (fun y => G n y) y)
      (fun t ht ht1 => ?_) (fun t ht ht1 => ?_) (fun x y => ?_)
    · have hlt : ENNReal.ofReal t * M < M := by
        calc ENNReal.ofReal t * M = M * ENNReal.ofReal t := mul_comm _ _
          _ < M * 1 := ENNReal.mul_lt_mul_right hM0 hMT (ENNReal.ofReal_lt_one.mpr ht1)
          _ = M := mul_one M
      exact lt_iSup_iff.mp hlt
    · have hlt : ENNReal.ofReal t * N < N := by
        calc ENNReal.ofReal t * N = N * ENNReal.ofReal t := mul_comm _ _
          _ < N * 1 := ENNReal.mul_lt_mul_right hN0 hNT (ENNReal.ofReal_lt_one.mpr ht1)
          _ = N := mul_one N
      exact lt_iSup_iff.mp hlt
    · refine le_trans ?_ (key x y)
      gcongr
      · exact min_le_left _ _
      · exact min_le_left _ _
  rw [hFint, hGint, ENNReal.iSup_rpow _ ha, ENNReal.iSup_rpow _ hb, ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  refine le_trans ?_ (hbdd (max n m))
  gcongr
  · exact hFmono (le_max_left n m) _
  · exact hGmono (le_max_right n m) _

@[expose] def HasPrekopaLeindler {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 → ∀ (f g h : E → ENNReal),
    Measurable f → Measurable g → Measurable h →
      (∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) →
      (∫⁻ x, f x ∂μ) ^ a * (∫⁻ y, g y ∂μ) ^ b ≤ ∫⁻ z, h z ∂μ

theorem hasPrekopaLeindler_real : HasPrekopaLeindler (volume : Measure ℝ) :=
  fun _ _ ha hb hab _ _ _ hf hg hh key => Real.prekopaLeindler ha hb hab hf hg hh key

theorem HasPrekopaLeindler.prod {E F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {μ : Measure E} {ν : Measure F}
    [SFinite ν] (hE : HasPrekopaLeindler μ) (hF : HasPrekopaLeindler ν) :
    HasPrekopaLeindler (μ.prod ν) := by
  intro a b ha hb hab f g h hf hg hh key
  have hkey1 : ∀ x₁ y₁ : E, (∫⁻ x₂, f (x₁, x₂) ∂ν) ^ a * (∫⁻ y₂, g (y₁, y₂) ∂ν) ^ b
      ≤ ∫⁻ z₂, h (a • x₁ + b • y₁, z₂) ∂ν := by
    intro x₁ y₁
    refine hF a b ha hb hab _ _ _ (hf.comp measurable_prodMk_left)
      (hg.comp measurable_prodMk_left) (hh.comp measurable_prodMk_left) fun x₂ y₂ => ?_
    exact key (x₁, x₂) (y₁, y₂)
  have hmf : Measurable fun x₁ => ∫⁻ x₂, f (x₁, x₂) ∂ν := hf.lintegral_prod_right'
  have hmg : Measurable fun y₁ => ∫⁻ y₂, g (y₁, y₂) ∂ν := hg.lintegral_prod_right'
  have hmh : Measurable fun z₁ => ∫⁻ z₂, h (z₁, z₂) ∂ν := hh.lintegral_prod_right'
  have hmain := hE a b ha hb hab _ _ _ hmf hmg hmh hkey1
  rwa [← lintegral_prod _ hf.aemeasurable, ← lintegral_prod _ hg.aemeasurable,
    ← lintegral_prod _ hh.aemeasurable] at hmain

theorem HasPrekopaLeindler.of_measurePreserving {E F : Type*} [MeasurableSpace E]
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace F] [AddCommGroup F] [Module ℝ F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ₗ[ℝ] F)
    (he : MeasurePreserving e μ ν) (hsymm : Measurable e.symm)
    (hF : HasPrekopaLeindler ν) : HasPrekopaLeindler μ := by
  intro a b ha hb hab f g h hf hg hh key
  have htrans : ∀ u : E → ENNReal, Measurable u →
      ∫⁻ x : F, (u ∘ e.symm) x ∂ν = ∫⁻ x : E, u x ∂μ := by
    intro u hu
    rw [← he.lintegral_comp (hu.comp hsymm)]
    exact lintegral_congr fun x => by simp
  have hkey : ∀ u v : F, (f ∘ e.symm) u ^ a * (g ∘ e.symm) v ^ b
      ≤ (h ∘ e.symm) (a • u + b • v) := by
    intro u v
    have hlin : e.symm (a • u + b • v) = a • e.symm u + b • e.symm v := by
      simp [map_add, map_smul]
    simpa [Function.comp_apply, hlin] using key (e.symm u) (e.symm v)
  have hmain := hF a b ha hb hab (f ∘ e.symm) (g ∘ e.symm) (h ∘ e.symm) (hf.comp hsymm)
    (hg.comp hsymm) (hh.comp hsymm) hkey
  rwa [htrans f hf, htrans g hg, htrans h hh] at hmain

theorem hasPrekopaLeindler_pi : ∀ n : ℕ, HasPrekopaLeindler (volume : Measure (Fin n → ℝ))
  | 0 => by
    intro a b ha hb hab f g h _ _ _ key
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    have hint : ∀ u : (Fin 0 → ℝ) → ENNReal, ∫⁻ x, u x = u 0 := by
      intro u
      have hc : (fun x : Fin 0 → ℝ => u x) = fun _ => u 0 :=
        _root_.funext fun x => congrArg u (_root_.funext fun i => i.elim0)
      rw [hc, lintegral_const, hvol, mul_one]
    rw [hint f, hint g, hint h]
    simpa using key 0 0
  | (n + 1) => by
    have hprod : HasPrekopaLeindler (volume : Measure (ℝ × (Fin n → ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact hasPrekopaLeindler_real.prod (hasPrekopaLeindler_pi n)
    refine HasPrekopaLeindler.of_measurePreserving
      (Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) => ℝ)).symm ?_ ?_ hprod
    · exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 :
        MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) _ _)
    · simp only [LinearEquiv.symm_symm]
      refine Measurable.of_eval fun i => ?_
      induction i using Fin.cases with
      | zero => exact measurable_fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd

theorem hasPrekopaLeindler_euclideanSpace (n : ℕ) :
    HasPrekopaLeindler (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  HasPrekopaLeindler.of_measurePreserving (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
    (PiLp.volume_preserving_ofLp (Fin n)) (PiLp.volume_preserving_toLp (Fin n)).measurable
    (hasPrekopaLeindler_pi n)

end

end SubspaceVendoredSource21

/- Upstream proof source: ArithmeticHeights.LogConcave; private names suffixed STV22. -/
section SubspaceVendoredSource22
 

public section

open MeasureTheory Set

@[expose] def LogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ENNReal) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → ∀ x y, f x ^ a * f y ^ b ≤ f (a • x + b • y)

theorem LogConcave.convex_support {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ENNReal}
    (hf : LogConcave f) : Convex ℝ {x | f x ≠ 0} := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by rw [← hab, ← ha0, zero_add]
    simpa [← ha0, hb1] using hy
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by rw [← hab, ← hb0, add_zero]
    simpa [← hb0, ha1] using hx
  refine ne_of_gt (lt_of_lt_of_le ?_ (hf a b ha0 hb0 hab x y))
  refine pos_iff_ne_zero.mpr (mul_ne_zero ?_ ?_)
  · exact fun hc => hx (by simpa [ENNReal.rpow_eq_zero_iff, ha0, ha0.not_gt] using hc)
  · exact fun hc => hy (by simpa [ENNReal.rpow_eq_zero_iff, hb0, hb0.not_gt] using hc)

theorem LogConcave.convex_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ENNReal}
    (hf : LogConcave f) (c : ENNReal) : Convex ℝ {x | c < f x} := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by rw [← hab, ← ha0, zero_add]
    simpa [← ha0, hb1] using hy
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by rw [← hab, ← hb0, add_zero]
    simpa [← hb0, ha1] using hx
  refine (lt_min hx hy).trans_le (le_trans ?_ (hf a b ha0 hb0 hab x y))
  calc min (f x) (f y) = min (f x) (f y) ^ (a + b) := by rw [hab, ENNReal.rpow_one]
    _ = min (f x) (f y) ^ a * min (f x) (f y) ^ b :=
        ENNReal.rpow_add_of_nonneg a b ha0.le hb0.le
    _ ≤ f x ^ a * f y ^ b :=
        mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ha0.le)
          (ENNReal.rpow_le_rpow (min_le_right _ _) hb0.le)

theorem logConcave_indicator {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (c : ENNReal) : LogConcave (Set.indicator s (fun _ => c)) := by
  intro a b ha hb hab x y
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hs hx hy ha.le hb.le hab),
        ← ENNReal.rpow_add_of_nonneg a b ha.le hb.le, hab, ENNReal.rpow_one]
    · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
  · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]

theorem LogConcave.mul {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ENNReal}
    (hf : LogConcave f) (hg : LogConcave g) : LogConcave (f * g) := by
  intro a b ha hb hab x y
  have h1 : (f x * g x) ^ a = f x ^ a * g x ^ a := ENNReal.mul_rpow_of_nonneg _ _ ha.le
  have h2 : (f y * g y) ^ b = f y ^ b * g y ^ b := ENNReal.mul_rpow_of_nonneg _ _ hb.le
  simp only [Pi.mul_apply, h1, h2]
  calc f x ^ a * g x ^ a * (f y ^ b * g y ^ b)
      = f x ^ a * f y ^ b * (g x ^ a * g y ^ b) := by ring
    _ ≤ f (a • x + b • y) * g (a • x + b • y) :=
        mul_le_mul' (hf a b ha hb hab x y) (hg a b ha hb hab x y)

theorem LogConcave.setLIntegral_prod_right {E F : Type*} [MeasurableSpace E] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {ν : Measure F}
    (hF : HasPrekopaLeindler ν) {f : E × F → ENNReal} (hf : Measurable f) (hlc : LogConcave f)
    {A : Set F} (hA : MeasurableSet A) (hAc : Convex ℝ A) :
    LogConcave fun x => ∫⁻ y in A, f (x, y) ∂ν := by
  intro a b ha hb hab x₁ x₂
  have hind : ∀ x : E, (∫⁻ y in A, f (x, y) ∂ν)
      = ∫⁻ y, Set.indicator A (fun y => f (x, y)) y ∂ν :=
    fun x => (lintegral_indicator hA _).symm
  have hmeas : ∀ x : E, Measurable (Set.indicator A fun y => f (x, y)) :=
    fun x => (hf.comp measurable_prodMk_left).indicator hA
  simp only [hind]
  refine hF a b ha hb hab _ _ _ (hmeas x₁) (hmeas x₂) (hmeas (a • x₁ + b • x₂)) fun y₁ y₂ => ?_
  by_cases hy₁ : y₁ ∈ A
  · by_cases hy₂ : y₂ ∈ A
    · rw [Set.indicator_of_mem hy₁, Set.indicator_of_mem hy₂,
        Set.indicator_of_mem (hAc hy₁ hy₂ ha.le hb.le hab)]
      exact hlc a b ha hb hab (x₁, y₁) (x₂, y₂)
    · simp [Set.indicator_of_notMem hy₂, ENNReal.zero_rpow_of_pos hb]
  · simp [Set.indicator_of_notMem hy₁, ENNReal.zero_rpow_of_pos ha]

end

end SubspaceVendoredSource22

/- Upstream proof source: ArithmeticHeights.SliceBound; private names suffixed STV23. -/
section SubspaceVendoredSource23
 

public section

open MeasureTheory Measure Set Metric ENNReal Pointwise
open scoped Real

variable {E F : Type*}

@[expose] def HasSliceBound [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) (g : E → ℝ≥0∞) (Q : Set E) : Prop :=
  ∀ A : Set E, MeasurableSet A → Convex ℝ A → (∀ x ∈ A, -x ∈ A) →
    ∫⁻ x in A, g x ∂μ ≤ μ (A ∩ Q)

theorem Set.neg_eq_self_of_neg_mem {G : Type*} [InvolutiveNeg G] {A : Set G}
    (h : ∀ x ∈ A, -x ∈ A) : -A = A := by
  ext x
  simp only [Set.mem_neg]
  exact ⟨fun hx => by simpa using h _ hx, fun hx => h x hx⟩

theorem HasSliceBound.lintegral_le [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {μ : Measure E} [SFinite μ] {g : E → ℝ≥0∞} {Q : Set E}
    (hb : HasSliceBound μ g Q) (hg : Measurable g)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hfe : ∀ x, f (-x) = f x) (hflc : LogConcave f) :
    ∫⁻ x, f x * g x ∂μ ≤ ∫⁻ x in Q, f x ∂μ := by
  have hK : ∀ t : ℝ, MeasurableSet {x : E | ENNReal.ofReal t < f x} := fun t =>
    measurableSet_lt measurable_const hf
  calc ∫⁻ x, f x * g x ∂μ = ∫⁻ x, f x ∂(μ.withDensity g) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hg hf]
        exact lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ t in Ioi (0 : ℝ), (μ.withDensity g) {x | ENNReal.ofReal t < f x} :=
        lintegral_eq_lintegral_measure_ofReal_lt _ hf
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in {x | ENNReal.ofReal t < f x}, g x ∂μ :=
        lintegral_congr fun t => withDensity_apply g (hK t)
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), μ ({x | ENNReal.ofReal t < f x} ∩ Q) :=
        lintegral_mono fun t => hb _ (hK t) (hflc.convex_lt _)
          (fun x hx => by change ENNReal.ofReal t < f (-x); rw [hfe x]; exact hx)
    _ = ∫⁻ t in Ioi (0 : ℝ), (μ.restrict Q) {x | ENNReal.ofReal t < f x} :=
        lintegral_congr fun t => (Measure.restrict_apply (hK t)).symm
    _ = ∫⁻ x, f x ∂(μ.restrict Q) := (lintegral_eq_lintegral_measure_ofReal_lt _ hf).symm

theorem hasSliceBound_closedBall [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) (hball : μ (closedBall 0 ρ) = 1)
    (hgauss : ∫⁻ x, gaussDensity x ∂μ = 1) :
    HasSliceBound μ gaussDensity (closedBall (0 : E) ρ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · intro A hA _ _
    have hcb : closedBall (0 : E) ρ = univ := by
      ext x; simp [Subsingleton.elim x (0 : E), hρ.le]
    have hg : ∀ x : E, gaussDensity x = 1 := fun x => by
      rw [Subsingleton.elim x (0 : E), gaussDensity_zero]
    simp [hg, hcb]
  intro A hA hAconv hAsymm
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have h0 : (0 : E) ∈ A := by
    have := hAconv ha (hAsymm a ha) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using this
  set n := Module.finrank ℝ E with hn
  set W := Measure.volumeIoiPow (n - 1) with hW
  set c : ℝ≥0∞ := ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-π * (r : ℝ) ^ 2)) ∂W with hcdef
  set d : ℝ≥0∞ := W {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} with hddef
  have hnorm : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)), ‖(r : ℝ) • (u : E)‖ = (r : ℝ) := by
    intro u r
    rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_eq_abs, abs_of_pos r.2]
  have hgsmul : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)),
      gaussDensity ((r : ℝ) • (u : E)) = ENNReal.ofReal (Real.exp (-π * (r : ℝ) ^ 2)) := by
    intro u r; rw [gaussDensity_def, hnorm]
  have hSne : μ.toSphere univ ≠ 0 := by
    simp only [ne_eq, measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero μ
  have hStop : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hdmeas : MeasurableSet {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} :=
    measurable_subtype_coe measurableSet_Iic
  have claim1 : μ.toSphere univ * c = 1 := by
    rw [← hgauss, lintegral_eq_lintegral_sphere' μ (f := gaussDensity) (by fun_prop),
      show (fun u : sphere (0 : E) 1 => ∫⁻ r : Ioi (0 : ℝ), gaussDensity ((r : ℝ) • (u : E)) ∂W)
        = fun _ => c from _root_.funext fun u => lintegral_congr fun r => hgsmul u r,
      lintegral_const, mul_comm]
  have hcbmem : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)),
      ((r : ℝ) • (u : E) ∈ closedBall (0 : E) ρ) ↔ (r : ℝ) ≤ ρ := by
    intro u r; rw [mem_closedBall, dist_zero_right, hnorm]
  have hd1 : ∀ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
      Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W = d := by
    intro u
    have he : (fun r : Ioi (0 : ℝ) =>
        Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)))
        = Set.indicator {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} (fun _ => (1 : ℝ≥0∞)) := by
      funext r
      by_cases h : (r : ℝ) ≤ ρ
      · rw [Set.indicator_of_mem ((hcbmem u r).mpr h),
          Set.indicator_of_mem (show r ∈ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from h)]
      · rw [Set.indicator_of_notMem (fun hm => h ((hcbmem u r).mp hm)),
          Set.indicator_of_notMem (show r ∉ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from h)]
    rw [he, lintegral_indicator hdmeas, setLIntegral_one, hddef]
  have claim2 : μ.toSphere univ * d = 1 := by
    rw [← hball]
    have h1 : μ (closedBall (0 : E) ρ)
        = ∫⁻ x, Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one]
    rw [h1, lintegral_eq_lintegral_sphere' μ
      (f := Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)))
      (measurable_one.indicator measurableSet_closedBall),
      show (fun u : sphere (0 : E) 1 => ∫⁻ r : Ioi (0 : ℝ),
        Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W)
        = fun _ => d from _root_.funext hd1, lintegral_const, mul_comm]
  have hcd : c = d := (ENNReal.mul_right_inj hSne hStop).mp (claim1.trans claim2.symm)
  have key : ∀ u : sphere (0 : E) 1,
      ∫⁻ r : Ioi (0 : ℝ), Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ≤
      ∫⁻ r : Ioi (0 : ℝ),
        Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W := by
    intro u
    by_cases hc : (ρ • (u : E)) ∈ A
    · have hsub : ∀ t : ℝ, 0 < t → t ≤ ρ → (t • (u : E)) ∈ A := by
        intro t ht htρ
        have h1 : (0 : ℝ) ≤ t / ρ := by positivity
        have h2 : (0 : ℝ) ≤ 1 - t / ρ := by
          have : t / ρ ≤ 1 := (div_le_one hρ).mpr htρ
          linarith
        have := hAconv hc h0 h1 h2 (by ring)
        simpa [smul_smul, div_mul_cancel₀ _ hρ.ne'] using this
      have hle : ∫⁻ r : Ioi (0 : ℝ), Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ≤ c :=
        lintegral_mono fun r => (Set.indicator_le_self _ _ _).trans (hgsmul u r).le
      refine hle.trans ?_
      rw [hcd, hddef, ← setLIntegral_one, ← lintegral_indicator hdmeas]
      refine lintegral_mono fun r => ?_
      by_cases hr : (r : ℝ) ≤ ρ
      · rw [Set.indicator_of_mem (show r ∈ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from hr),
          Set.indicator_of_mem (show ((r : ℝ) • (u : E)) ∈ A ∩ closedBall (0 : E) ρ from
            ⟨hsub r r.2 hr, (hcbmem u r).mpr hr⟩)]
      · rw [Set.indicator_of_notMem (show r ∉ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from hr)]
        exact zero_le
    · refine lintegral_mono fun r => ?_
      have hr0 : (0 : ℝ) < (r : ℝ) := r.2
      by_cases hmem : ((r : ℝ) • (u : E)) ∈ A
      · have hr : (r : ℝ) ≤ ρ := by
          by_contra hgt
          refine hc ?_
          have hgt' : ρ < (r : ℝ) := not_le.mp hgt
          have h1 : (0 : ℝ) ≤ ρ / (r : ℝ) := le_of_lt (div_pos hρ hr0)
          have h2 : (0 : ℝ) ≤ 1 - ρ / (r : ℝ) := by
            have : ρ / (r : ℝ) ≤ 1 := (div_le_one hr0).mpr hgt'.le
            linarith
          have := hAconv hmem h0 h1 h2 (by ring)
          simpa [smul_smul, div_mul_cancel₀ _ hr0.ne'] using this
        rw [Set.indicator_of_mem hmem,
          Set.indicator_of_mem (show ((r : ℝ) • (u : E)) ∈ A ∩ closedBall (0 : E) ρ from
            ⟨hmem, (hcbmem u r).mpr hr⟩)]
        exact gaussDensity_le_one _
      · rw [Set.indicator_of_notMem hmem]; exact zero_le
  calc ∫⁻ x in A, gaussDensity x ∂μ
      = ∫⁻ x, Set.indicator A gaussDensity x ∂μ := (lintegral_indicator hA _).symm
    _ = ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
          Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ∂μ.toSphere :=
        lintegral_eq_lintegral_sphere' μ (measurable_gaussDensity.indicator hA)
    _ ≤ ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
          Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W
          ∂μ.toSphere := lintegral_mono key
    _ = ∫⁻ x, Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
        (lintegral_eq_lintegral_sphere' μ
          (measurable_one.indicator (hA.inter measurableSet_closedBall))).symm
    _ = μ (A ∩ closedBall (0 : E) ρ) := by
        rw [lintegral_indicator (hA.inter measurableSet_closedBall), setLIntegral_one]

theorem hasSliceBound_unitVolumeBall [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    HasSliceBound (volume : Measure E) gaussDensity (closedBall (0 : E) (unitVolumeRadius E)) :=
  hasSliceBound_closedBall volume unitVolumeRadius_pos volume_closedBall_unitVolumeRadius
    lintegral_gaussDensity_eq_one

theorem HasSliceBound.prod
    [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] [MeasurableNeg E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] [MeasurableNeg F]
    {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    [μ.IsNegInvariant] [ν.IsNegInvariant]
    {g : E → ℝ≥0∞} {h : F → ℝ≥0∞} {Q : Set E} {R : Set F}
    (hg : Measurable g) (hge : ∀ x, g (-x) = g x) (hglc : LogConcave g)
    (hh : Measurable h) (hR : MeasurableSet R)
    (hRc : Convex ℝ R) (hRs : ∀ z ∈ R, -z ∈ R)
    (hPLμ : HasPrekopaLeindler μ) (hPLν : HasPrekopaLeindler ν)
    (hE : HasSliceBound μ g Q) (hF : HasSliceBound ν h R) :
    HasSliceBound (μ.prod ν) (fun p => g p.1 * h p.2) (Q ×ˢ R) := by
  intro A hA hAconv hAsymm
  set K : ℝ → Set E := fun s => {y | ENNReal.ofReal s < g y} with hKdef
  have hKmeas : ∀ s, MeasurableSet (K s) := fun s => measurableSet_lt measurable_const hg
  have hKconv : ∀ s, Convex ℝ (K s) := fun s => hglc.convex_lt _
  have hKsymm : ∀ s, ∀ y ∈ K s, -y ∈ K s := fun s y hy => by
    change ENNReal.ofReal s < g (-y); rw [hge y]; exact hy
  have hAsecE : ∀ z : F, MeasurableSet {y : E | (y, z) ∈ A} := fun z => hA.preimage (by fun_prop)
  have hAsecF : ∀ y : E, MeasurableSet {z : F | (y, z) ∈ A} := fun y => hA.preimage (by fun_prop)
  have hnegE : ∀ z : F, {y : E | (y, -z) ∈ A} = -{y : E | (y, z) ∈ A} := fun z => by
    ext y
    simp only [Set.mem_neg, Set.mem_ofPred_eq]
    exact ⟨fun hy => by simpa using hAsymm _ hy, fun hy => by simpa using hAsymm _ hy⟩
  have hnegF : ∀ y : E, {z : F | (-y, z) ∈ A} = -{z : F | (y, z) ∈ A} := fun y => by
    ext z
    simp only [Set.mem_neg, Set.mem_ofPred_eq]
    exact ⟨fun hz => by simpa using hAsymm _ hz, fun hz => by simpa using hAsymm _ hz⟩
  have hRneg : (-R : Set F) = R := Set.neg_eq_self_of_neg_mem hRs
  have hKneg : ∀ s, (-(K s) : Set E) = K s := fun s => Set.neg_eq_self_of_neg_mem (hKsymm s)
  set f : E → ℝ≥0∞ := fun y => (ν.restrict R) {z | (y, z) ∈ A} with hfdef
  set θ : ℝ → F → ℝ≥0∞ := fun s z => (μ.restrict (K s)) {y | (y, z) ∈ A} with hθdef
  have hfmeas : Measurable f := measurable_measure_prodMk_left hA
  have hθmeas : ∀ s, Measurable (θ s) := fun s => measurable_measure_prodMk_right hA
  have hΘmeas : Measurable fun p : F × ℝ => θ p.2 p.1 := by
    have hS : MeasurableSet {q : E × (F × ℝ) |
        ENNReal.ofReal q.2.2 < g q.1 ∧ (q.1, q.2.1) ∈ A} :=
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
        (hg.comp measurable_fst)).inter (hA.preimage (by fun_prop))
    have heq : (fun p : F × ℝ => θ p.2 p.1)
        = fun p : F × ℝ => μ ((fun y => (y, p)) ⁻¹'
          {q : E × (F × ℝ) | ENNReal.ofReal q.2.2 < g q.1 ∧ (q.1, q.2.1) ∈ A}) := by
      funext p
      rw [hθdef]
      simp only
      rw [Measure.restrict_apply' (hKmeas p.2)]
      congr 1
      ext y
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    rw [heq]
    exact measurable_measure_prodMk_right hS
  have hfeven : ∀ y, f (-y) = f y := fun y => by
    rw [hfdef]
    simp only
    rw [hnegF y, Measure.restrict_apply (hAsecF y).neg, Measure.restrict_apply (hAsecF y),
      show (-{z : F | (y, z) ∈ A} ∩ R) = -({z : F | (y, z) ∈ A} ∩ R) by
        rw [inter_neg, hRneg], measure_neg]
  have hθeven : ∀ s z, θ s (-z) = θ s z := fun s z => by
    rw [hθdef]
    simp only
    rw [hnegE z, Measure.restrict_apply' (hKmeas s), Measure.restrict_apply' (hKmeas s),
      show (-{y : E | (y, z) ∈ A} ∩ K s) = -({y : E | (y, z) ∈ A} ∩ K s) by
        rw [inter_neg, hKneg], measure_neg]
  have hindA : LogConcave (Set.indicator A (fun _ => (1 : ℝ≥0∞))) := logConcave_indicator hAconv 1
  have hindAmeas : Measurable (Set.indicator A (fun _ => (1 : ℝ≥0∞))) := measurable_one.indicator hA
  have hfeq : (fun y => ∫⁻ z in R, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (y, z) ∂ν) = f := by
    funext y
    rw [show (fun z => Set.indicator A (fun _ => (1 : ℝ≥0∞)) (y, z))
        = Set.indicator {z | (y, z) ∈ A} (fun _ => (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator (hAsecF y), setLIntegral_one, hfdef]
  have hflc : LogConcave f :=
    hfeq ▸ LogConcave.setLIntegral_prod_right hPLν hindAmeas hindA hR hRc
  have hAswapconv : Convex ℝ {q : F × E | (q.2, q.1) ∈ A} :=
    fun _ h1 _ h2 _ _ ha hb hab => hAconv h1 h2 ha hb hab
  have hindA' : LogConcave (Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞))) :=
    logConcave_indicator hAswapconv 1
  have hindA'meas :
      Measurable (Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞))) :=
    measurable_one.indicator (hA.preimage (by fun_prop))
  have hθlc : ∀ s, LogConcave (θ s) := fun s => by
    have heq : (fun z => ∫⁻ y in K s,
        Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞)) (z, y) ∂μ) = θ s := by
      funext z
      rw [show (fun y => Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞)) (z, y))
          = Set.indicator {y | (y, z) ∈ A} (fun _ => (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator (hAsecE z), setLIntegral_one, hθdef]
    exact heq ▸ LogConcave.setLIntegral_prod_right hPLμ hindA'meas hindA' (hKmeas s) (hKconv s)
  have hlayer : ∀ S : Set E, MeasurableSet S →
      ∫⁻ y in S, g y ∂μ = ∫⁻ s in Ioi (0 : ℝ), (μ.restrict (K s)) S := by
    intro S _
    rw [lintegral_eq_lintegral_measure_ofReal_lt (μ.restrict S) hg]
    refine lintegral_congr fun s => ?_
    rw [Measure.restrict_apply (hKmeas s), Measure.restrict_apply' (hKmeas s), Set.inter_comm]
  have hW1 : Measurable (Set.indicator A (fun p : E × F => g p.1 * h p.2)) :=
    ((hg.comp measurable_fst).mul (hh.comp measurable_snd)).indicator hA
  have hW2 : Measurable (Set.indicator A (fun p : E × F => g p.1)) :=
    (hg.comp measurable_fst).indicator hA
  have hθs : ∀ z, Measurable fun s => θ s z := fun _ => hΘmeas.comp measurable_prodMk_left
  calc ∫⁻ x in A, g x.1 * h x.2 ∂(μ.prod ν)
      = ∫⁻ z, (∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ) * h z ∂ν := by
        rw [← lintegral_indicator hA, lintegral_prod _ hW1.aemeasurable,
          lintegral_lintegral_swap
            (f := fun (y : E) (z : F) =>
              Set.indicator A (fun p : E × F => g p.1 * h p.2) (y, z)) hW1.aemeasurable]
        refine lintegral_congr fun z => ?_
        rw [show (fun y => Set.indicator A (fun p : E × F => g p.1 * h p.2) (y, z))
            = Set.indicator {y | (y, z) ∈ A} (fun y => g y * h z) from rfl,
          lintegral_indicator (hAsecE z), lintegral_mul_const _ hg]
    _ = ∫⁻ z, (∫⁻ s in Ioi (0 : ℝ), θ s z * h z) ∂ν := by
        refine lintegral_congr fun z => ?_
        rw [hlayer _ (hAsecE z), ← lintegral_mul_const _ (hθs z)]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z, θ s z * h z ∂ν :=
        lintegral_lintegral_swap (f := fun (z : F) (s : ℝ) => θ s z * h z)
          (hΘmeas.mul (hh.comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z in R, θ s z ∂ν :=
        lintegral_mono fun s => hF.lintegral_le hh (hθmeas s) (hθeven s) (hθlc s)
    _ = ∫⁻ z in R, (∫⁻ s in Ioi (0 : ℝ), θ s z) ∂ν :=
        lintegral_lintegral_swap (f := fun (s : ℝ) (z : F) => θ s z)
          (hΘmeas.comp measurable_swap).aemeasurable
    _ = ∫⁻ z in R, (∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ) ∂ν :=
        lintegral_congr fun z => (hlayer _ (hAsecE z)).symm
    _ = ∫⁻ y, f y * g y ∂μ := by
        have h1 : ∀ z : F, ∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ
            = ∫⁻ y, Set.indicator A (fun p : E × F => g p.1) (y, z) ∂μ := by
          intro z
          rw [show (fun y => Set.indicator A (fun p : E × F => g p.1) (y, z))
              = Set.indicator {y | (y, z) ∈ A} (fun y => g y) from rfl,
            lintegral_indicator (hAsecE z)]
        simp only [h1]
        rw [lintegral_lintegral_swap (μ := ν.restrict R) (ν := μ)
          (f := fun z y => Set.indicator A (fun p : E × F => g p.1) (y, z))
          (hW2.comp measurable_swap).aemeasurable]
        refine lintegral_congr fun y => ?_
        rw [show (fun z => Set.indicator A (fun p : E × F => g p.1) (y, z))
            = Set.indicator {z | (y, z) ∈ A} (fun _ => g y) from rfl,
          lintegral_indicator (hAsecF y), setLIntegral_const, hfdef, mul_comm]
    _ ≤ ∫⁻ y in Q, f y ∂μ := hE.lintegral_le hg hfmeas hfeven hflc
    _ = (μ.prod ν) (A ∩ (Q ×ˢ R)) := by
        rw [← Measure.restrict_apply hA, ← Measure.prod_restrict, Measure.prod_apply hA]
        rfl

theorem HasSliceBound.of_measurePreserving [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {μ : Measure E} {ν : Measure F}
    (e : E ≃ₗ[ℝ] F) (he : MeasurePreserving e μ ν) (hsymm : Measurable e.symm)
    {g : F → ℝ≥0∞} (hg : Measurable g) {Q : Set F} (hQ : MeasurableSet Q)
    (hb : HasSliceBound ν g Q) :
    HasSliceBound μ (fun x => g (e x)) (e ⁻¹' Q) := by
  intro A hA hAconv hAsymm
  have hBA : e ⁻¹' (e.symm ⁻¹' A) = A := by ext x; simp
  have hBmeas : MeasurableSet (e.symm ⁻¹' A) := hsymm hA
  have hBconv : Convex ℝ (e.symm ⁻¹' A) := hAconv.linear_preimage (e.symm : F →ₗ[ℝ] E)
  have hBsymm : ∀ y ∈ e.symm ⁻¹' A, -y ∈ e.symm ⁻¹' A := by
    intro y hy
    have : e.symm (-y) = -(e.symm y) := map_neg _ _
    simpa [Set.mem_preimage, this] using hAsymm _ hy
  have h1 : ∫⁻ x in A, g (e x) ∂μ = ∫⁻ y in e.symm ⁻¹' A, g y ∂ν := by
    rw [← lintegral_indicator hBmeas, ← he.lintegral_comp (hg.indicator hBmeas),
      ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (show e x ∈ e.symm ⁻¹' A by simpa using hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show e x ∉ e.symm ⁻¹' A by simpa using hx)]
  have h2 : μ (A ∩ e ⁻¹' Q) = ν (e.symm ⁻¹' A ∩ Q) := by
    have hpre : A ∩ e ⁻¹' Q = e ⁻¹' (e.symm ⁻¹' A ∩ Q) := by rw [Set.preimage_inter, hBA]
    rw [hpre, he.measure_preimage (hBmeas.inter hQ).nullMeasurableSet]
  rw [h1, h2]
  exact hb _ hBmeas hBconv hBsymm

end

end SubspaceVendoredSource23

/- Upstream proof source: ArithmeticHeights.ProductOfBalls; private names suffixed STV24. -/
section SubspaceVendoredSource24
 

public section

open MeasureTheory Measure Set ENNReal
open scoped Real

@[expose] noncomputable def gaussPi {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ∑ i, (x i) ^ 2))

@[fun_prop]
theorem measurable_gaussPi {ι : Type*} [Fintype ι] : Measurable (gaussPi : (ι → ℝ) → ℝ≥0∞) := by
  unfold gaussPi; fun_prop

theorem gaussPi_le_one {ι : Type*} [Fintype ι] (x : ι → ℝ) : gaussPi x ≤ 1 := by
  rw [gaussPi, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_one_iff]
  have h : (0 : ℝ) ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [Real.pi_pos]

theorem gaussPi_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : gaussPi (-x) = gaussPi x := by
  have h : ∑ i, ((-x) i) ^ 2 = ∑ i, (x i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp
  rw [gaussPi, gaussPi, h]

theorem gaussPi_eq_gaussDensity {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    gaussPi x = gaussDensity (WithLp.toLp 2 x : EuclideanSpace ℝ ι) := by
  rw [gaussPi, gaussDensity_def, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

theorem logConcave_gaussPi {ι : Type*} [Fintype ι] : LogConcave (gaussPi : (ι → ℝ) → ℝ≥0∞) := by
  intro a b ha hb hab x y
  have hkey : ∑ i, ((a • x + b • y) i) ^ 2 ≤ a * ∑ i, (x i) ^ 2 + b * ∑ i, (y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x i - y i), mul_nonneg ha.le hb.le]
  rw [gaussPi, gaussPi, gaussPi, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [Real.pi_pos]

@[expose] noncomputable def ballRadius (n : ℕ) : ℝ := unitVolumeRadius (EuclideanSpace ℝ (Fin n))

theorem ballRadius_pos (n : ℕ) : 0 < ballRadius n := unitVolumeRadius_pos

theorem volume_ball_euclideanSpace_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    volume (Metric.ball (0 : EuclideanSpace ℝ α) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ β) 1) := by
  let f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hpre : f ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ β) 1)
      = Metric.ball (0 : EuclideanSpace ℝ α) 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right]
  rw [← hpre, f.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet]

theorem unitVolumeRadius_euclideanSpace (α : Type*) [Fintype α] :
    unitVolumeRadius (EuclideanSpace ℝ α) = ballRadius (Fintype.card α) := by
  rw [ballRadius, unitVolumeRadius, unitVolumeRadius,
    volume_ball_euclideanSpace_congr (Fintype.equivFin α)]
  simp

theorem hasSliceBound_ballPi (α : Type*) [Fintype α] :
    HasSliceBound (volume : Measure (α → ℝ)) gaussPi
      {y : α → ℝ | ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card α) ^ 2} := by
  have h := HasSliceBound.of_measurePreserving (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
    (PiLp.volume_preserving_toLp α) (PiLp.volume_preserving_ofLp α).measurable
    measurable_gaussDensity measurableSet_closedBall
    (hasSliceBound_unitVolumeBall (E := EuclideanSpace ℝ α))
  have hdens : (fun x : α → ℝ =>
      gaussDensity ((WithLp.linearEquiv 2 ℝ (α → ℝ)).symm x)) = gaussPi :=
    _root_.funext fun x => (gaussPi_eq_gaussDensity x).symm
  have hset : (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ α) (unitVolumeRadius (EuclideanSpace ℝ α))
      = {y : α → ℝ | ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card α) ^ 2} := by
    ext y
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      unitVolumeRadius_euclideanSpace,
      Real.sqrt_le_left (unitVolumeRadius_euclideanSpace α ▸
        (unitVolumeRadius_pos (E := EuclideanSpace ℝ α)).le)]
    simp
  rw [hdens, hset] at h
  exact h

theorem hasSliceBound_univ_of_le_one {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {μ : Measure E} {g : E → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) {Q : Set E} (hQ : ∀ x, x ∈ Q) :
    HasSliceBound μ g Q := by
  intro A _ _ _
  calc ∫⁻ x in A, g x ∂μ ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x => hg x
    _ = μ A := setLIntegral_one A
    _ = μ (A ∩ Q) := by rw [Set.inter_eq_self_of_subset_left fun x _ => hQ x]

theorem convex_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ) :
    Convex ℝ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} := by
  intro x hx y hy a b ha hb hab
  have hpt : ∑ j : S, ((a • x + b • y) (f j)) ^ 2
      ≤ a * ∑ j : S, (x (f j)) ^ 2 + b * ∑ j : S, (y (f j)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x (f j) - y (f j)), mul_nonneg ha hb]
  calc ∑ j : S, ((a • x + b • y) (f j)) ^ 2
      ≤ a * ∑ j : S, (x (f j)) ^ 2 + b * ∑ j : S, (y (f j)) ^ 2 := hpt
    _ ≤ a * c + b * c := by gcongr <;> [exact hx; exact hy]
    _ = c := by rw [← add_mul, hab, one_mul]

theorem measurableSet_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ) :
    MeasurableSet {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} :=
  measurableSet_le (by fun_prop) measurable_const

theorem neg_mem_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ)
    {x : ι → ℝ} (hx : x ∈ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c}) :
    -x ∈ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} := by
  have h : ∑ j : S, ((-x) (f j)) ^ 2 = ∑ j : S, (x (f j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by simp
  change ∑ j : S, ((-x) (f j)) ^ 2 ≤ c
  rw [h]; exact hx

@[expose] def prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Set (ι → ℝ) :=
  {x | ∀ k : κ, ∑ j : {j : ι // blk j = k}, (x j) ^ 2
    ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2}

theorem prodBallPi_eq_iInter {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    prodBallPi blk = ⋂ k : κ, {x : ι → ℝ | ∑ j : {j : ι // blk j = k}, (x (Subtype.val j)) ^ 2
      ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2} := by
  ext x; simp [prodBallPi]

theorem measurableSet_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) : MeasurableSet (prodBallPi blk) := by
  rw [prodBallPi_eq_iInter]
  exact MeasurableSet.iInter fun k => measurableSet_setOf_sum_sq_le _ _

theorem convex_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Convex ℝ (prodBallPi blk) := by
  rw [prodBallPi_eq_iInter]
  exact convex_iInter fun k => convex_setOf_sum_sq_le _ _

theorem neg_mem_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ)
    {x : ι → ℝ} (hx : x ∈ prodBallPi blk) :
    -x ∈ prodBallPi blk := by
  rw [prodBallPi_eq_iInter] at hx ⊢
  simp only [Set.mem_iInter] at hx ⊢
  exact fun k => neg_mem_setOf_sum_sq_le _ _ (hx k)

theorem hasPrekopaLeindler_euclideanSpace' (α : Type*) [Fintype α] :
    HasPrekopaLeindler (volume : Measure (EuclideanSpace ℝ α)) := by
  let f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card α)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin α)
  exact HasPrekopaLeindler.of_measurePreserving f.toLinearEquiv f.measurePreserving
    f.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _)

theorem hasPrekopaLeindler_pi' (α : Type*) [Fintype α] :
    HasPrekopaLeindler (volume : Measure (α → ℝ)) :=
  HasPrekopaLeindler.of_measurePreserving (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
    (PiLp.volume_preserving_toLp α) (PiLp.volume_preserving_ofLp α).measurable
    (hasPrekopaLeindler_euclideanSpace' α)

theorem hasPrekopaLeindler_innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasPrekopaLeindler (volume : Measure E) := by
  let f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  exact HasPrekopaLeindler.of_measurePreserving f.toLinearEquiv f.measurePreserving
    f.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _)

private theorem hasSliceBound_prodBallPi_aux_STV24.{u} {κ : Type*} [DecidableEq κ] [Countable κ]
    (n : ℕ) :
    ∀ (α : Type u) [Fintype α] (blk : α → κ),
      Fintype.card α ≤ n →
      HasSliceBound (volume : Measure (α → ℝ)) gaussPi (prodBallPi blk) := by
  have hempty : ∀ (α : Type u) [Fintype α] (blk : α → κ), IsEmpty α →
      HasSliceBound (volume : Measure (α → ℝ)) gaussPi (prodBallPi blk) := by
    intro α _ blk hα
    refine hasSliceBound_univ_of_le_one gaussPi_le_one fun x k => ?_
    have h : (Finset.univ : Finset {j : α // blk j = k}) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j _ => hα.elim j.1
    change ∑ j : {j : α // blk j = k}, (x j) ^ 2 ≤ _
    rw [h, Finset.sum_empty]
    exact sq_nonneg _
  induction n with
  | zero =>
    intro α _ blk hcard
    exact hempty α blk (Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard))
  | succ n ih =>
    intro α _ blk hcard
    rcases isEmpty_or_nonempty α with hα | hα
    · exact hempty α blk hα
    obtain ⟨j₀⟩ := hα
    have hcards : 0 < Fintype.card {j : α // blk j = blk j₀} :=
      Fintype.card_pos_iff.mpr ⟨⟨j₀, rfl⟩⟩
    have hcardt : Fintype.card {j : α // ¬ (blk j = blk j₀)} ≤ n := by
      have h := Fintype.card_subtype_compl (fun j : α => blk j = blk j₀)
      omega
    let L : (α → ℝ) ≃ₗ[ℝ]
        (({j : α // blk j = blk j₀} → ℝ) × ({j : α // ¬ (blk j = blk j₀)} → ℝ)) :=
      { Equiv.piEquivPiSubtypeProd (fun j : α => blk j = blk j₀) (fun _ => ℝ) with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let blkt : {j : α // ¬ (blk j = blk j₀)} → κ := fun j => blk j.val
    have hMP : MeasurePreserving L (volume : Measure (α → ℝ))
        (volume : Measure ((({j : α // blk j = blk j₀}) → ℝ)
          × (({j : α // ¬ (blk j = blk j₀)}) → ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact measurePreserving_piEquivPiSubtypeProd (fun _ : α => (volume : Measure ℝ))
        (fun j : α => blk j = blk j₀)
    have hsymm : Measurable L.symm :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ)
        (fun j : α => blk j = blk j₀)).symm.measurable
    have hprod : HasSliceBound (volume : Measure ((({j : α // blk j = blk j₀}) → ℝ)
        × (({j : α // ¬ (blk j = blk j₀)}) → ℝ)))
        (fun q => gaussPi q.1 * gaussPi q.2)
        ({y : {j : α // blk j = blk j₀} → ℝ |
            ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card {j : α // blk j = blk j₀}) ^ 2}
          ×ˢ prodBallPi blkt) := by
      rw [Measure.volume_eq_prod]
      exact HasSliceBound.prod measurable_gaussPi gaussPi_neg logConcave_gaussPi
        measurable_gaussPi (measurableSet_prodBallPi blkt) (convex_prodBallPi blkt)
        (fun _ hz => neg_mem_prodBallPi blkt hz)
        (hasPrekopaLeindler_pi' _) (hasPrekopaLeindler_pi' _)
        (hasSliceBound_ballPi _) (ih _ blkt hcardt)
    have hdens : (fun x : α → ℝ => gaussPi (L x).1 * gaussPi (L x).2) = gaussPi := by
      funext x
      have h1 : ∑ j : {j : α // blk j = blk j₀}, ((L x).1 j) ^ 2
          = ∑ j : {j : α // blk j = blk j₀}, (x j.val) ^ 2 := rfl
      have h2 : ∑ j : {j : α // ¬ (blk j = blk j₀)}, ((L x).2 j) ^ 2
          = ∑ j : {j : α // ¬ (blk j = blk j₀)}, (x j.val) ^ 2 := rfl
      have hsum : ∑ i, (x i) ^ 2
          = (∑ j : {j : α // blk j = blk j₀}, (x j.val) ^ 2)
            + ∑ j : {j : α // ¬ (blk j = blk j₀)}, (x j.val) ^ 2 :=
        (Fintype.sum_subtype_add_sum_subtype _ _).symm
      rw [gaussPi, gaussPi, gaussPi, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        h1, h2, hsum]
      congr 2
      ring
    have hiff : ∀ (x : α → ℝ) (k : κ), k ≠ blk j₀ →
        ((∑ j : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k}, (x j.1.1) ^ 2
            ≤ ballRadius (Fintype.card {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k}) ^ 2)
          ↔ (∑ j : {j : α // blk j = k}, (x j.1) ^ 2
            ≤ ballRadius (Fintype.card {j : α // blk j = k}) ^ 2)) := by
      intro x k hk
      let e : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k} ≃ {j : α // blk j = k} :=
        { toFun := fun j => ⟨j.1.1, j.2⟩
          invFun := fun j => ⟨⟨j.1, fun hcon => hk (by rw [← j.2, hcon])⟩, j.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e (fun j => (x j.1.1) ^ 2) (fun j => (x j.1) ^ 2)
        (fun _ => rfl), Fintype.card_congr e]
    have hset : (L : (α → ℝ) → _) ⁻¹' ({y : {j : α // blk j = blk j₀} → ℝ |
          ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card {j : α // blk j = blk j₀}) ^ 2}
        ×ˢ prodBallPi blkt) = prodBallPi blk := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩ k
        by_cases hk : k = blk j₀
        · subst hk; exact h1
        · exact (hiff x k hk).mp (h2 k)
      · intro h
        exact ⟨h (blk j₀), fun k => by
          by_cases hk : k = blk j₀
          · subst hk
            have hz : (Finset.univ :
                Finset {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = blk j₀}) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun j _ => j.1.2 j.2
            change ∑ j : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = blk j₀},
              ((L x).2 j) ^ 2 ≤ _
            rw [hz, Finset.sum_empty]
            exact sq_nonneg _
          · exact (hiff x k hk).mpr (h k)⟩
    have hmeasg : Measurable (fun q : (({j : α // blk j = blk j₀}) → ℝ)
        × (({j : α // ¬ (blk j = blk j₀)}) → ℝ) => gaussPi q.1 * gaussPi q.2) :=
      (measurable_gaussPi.comp measurable_fst).mul (measurable_gaussPi.comp measurable_snd)
    have hfin := HasSliceBound.of_measurePreserving L hMP hsymm hmeasg
      ((measurableSet_setOf_sum_sq_le (fun j : {j : α // blk j = blk j₀} => j) _).prod
        (measurableSet_prodBallPi blkt)) hprod
    rw [hdens, hset] at hfin
    exact hfin

theorem hasSliceBound_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) :
    HasSliceBound (volume : Measure (ι → ℝ)) gaussPi (prodBallPi blk) :=
  hasSliceBound_prodBallPi_aux_STV24 (Fintype.card ι) ι blk le_rfl

@[expose] def prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | ∀ k : κ, ∑ j : {j : ι // blk j = k}, (x j) ^ 2
    ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2}

theorem prodBall_eq_preimage {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    prodBall blk = (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹' prodBallPi blk := rfl

theorem measurableSet_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) : MeasurableSet (prodBall blk) := by
  rw [prodBall_eq_preimage]
  exact (PiLp.volume_preserving_ofLp ι).measurable (measurableSet_prodBallPi blk)

theorem convex_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Convex ℝ (prodBall blk) := by
  rw [prodBall_eq_preimage]
  exact (convex_prodBallPi blk).linear_preimage
    (WithLp.linearEquiv 2 ℝ (ι → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℝ))

theorem neg_mem_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ prodBall blk) : -x ∈ prodBall blk := by
  rw [prodBall_eq_preimage] at hx ⊢
  have hneg : (WithLp.linearEquiv 2 ℝ (ι → ℝ)) (-x) = -((WithLp.linearEquiv 2 ℝ (ι → ℝ)) x) :=
    map_neg _ _
  simpa [Set.mem_preimage, hneg] using neg_mem_prodBallPi blk hx

theorem hasSliceBound_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) :
    HasSliceBound (volume : Measure (EuclideanSpace ℝ ι)) gaussDensity (prodBall blk) := by
  have h := HasSliceBound.of_measurePreserving (WithLp.linearEquiv 2 ℝ (ι → ℝ))
    (PiLp.volume_preserving_ofLp ι) (PiLp.volume_preserving_toLp ι).measurable
    measurable_gaussPi (measurableSet_prodBallPi blk) (hasSliceBound_prodBallPi blk)
  have hdens : (fun x : EuclideanSpace ℝ ι =>
      gaussPi ((WithLp.linearEquiv 2 ℝ (ι → ℝ)) x)) = gaussDensity := by
    funext x
    rw [gaussPi_eq_gaussDensity]
    rfl
  have hset : (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹' prodBallPi blk = prodBall blk := rfl
  rw [hdens, hset] at h
  exact h

end

end SubspaceVendoredSource24

/- Upstream proof source: ArithmeticHeights.CubeSlicing; private names suffixed STV25. -/
section SubspaceVendoredSource25
 

public section

open MeasureTheory Measure Set ENNReal Pointwise
open scoped Real

section OrthogonalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def Submodule.prodOrthogonalEquiv (V : Submodule ℝ E) :
    E ≃ₗ[ℝ] (V × (Vᗮ : Submodule ℝ E)) :=
  V.orthogonalDecomposition.toLinearEquiv ≪≫ₗ WithLp.linearEquiv 2 ℝ (V × (Vᗮ : Submodule ℝ E))

theorem Submodule.prodOrthogonalEquiv_symm_apply (V : Submodule ℝ E)
    (q : V × (Vᗮ : Submodule ℝ E)) : V.prodOrthogonalEquiv.symm q = (q.1 : E) + (q.2 : E) := by
  simp [Submodule.prodOrthogonalEquiv]

theorem Submodule.norm_prodOrthogonalEquiv_symm (V : Submodule ℝ E)
    (q : V × (Vᗮ : Submodule ℝ E)) :
    ‖V.prodOrthogonalEquiv.symm q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  have h : V.prodOrthogonalEquiv.symm q = V.orthogonalDecomposition.symm (WithLp.toLp 2 q) := rfl
  rw [h, V.orthogonalDecomposition.symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

variable [MeasurableSpace E] [BorelSpace E]

theorem Submodule.measurePreserving_prodOrthogonalEquiv (V : Submodule ℝ E) :
    MeasurePreserving V.prodOrthogonalEquiv (volume : Measure E)
      ((volume : Measure V).prod (volume : Measure (Vᗮ : Submodule ℝ E))) := by
  have h1 : MeasurePreserving V.orthogonalDecomposition (volume : Measure E) volume :=
    LinearIsometryEquiv.measurePreserving _
  have h2 := WithLp.volume_preserving_ofLp (V : Type _) ((Vᗮ : Submodule ℝ E) : Type _)
  rw [← Measure.volume_eq_prod]
  exact h2.comp h1

end OrthogonalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem LogConcave.le_apply_zero {F : Type*} [AddCommGroup F] [Module ℝ F] {f : F → ℝ≥0∞}
    (hf : LogConcave f) (hfe : ∀ x, f (-x) = f x) (x : F) : f x ≤ f 0 := by
  have h := hf (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) x (-x)
  rw [hfe x, show (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = 0 by module] at h
  calc f x = f x ^ ((1:ℝ)/2) * f x ^ ((1:ℝ)/2) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
    _ ≤ f 0 := h

theorem one_le_volume_subtype_mem
    {Q : Set E} (hQm : MeasurableSet Q) (hQc : Convex ℝ Q) (hQs : ∀ x ∈ Q, -x ∈ Q)
    (hQ : HasSliceBound (volume : Measure E) gaussDensity Q) (V : Submodule ℝ E) :
    1 ≤ volume {y : V | (y : E) ∈ Q} := by
  have hψmeas : Measurable V.prodOrthogonalEquiv :=
    V.measurePreserving_prodOrthogonalEquiv.measurable
  have hψsymm : Measurable V.prodOrthogonalEquiv.symm :=
    (LinearMap.continuous_of_finiteDimensional
      (V.prodOrthogonalEquiv.symm : (V × (Vᗮ : Submodule ℝ E)) →ₗ[ℝ] E)).measurable
  let ψm : E ≃ᵐ (V × (Vᗮ : Submodule ℝ E)) :=
    ⟨V.prodOrthogonalEquiv.toEquiv, hψmeas, hψsymm⟩
  have hMPsymm : MeasurePreserving V.prodOrthogonalEquiv.symm
      ((volume : Measure V).prod (volume : Measure (Vᗮ : Submodule ℝ E))) (volume : Measure E) :=
    (V.measurePreserving_prodOrthogonalEquiv).symm ψm
  have hQ' := HasSliceBound.of_measurePreserving V.prodOrthogonalEquiv.symm hMPsymm hψmeas
    measurable_gaussDensity hQm hQ
  set W := (Vᗮ : Submodule ℝ E)
  set QQ : Set (V × W) := V.prodOrthogonalEquiv.symm ⁻¹' Q with hQQdef
  have hQQm : MeasurableSet QQ := hψsymm hQm
  have hQQc : Convex ℝ QQ :=
    hQc.linear_preimage (V.prodOrthogonalEquiv.symm : (V × W) →ₗ[ℝ] E)
  have hQQs : ∀ q ∈ QQ, -q ∈ QQ := by
    intro q hq
    have hneg : V.prodOrthogonalEquiv.symm (-q) = -(V.prodOrthogonalEquiv.symm q) := map_neg _ _
    simpa [hQQdef, Set.mem_preimage, hneg] using hQs _ hq

  set f : W → ℝ≥0∞ := fun z => (volume : Measure V) {y : V | (y, z) ∈ QQ} with hfdef
  have hfmeas : Measurable f := measurable_measure_prodMk_right hQQm
  have hsecm : ∀ z : W, MeasurableSet {y : V | (y, z) ∈ QQ} :=
    fun z => hQQm.preimage (by fun_prop)
  have hfeven : ∀ z, f (-z) = f z := by
    intro z
    have hset : {y : V | (y, -z) ∈ QQ} = -{y : V | (y, z) ∈ QQ} := by
      ext y
      simp only [Set.mem_neg, Set.mem_ofPred_eq]
      exact ⟨fun hy => by simpa using hQQs _ hy, fun hy => by simpa using hQQs _ hy⟩
    rw [hfdef]
    simp only
    rw [hset, measure_neg]
  have hflc : LogConcave f := by
    have hswapc : Convex ℝ {q : W × V | (q.2, q.1) ∈ QQ} :=
      fun _ h1 _ h2 _ _ ha hb hab => hQQc h1 h2 ha hb hab
    have heq : (fun z => ∫⁻ y in (Set.univ : Set V),
        Set.indicator {q : W × V | (q.2, q.1) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) (z, y)
        ∂(volume : Measure V)) = f := by
      funext z
      rw [show (fun y : V =>
          Set.indicator {q : W × V | (q.2, q.1) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) (z, y))
          = Set.indicator {y : V | (y, z) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator (hsecm z), setLIntegral_one, hfdef]
      simp
    exact heq ▸ LogConcave.setLIntegral_prod_right hasPrekopaLeindler_innerProductSpace
      (measurable_one.indicator (hQQm.preimage (by fun_prop))) (logConcave_indicator hswapc 1)
      MeasurableSet.univ convex_univ
  have hfle : ∀ z, f z ≤ f 0 := fun z => hflc.le_apply_zero hfeven z
  have hf0 : f 0 = volume {y : V | (y : E) ∈ Q} := by
    rw [hfdef]
    simp only
    congr 1
    ext y
    simp [hQQdef, Set.mem_preimage, Submodule.prodOrthogonalEquiv_symm_apply]
  have hdens : ∀ q : V × W, gaussDensity (V.prodOrthogonalEquiv.symm q)
      = gaussDensity q.1 * gaussDensity q.2 := by
    intro q
    rw [gaussDensity_def, gaussDensity_def, gaussDensity_def,
      V.norm_prodOrthogonalEquiv_symm q, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have key : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (Real.exp (-π * ε ^ 2)) ≤ f 0 := by
    intro ε hε
    have hSm : MeasurableSet (Metric.closedBall (0 : W) ε) := measurableSet_closedBall
    have hApp := hQ' (Set.univ ×ˢ Metric.closedBall (0 : W) ε)
      (MeasurableSet.univ.prod hSm)
      (convex_univ.prod (convex_closedBall _ _))
      (fun q hq => ⟨Set.mem_univ _, by
        have hn : ‖-q.2‖ ≤ ε := by
          rw [norm_neg]; simpa [Metric.mem_closedBall, dist_zero_right] using hq.2
        simpa [Metric.mem_closedBall, dist_zero_right] using hn⟩)
    have hlhs : ∫⁻ q in Set.univ ×ˢ Metric.closedBall (0 : W) ε,
        gaussDensity (V.prodOrthogonalEquiv.symm q)
        ∂((volume : Measure V).prod (volume : Measure W))
        = (∫⁻ y : V, gaussDensity y) * ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_congr hdens]
      exact lintegral_prod_mul measurable_gaussDensity.aemeasurable
        measurable_gaussDensity.aemeasurable
    have hlow : ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
        ≤ ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hSm fun z hz => ?_
      rw [gaussDensity_def]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hznorm : ‖z‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsq : ‖z‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith [Real.pi_pos]
    have hrhs : ((volume : Measure V).prod (volume : Measure W))
        ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ)
        ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := by
      rw [Measure.prod_apply_symm ((MeasurableSet.univ.prod hSm).inter hQQm)]
      calc ∫⁻ z : W, (volume : Measure V)
              ((fun y => (y, z)) ⁻¹' ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ))
          ≤ ∫⁻ z : W, Set.indicator (Metric.closedBall (0 : W) ε) (fun _ => f 0) z := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ Metric.closedBall (0 : W) ε
            · rw [Set.indicator_of_mem hz]
              refine le_trans (le_of_eq ?_) (hfle z)
              rw [hfdef]
              congr 1
              ext y; simp [hz]
            · rw [Set.indicator_of_notMem hz,
                show ((fun y => (y, z)) ⁻¹'
                    ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ)) = ∅ by ext y; simp [hz]]
              simp
        _ = f 0 * volume (Metric.closedBall (0 : W) ε) := by
            rw [lintegral_indicator hSm, setLIntegral_const]
    have hvpos : volume (Metric.closedBall (0 : W) ε) ≠ 0 :=
      (Metric.measure_closedBall_pos volume 0 hε).ne'
    have hvtop : volume (Metric.closedBall (0 : W) ε) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hcomb : ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
        ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := by
      calc ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
          ≤ ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := hlow
        _ = (∫⁻ y : V, gaussDensity y) * ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
              rw [lintegral_gaussDensity_eq_one, one_mul]
        _ = ∫⁻ q in Set.univ ×ˢ Metric.closedBall (0 : W) ε,
              gaussDensity (V.prodOrthogonalEquiv.symm q)
              ∂((volume : Measure V).prod (volume : Measure W)) := hlhs.symm
        _ ≤ ((volume : Measure V).prod (volume : Measure W))
              ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ) := hApp
        _ ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := hrhs
    have hcomb' : volume (Metric.closedBall (0 : W) ε) * ENNReal.ofReal (Real.exp (-π * ε ^ 2))
        ≤ volume (Metric.closedBall (0 : W) ε) * f 0 := by
      rw [mul_comm, mul_comm (volume (Metric.closedBall (0 : W) ε)) (f 0)]; exact hcomb
    exact (ENNReal.mul_le_mul_iff_right hvpos hvtop).mp hcomb'
  rw [← hf0]
  have hcont : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-π * ε ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-π * ε ^ 2)))
        (nhds 0) (nhds (ENNReal.ofReal (Real.exp (-π * (0 : ℝ) ^ 2)))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

section Milestones

@[expose] noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := volume_ball_one_pos

theorem ballRadius_eq (n : ℕ) : ballRadius n = unitBallVolume n ^ (-(1 / (n : ℝ))) := by
  rw [ballRadius, unitVolumeRadius, finrank_euclideanSpace_fin, unitBallVolume]

theorem ballRadius_sq (n : ℕ) : ballRadius n ^ 2 = unitBallVolume n ^ (-(2 / (n : ℝ))) := by
  rw [ballRadius_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (unitBallVolume_pos n).le]
  congr 1
  push_cast
  ring

theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_one, ofReal_one, one_mul, pow_one]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    ENNReal.toReal_ofReal (by positivity), div_eq_iff (by positivity)]
  have h : Real.sqrt π ≠ 0 := by positivity
  field_simp

theorem ballRadius_one : ballRadius 1 = 1 / 2 := by
  rw [ballRadius_eq, unitBallVolume_one, Nat.cast_one, div_one, Real.rpow_neg_one]
  norm_num

theorem unitBallVolume_two : unitBallVolume 2 = π := by
  rw [unitBallVolume, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

theorem ballRadius_two : ballRadius 2 = 1 / Real.sqrt π := by
  rw [ballRadius_eq, unitBallVolume_two, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, one_div]

theorem sq_le_sq_iff_abs_le {a c : ℝ} (hc : 0 ≤ c) : a ^ 2 ≤ c ^ 2 ↔ |a| ≤ c := by
  rw [sq_le_sq, abs_of_nonneg hc]

theorem one_le_volume_prodBall_subtype {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    1 ≤ volume {y : V | (y : EuclideanSpace ℝ ι) ∈ prodBall blk} :=
  one_le_volume_subtype_mem (measurableSet_prodBall blk) (convex_prodBall blk)
    (fun _ hx => neg_mem_prodBall blk hx) (hasSliceBound_prodBall blk) V

theorem prodBall_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    prodBall (id : ι → ι) = {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1 / 2} := by
  have hsum : ∀ (f : ι → ℝ) (k : ι), ∑ j : {j : ι // id j = k}, f ↑j = f k := by
    intro f k
    rw [← Finset.sum_subtype ({k} : Finset ι) (by simp) f]
    simp
  have hcard : ∀ k : ι, Fintype.card {j : ι // id j = k} = 1 := by
    intro k
    rw [Fintype.card_subtype]
    simp [Finset.filter_eq']
  ext x
  constructor
  · intro h i
    have hi := h i
    rw [hsum (fun j => (x j) ^ 2) i, hcard i, ballRadius_one] at hi
    exact (sq_le_sq_iff_abs_le (by norm_num)).mp hi
  · intro h k
    rw [hsum (fun j => (x j) ^ 2) k, hcard k, ballRadius_one]
    exact (sq_le_sq_iff_abs_le (by norm_num)).mpr (h k)

theorem smul_setOf_abs_le {ι : Type*} (V : Submodule ℝ (EuclideanSpace ℝ ι))
    {r c : ℝ} (hr : 0 < r) :
    (r • {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ c})
      = {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ r * c} := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  constructor
  · intro h i
    have hi := h i
    rw [Submodule.coe_smul] at hi
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)] at hi
    rw [inv_mul_le_iff₀ hr] at hi
    linarith
  · intro h i
    have hi := h i
    rw [Submodule.coe_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    rw [inv_mul_le_iff₀ hr]
    linarith

theorem two_pow_finrank_le_volume_inter_cube {ι : Type*} [Fintype ι]
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (2 : ℝ≥0∞) ^ Module.finrank ℝ V ≤
      volume {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1} := by
  classical
  have h1 : 1 ≤ volume {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1 / 2} := by
    have h := one_le_volume_prodBall_subtype (id : ι → ι) V
    rwa [prodBall_id] at h
  have h2 : {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1}
      = (2 : ℝ) • {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1 / 2} := by
    rw [smul_setOf_abs_le V (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h2, Measure.addHaar_smul]
  calc (2 : ℝ≥0∞) ^ Module.finrank ℝ V
      = ENNReal.ofReal |(2 : ℝ) ^ Module.finrank ℝ (V : Type _)| * 1 := by
        rw [mul_one, abs_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal |(2 : ℝ) ^ Module.finrank ℝ (V : Type _)| *
        volume {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1 / 2} := by gcongr

theorem one_le_volume_inter_prodBall {N r : ℕ} (blk : Fin N → Fin r)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    1 ≤ volume {x : V | ∀ i : Fin r,
      ∑ j ∈ Finset.univ.filter (fun j => blk j = i), (x : EuclideanSpace ℝ (Fin N)) j ^ 2 ≤
        unitBallVolume (Finset.univ.filter (fun j => blk j = i)).card ^
          (-(2 / ((Finset.univ.filter (fun j => blk j = i)).card : ℝ)))} := by
  have hset : {x : V | ∀ i : Fin r,
      ∑ j ∈ Finset.univ.filter (fun j => blk j = i), (x : EuclideanSpace ℝ (Fin N)) j ^ 2 ≤
        unitBallVolume (Finset.univ.filter (fun j => blk j = i)).card ^
          (-(2 / ((Finset.univ.filter (fun j => blk j = i)).card : ℝ)))}
      = {y : V | (y : EuclideanSpace ℝ (Fin N)) ∈ prodBall blk} := by
    have hsum : ∀ (y : V) (i : Fin r),
        ∑ j ∈ Finset.univ.filter (fun j => blk j = i), (y : EuclideanSpace ℝ (Fin N)) j ^ 2
        = ∑ j : {j : Fin N // blk j = i}, (y : EuclideanSpace ℝ (Fin N)) (j : Fin N) ^ 2 :=
      fun y i => Finset.sum_subtype _ (by simp) _
    have hcard : ∀ i : Fin r, (Finset.univ.filter (fun j => blk j = i)).card
        = Fintype.card {j : Fin N // blk j = i} := fun i => (Fintype.card_subtype _).symm
    ext y
    constructor
    · intro h i
      have hi := h i
      rw [hsum y i, hcard i] at hi
      rw [← ballRadius_sq] at hi
      exact hi
    · intro h i
      have hi := h i
      rw [hsum y i, hcard i, ← ballRadius_sq]
      exact hi
  rw [hset]
  exact one_le_volume_prodBall_subtype blk V

theorem two_pow_le_volume_inter_polydisc {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin 2))) :
    (2 : ℝ≥0∞) ^ (Module.finrank ℝ V / 2) ≤
      volume {y : V | ∀ i : Fin n,
        (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 0) ^ 2
          + (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 1) ^ 2 ≤ 1} := by
  set k := Module.finrank ℝ (V : Type _) with hk
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsub : {y : V | ∀ p, |(y : EuclideanSpace ℝ (Fin n × Fin 2)) p| ≤ 1 / Real.sqrt 2}
      ⊆ {y : V | ∀ i : Fin n,
        (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 0) ^ 2
          + (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 1) ^ 2 ≤ 1} := by
    intro y hy i
    have e0 := (sq_le_sq_iff_abs_le (a := (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 0))
      (c := 1 / Real.sqrt 2) (by positivity)).mpr (hy (i, 0))
    have e1 := (sq_le_sq_iff_abs_le (a := (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 1))
      (c := 1 / Real.sqrt 2) (by positivity)).mpr (hy (i, 1))
    have hhalf : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
    rw [hhalf] at e0 e1
    linarith
  refine le_trans ?_ (measure_mono hsub)
  have hscale : {y : V | ∀ p, |(y : EuclideanSpace ℝ (Fin n × Fin 2)) p| ≤ 1 / Real.sqrt 2}
      = (1 / Real.sqrt 2 : ℝ) • {y : V | ∀ p, |(y : EuclideanSpace ℝ (Fin n × Fin 2)) p| ≤ 1} := by
    rw [smul_setOf_abs_le V (by positivity)]
    norm_num
  rw [hscale, Measure.addHaar_smul, ← hk]
  have hcube := two_pow_finrank_le_volume_inter_cube V
  rw [← hk] at hcube
  have habs : |(1 / Real.sqrt 2 : ℝ) ^ k| = (1 / Real.sqrt 2) ^ k := abs_of_pos (by positivity)
  rw [habs]
  have hreal : (2 : ℝ) ^ (k / 2) ≤ (1 / Real.sqrt 2) ^ k * 2 ^ k := by
    have hprod : (1 / Real.sqrt 2 : ℝ) ^ k * 2 ^ k = Real.sqrt 2 ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
      nlinarith [hsq2]
    rw [hprod]
    conv_rhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, hsq2]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 ^ (k % 2) :=
      one_le_pow₀ (by nlinarith [hsq2, hs2])
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k / 2)]
  calc (2 : ℝ≥0∞) ^ (k / 2) = ENNReal.ofReal ((2 : ℝ) ^ (k / 2)) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal ((1 / Real.sqrt 2 : ℝ) ^ k * 2 ^ k) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((1 / Real.sqrt 2 : ℝ) ^ k) * (2 : ℝ≥0∞) ^ k := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal ((1 / Real.sqrt 2 : ℝ) ^ k) *
        volume {y : V | ∀ p, |(y : EuclideanSpace ℝ (Fin n × Fin 2)) p| ≤ 1} := by gcongr

end Milestones

end

end SubspaceVendoredSource25
