import Mathlib

/-!
# Gamma frontier algebra

Abstract verdict algebra for the gamma readout (thinking-g notes n-90afa3ec4c,
n-fc16020c71, n-f0e84de5d8): the single-class closure margin, the threshold
`gamma0Max = gw - a/(S - eta)`, its monotonicity, the per-class minimum, and the
componentwise-worst sufficient form.
-/

namespace GammaFrontierAlgebra

/-- Largest admissible `g0` for one class. -/
noncomputable def gamma0Max (gw S eta a : ℝ) : ℝ := gw - a / (S - eta)

/-- Closure margin of one class at `g0`. -/
def margin (gw S eta a g0 : ℝ) : ℝ := (gw - g0) * (S - eta) - a

/-- (a) margin form: with `S - eta > 0`, the margin is nonnegative iff `g0 ≤ gamma0Max`. -/
theorem margin_nonneg_iff {gw S eta a g0 : ℝ} (hd : eta < S) :
    0 ≤ margin gw S eta a g0 ↔ g0 ≤ gamma0Max gw S eta a := by
  have hd' : 0 < S - eta := sub_pos.mpr hd
  unfold margin gamma0Max
  rw [le_sub_comm (a := g0), div_le_iff₀ hd']
  constructor <;> intro h <;> linarith

/-- (a) the three equivalent single-class forms. -/
theorem single_class {gw g0 S eta a : ℝ} (hd : eta < S) :
    (a + (gw - g0) * eta ≤ (gw - g0) * S ↔ a / (S - eta) ≤ gw - g0) ∧
    (a / (S - eta) ≤ gw - g0 ↔ g0 ≤ gamma0Max gw S eta a) := by
  have hd' : 0 < S - eta := sub_pos.mpr hd
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hd']
    constructor <;> intro h <;> nlinarith
  · unfold gamma0Max
    constructor <;> intro h <;> linarith

/-- (b) increasing in `gw`. -/
theorem gamma0Max_mono_gw {gw gw' S eta a : ℝ} (h : gw ≤ gw') :
    gamma0Max gw S eta a ≤ gamma0Max gw' S eta a := by
  unfold gamma0Max; linarith

/-- (b) decreasing in `a` (for `S > eta`). -/
theorem gamma0Max_anti_a {gw S eta a a' : ℝ} (hd : eta < S) (h : a ≤ a') :
    gamma0Max gw S eta a' ≤ gamma0Max gw S eta a := by
  unfold gamma0Max
  have := div_le_div_of_nonneg_right h (sub_pos.mpr hd).le
  linarith

/-- (b) increasing in `S` and decreasing in `eta`, jointly: the denominator
`d = S - eta` grows (for `a ≥ 0`). -/
theorem gamma0Max_mono_denom {gw S S' eta eta' a : ℝ} (ha : 0 ≤ a) (hd : eta < S)
    (hS : S ≤ S') (heta : eta' ≤ eta) :
    gamma0Max gw S eta a ≤ gamma0Max gw S' eta' a := by
  unfold gamma0Max
  have : a / (S' - eta') ≤ a / (S - eta) :=
    div_le_div_of_nonneg_left ha (sub_pos.mpr hd) (by linarith)
  linarith

/-- (b) increasing in `S`. -/
theorem gamma0Max_mono_S {gw S S' eta a : ℝ} (ha : 0 ≤ a) (hd : eta < S) (hS : S ≤ S') :
    gamma0Max gw S eta a ≤ gamma0Max gw S' eta a :=
  gamma0Max_mono_denom ha hd hS le_rfl

/-- (b) decreasing in `eta`. -/
theorem gamma0Max_anti_eta {gw S eta eta' a : ℝ} (ha : 0 ≤ a) (hd : eta < S)
    (heta : eta' ≤ eta) : gamma0Max gw S eta a ≤ gamma0Max gw S eta' a :=
  gamma0Max_mono_denom ha hd le_rfl heta

/-- (c) finite per-class closure: every class has nonnegative margin iff `g0` is at most
the minimum of the class thresholds. -/
theorem per_class_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (gw S eta a : ι → ℝ) (hd : ∀ i ∈ s, eta i < S i) (g0 : ℝ) :
    (∀ i ∈ s, 0 ≤ margin (gw i) (S i) (eta i) (a i) g0) ↔
      g0 ≤ s.inf' hs (fun i => gamma0Max (gw i) (S i) (eta i) (a i)) := by
  rw [Finset.le_inf'_iff]
  exact forall₂_congr fun i hi => margin_nonneg_iff (hd i hi)

/-- (d) componentwise-worst sufficient form. -/
theorem worst_sufficient {ι : Type*} (s : Finset ι)
    (gw S eta a : ι → ℝ) (gw₀ S₀ eta₀ a₀ g0 : ℝ) (hd₀ : eta₀ < S₀)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hgw : ∀ i ∈ s, gw₀ ≤ gw i) (hS : ∀ i ∈ s, S₀ ≤ S i)
    (heta : ∀ i ∈ s, eta i ≤ eta₀) (haa : ∀ i ∈ s, a i ≤ a₀)
    (hg : g0 ≤ gamma0Max gw₀ S₀ eta₀ a₀) :
    ∀ i ∈ s, 0 ≤ margin (gw i) (S i) (eta i) (a i) g0 := by
  intro i hi
  have hdi : eta i < S i := by linarith [hS i hi, heta i hi]
  rw [margin_nonneg_iff hdi]
  have h0 : 0 ≤ a₀ := (ha i hi).trans (haa i hi)
  calc g0 ≤ gamma0Max gw₀ S₀ eta₀ a₀ := hg
    _ ≤ gamma0Max (gw i) S₀ eta₀ a₀ := gamma0Max_mono_gw (hgw i hi)
    _ ≤ gamma0Max (gw i) (S i) (eta i) a₀ := gamma0Max_mono_denom h0 hd₀ (hS i hi) (heta i hi)
    _ ≤ gamma0Max (gw i) (S i) (eta i) (a i) := gamma0Max_anti_a hdi (haa i hi)

end GammaFrontierAlgebra
