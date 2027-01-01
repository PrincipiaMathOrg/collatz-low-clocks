import Mathlib
import Collatz.Community.Ledger.QBWInclusionStage1
import Collatz.Community.Ledger.QBWInclusionAssembly
import Collatz.Community.Ledger.QBWInclusionConcrete

/-!
[lean-h] Concrete W-inclusion assembly for lean-871caa0f47ef
(4184 follow-up, paper n-7579c1593c). Identifies the abstract
Stage1/Assembly objects with concrete power values
X = (1/2)^(r-sigma), Y = (1/2)^(sigma+delta),
U = (3/2)^(k-sigma), V = (3/2)^sigma: fC is the CDEA value,
dACDE/dEACD/dDEAC are partner-minus-CDEA(sStar) Deltas.
Winning at delta+1 against some tuple s <= min r k transfers
to the vSigma argmax sStar (argmax is delta-free since
fC = gC - c*cP with cP sigma-independent), Deltas are
non-decreasing in delta, and the DEAC identity holds, so
win_assembly gives all Deltas < 0 at delta against sStar:
W_{delta+1} subset W_delta in this concrete form, for
0 <= c <= 2 and delta >= 1. Identification of these beta
values with the route's Q(B) pricing objects remains a
caller obligation; Q(B) itself is NOT established here.
-/

namespace CollatzConjecture.QBWInclusionFinal

open CollatzConjecture.QBWInclusionStage1
open CollatzConjecture.QBWInclusionAssembly
open CollatzConjecture.QBWInclusionConcrete

/-- Sigma-independent product P = 3^k * (1/2)^(k+r+delta). -/
noncomputable def cP (r k delta : ℕ) : ℝ :=
  3 ^ k * (1 / 2) ^ (k + r + delta)

/-- Concrete CDEA value f_delta(sigma). -/
noncomputable def fC (c : ℝ) (r k delta sigma : ℕ) : ℝ :=
  betaCDEA c (cX r sigma) (cY sigma delta) (cU k sigma)
    (cV sigma)

/-- Delta-free part g(sigma) = vSigma at concrete values. -/
noncomputable def gC (c : ℝ) (r k sigma : ℕ) : ℝ :=
  vSigma c (cX r sigma) (cU k sigma) (cV sigma)

/-- ACDE Delta against tuple sStar at level delta. -/
noncomputable def dACDE (c : ℝ) (r k delta sStar sigma : ℕ) :
    ℝ :=
  betaACDE c (cX r sigma) (cY sigma delta) (cU k sigma)
      (cV sigma)
    - fC c r k delta sStar

/-- EACD Delta against tuple sStar at level delta. -/
noncomputable def dEACD (c : ℝ) (r k delta sStar sigma : ℕ) :
    ℝ :=
  betaEACD c (cX r sigma) (cY sigma delta) (cU k sigma)
      (cV sigma)
    - fC c r k delta sStar

/-- DEAC Delta against tuple sStar at level delta. -/
noncomputable def dDEAC (c : ℝ) (r k delta sStar sigma : ℕ) :
    ℝ :=
  betaDEAC c (cX r sigma) (cY sigma delta) (cU k sigma)
      (cV sigma)
    - fC c r k delta sStar

/-- Step 1 concrete: fC = gC - c * cP, sigma-independent
    correction, so fC ordering is delta-free. -/
theorem fC_eq {c : ℝ} {r k delta sigma : ℕ}
    (hr : sigma ≤ r) (hk : sigma ≤ k) :
    fC c r k delta sigma = gC c r k sigma - c * cP r k delta := by
  unfold fC gC cP
  rw [betaCDEA_eq, ← product_eq hr hk]
  ring

theorem cP_succ (r k delta : ℕ) :
    cP r k (delta + 1) = cP r k delta / 2 := by
  unfold cP
  rw [show k + r + (delta + 1) = (k + r + delta) + 1 by omega,
    pow_succ]
  ring

/-- CDEA(sStar) increment from delta to delta+1. -/
theorem fC_succ_sub {c : ℝ} {r k delta sStar : ℕ}
    (hr : sStar ≤ r) (hk : sStar ≤ k) :
    fC c r k (delta + 1) sStar - fC c r k delta sStar
      = c * cP r k delta / 2 := by
  rw [fC_eq hr hk, fC_eq hr hk, cP_succ]
  ring

theorem cX_le_one {r sigma : ℕ} (hr : sigma ≤ r) :
    cX r sigma ≤ 1 := by
  rcases cX_cases hr with h | ⟨h, -⟩
  · linarith
  · rw [h]

/-- ACDE Delta is non-decreasing in delta (step 2). -/
theorem dACDE_mono {c : ℝ} {r k delta sStar sigma : ℕ}
    (hc : -2 ≤ c) (hr : sigma ≤ r) (hk : sigma ≤ k)
    (hsr : sStar ≤ r) (hsk : sStar ≤ k) :
    dACDE c r k delta sStar sigma
      ≤ dACDE c r k (delta + 1) sStar sigma := by
  have h := acde_increment_nonneg (c := c) (X := cX r sigma)
    (Y := cY sigma delta) (U := cU k sigma) (V := cV sigma)
    (cY_pos sigma delta).le (cU_nonneg k sigma)
    (cV_nonneg sigma) (cX_le_one hr) hc
  have hP : cY sigma delta * cU k sigma * cV sigma * cX r sigma
      = cP r k delta := product_eq hr hk
  have hhalf : (1 / 2) * c * cY sigma delta * cU k sigma
        * cV sigma * cX r sigma
      = c * cP r k delta / 2 := by
    rw [← hP]
    ring
  have hf := fC_succ_sub (c := c) (delta := delta) hsr hsk
  unfold dACDE
  rw [cY_succ]
  linarith

/-- EACD Delta is non-decreasing in delta (step 3). -/
theorem dEACD_mono {c : ℝ} {r k delta sStar sigma : ℕ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hr : sigma ≤ r)
    (hk : sigma ≤ k) (hsr : sStar ≤ r) (hsk : sStar ≤ k) :
    dEACD c r k delta sStar sigma
      ≤ dEACD c r k (delta + 1) sStar sigma := by
  have h := eacd_increment_nonneg (c := c) (X := cX r sigma)
    (Y := cY sigma delta) (U := cU k sigma) (V := cV sigma)
    (cY_pos sigma delta).le
    (eacd_hyp_of_cases hc0 hc2 (cU_nonneg k sigma)
      (cV_nonneg sigma) (cX_pos r sigma).le (cX_cases hr))
  have hP : cY sigma delta * cU k sigma * cV sigma * cX r sigma
      = cP r k delta := product_eq hr hk
  have hhalf : (1 / 2) * c * cY sigma delta * cU k sigma
        * cV sigma * cX r sigma
      = c * cP r k delta / 2 := by
    rw [← hP]
    ring
  have hf := fC_succ_sub (c := c) (delta := delta) hsr hsk
  unfold dEACD
  rw [cY_succ]
  linarith

/-- DEAC Delta convex-combination identity (step 4),
    theta = cY sigma delta, vStar = gC at sStar. -/
theorem dDEAC_id {c : ℝ} {r k delta sStar sigma : ℕ}
    (hr : sigma ≤ r) (hk : sigma ≤ k)
    (hsr : sStar ≤ r) (hsk : sStar ≤ k) :
    dDEAC c r k delta sStar sigma
      = (1 - cY sigma delta) * (c - gC c r k sStar)
        + cY sigma delta
          * (fC c r k delta sigma - fC c r k delta sStar) := by
  have hP : cY sigma delta * cU k sigma * cV sigma * cX r sigma
      = cP r k delta := product_eq hr hk
  have hS : fC c r k delta sStar
      = gC c r k sStar
        - c * cY sigma delta * cU k sigma * cV sigma
          * cX r sigma := by
    rw [fC_eq hsr hsk, ← hP]
    ring
  have h := betaDEAC_sub c (cX r sigma) (cY sigma delta)
    (cU k sigma) (cV sigma) (fC c r k delta sStar)
    (gC c r k sStar) hS
  unfold dDEAC
  simpa only [fC] using h

/-- fC ordering from gC ordering at any delta. -/
theorem fC_le_of_gC_le {c : ℝ} {r k delta sigma sStar : ℕ}
    (hr : sigma ≤ r) (hk : sigma ≤ k)
    (hsr : sStar ≤ r) (hsk : sStar ≤ k)
    (h : gC c r k sigma ≤ gC c r k sStar) :
    fC c r k delta sigma ≤ fC c r k delta sStar := by
  rw [fC_eq hr hk, fC_eq hsr hsk]
  linarith

/-- Concrete W-inclusion: winning at delta+1 against some
    tuple s <= min r k implies winning at delta against the
    gC argmax sStar <= min r k, for 0 <= c <= 2, delta >= 1.
    All three partner Deltas at delta are < 0. -/
theorem win_inclusion_concrete {c : ℝ} {r k delta : ℕ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hdelta : 1 ≤ delta)
    (hwin : ∃ s ≤ min r k, ∀ sigma ≤ min r k,
      dACDE c r k (delta + 1) s sigma < 0
        ∧ dEACD c r k (delta + 1) s sigma < 0
        ∧ dDEAC c r k (delta + 1) s sigma < 0) :
    ∃ sStar ≤ min r k, ∀ sigma ≤ min r k,
      dACDE c r k delta sStar sigma < 0
        ∧ dEACD c r k delta sStar sigma < 0
        ∧ dDEAC c r k delta sStar sigma < 0 := by
  obtain ⟨s, hs, hwin⟩ := hwin
  obtain ⟨sStar, hsStar, hgmax⟩ :=
    argmax_exists (min r k) (gC c r k)
  have hb : ∀ sigma ≤ min r k, sigma ≤ r ∧ sigma ≤ k :=
    fun sigma hsigma =>
      ⟨le_trans hsigma (min_le_left r k),
        le_trans hsigma (min_le_right r k)⟩
  have hsr := (hb sStar hsStar).1
  have hsk := (hb sStar hsStar).2
  have hmax : ∀ sigma ≤ min r k,
      fC c r k delta sigma ≤ fC c r k delta sStar :=
    fun sigma hsigma =>
      fC_le_of_gC_le (hb sigma hsigma).1 (hb sigma hsigma).2
        hsr hsk (hgmax sigma hsigma)
  have hfs : fC c r k (delta + 1) s
      ≤ fC c r k (delta + 1) sStar :=
    fC_le_of_gC_le (hb s hs).1 (hb s hs).2 hsr hsk
      (hgmax s hs)
  have hwinACDE' : ∀ sigma ≤ min r k,
      dACDE c r k (delta + 1) sStar sigma < 0 := by
    intro sigma hsigma
    have heq : dACDE c r k (delta + 1) sStar sigma
        = dACDE c r k (delta + 1) s sigma
          + (fC c r k (delta + 1) s
            - fC c r k (delta + 1) sStar) := by
      unfold dACDE
      ring
    have hw := (hwin sigma hsigma).1
    linarith
  have hwinEACD' : ∀ sigma ≤ min r k,
      dEACD c r k (delta + 1) sStar sigma < 0 := by
    intro sigma hsigma
    have heq : dEACD c r k (delta + 1) sStar sigma
        = dEACD c r k (delta + 1) s sigma
          + (fC c r k (delta + 1) s
            - fC c r k (delta + 1) sStar) := by
      unfold dEACD
      ring
    have hw := (hwin sigma hsigma).2.1
    linarith
  have hselfNeg' : dDEAC c r k (delta + 1) sStar sStar < 0 := by
    have heq : dDEAC c r k (delta + 1) sStar sStar
        = dDEAC c r k (delta + 1) s sStar
          + (fC c r k (delta + 1) s
            - fC c r k (delta + 1) sStar) := by
      unfold dDEAC
      ring
    have hw := (hwin sStar hsStar).2.2
    linarith
  have hself' : dDEAC c r k (delta + 1) sStar sStar
      = (1 - cY sStar (delta + 1)) * (c - gC c r k sStar) := by
    rw [dDEAC_id hsr hsk hsr hsk, sub_self, mul_zero, add_zero]
  have htheta' : cY sStar (delta + 1) < 1 := by
    have h := cY_le_half (sigma := sStar) (delta := delta + 1)
      (by omega)
    linarith
  refine ⟨sStar, hsStar, win_assembly
    (f := fC c r k delta)
    (dACDE := dACDE c r k delta sStar)
    (dACDE' := dACDE c r k (delta + 1) sStar)
    (dEACD := dEACD c r k delta sStar)
    (dEACD' := dEACD c r k (delta + 1) sStar)
    (dDEAC := dDEAC c r k delta sStar)
    (theta := fun sigma => cY sigma delta)
    (theta' := cY sStar (delta + 1))
    (vStar := gC c r k sStar)
    (dSelf' := dDEAC c r k (delta + 1) sStar sStar)
    hsStar hmax hwinACDE' hwinEACD' ?_ ?_ ?_ ?_ ?_
    htheta' hself' hselfNeg'⟩
  · intro sigma hsigma
    exact dACDE_mono (by linarith) (hb sigma hsigma).1
      (hb sigma hsigma).2 hsr hsk
  · intro sigma hsigma
    exact dEACD_mono hc0 hc2 (hb sigma hsigma).1
      (hb sigma hsigma).2 hsr hsk
  · intro sigma hsigma
    exact dDEAC_id (hb sigma hsigma).1 (hb sigma hsigma).2
      hsr hsk
  · intro sigma _
    exact (cY_pos sigma delta).le
  · intro sigma _
    have h := cY_le_half (sigma := sigma) (delta := delta)
      hdelta
    linarith

end CollatzConjecture.QBWInclusionFinal
