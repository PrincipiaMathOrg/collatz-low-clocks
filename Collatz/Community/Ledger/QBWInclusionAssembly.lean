import Mathlib

/-!
[lean-h] Assembly draft for lean-41846b646e53 W-inclusion
delta>=1 (paper n-7579c1593c, auditor-d SOUND). Abstract
argmax assembly: steps 1-4 outputs are caller hypotheses
(Delta monotonicity for ACDE/EACD, DEAC convex-combination
identity, theta bounds, CDEA values f with delta-free
differences). Power relations identifying f and the Deltas
with the concrete beta values, and the final W-set
instantiation, remain caller obligations. W-inclusion and
Q(B) are NOT established by this file alone.
-/

namespace CollatzConjecture.QBWInclusionAssembly

/-- Argmax of CDEA values over sigma in [0, m] exists.
    By step 1 the argmax is delta-independent; that
    independence is a caller hypothesis here. -/
theorem argmax_exists (m : ℕ) (f : ℕ → ℝ) :
    ∃ sStar ≤ m, ∀ σ ≤ m, f σ ≤ f sStar := by
  obtain ⟨sStar, hsStar, hmax⟩ :=
    Finset.exists_max_image (Finset.range (m + 1)) f
      ⟨0, by simp⟩
  refine ⟨sStar, by simpa using hsStar, fun σ hσ => ?_⟩
  exact hmax σ (by simp [Nat.lt_succ_iff.mpr hσ])

/-- Winning against the original tuple s transfers to the
    argmax tuple sStar: partner value below f s and
    f s ≤ f sStar give Delta w.r.t. sStar negative. -/
theorem win_transfer_to_argmax {p fs fsStar : ℝ}
    (hwin : p < fs) (hmax : fs ≤ fsStar) :
    p - fsStar < 0 := by linarith

/-- DEAC sign at sigma = sStar at delta+1 forces
    c - vStar < 0, since 1 - theta' > 0. -/
theorem c_sub_vStar_neg {theta' c vStar dSelf : ℝ}
    (htheta : theta' < 1)
    (hid : dSelf = (1 - theta') * (c - vStar))
    (hneg : dSelf < 0) :
    c - vStar < 0 := by
  by_contra h
  have h : 0 ≤ c - vStar := le_of_not_gt h
  have h1 : 0 ≤ (1 - theta') * (c - vStar) :=
    mul_nonneg (by linarith) h
  linarith

/-- DEAC Delta at any sigma is negative once c - vStar < 0,
    f sigma ≤ f sStar (maximality), and 0 ≤ theta < 1.
    The paper has theta ≤ 1/2 for delta ≥ 1; theta < 1
    suffices for the sign. -/
theorem deac_neg_of_max {theta c vStar fSigma fStar : ℝ}
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hcv : c - vStar < 0) (hmax : fSigma ≤ fStar) :
    (1 - theta) * (c - vStar)
      + theta * (fSigma - fStar) < 0 := by
  have h1 : (1 - theta) * (c - vStar) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hcv
  have h2 : theta * (fSigma - fStar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos htheta0 (by linarith)
  linarith

/-- Abstract W-inclusion assembly. Deltas are partner
    value minus CDEA(sStar) value. Hypotheses: ACDE/EACD
    Deltas non-decreasing in delta (steps 2-3, so the
    delta Delta is ≤ the delta+1 Delta, which is < 0 by
    winning at delta+1 transferred to sStar); DEAC
    convex-combination identity at delta (step 4) with
    theta bounds; DEAC self identity at delta+1 giving
    c - vStar < 0; maximality of sStar. Conclusion: all
    Deltas at delta are < 0, i.e. the argmax tuple wins
    at delta. Concrete identification of f, the Deltas,
    theta and vStar with beta values / power relations
    is the caller's remaining obligation. -/
theorem win_assembly {m sStar : ℕ} {f : ℕ → ℝ}
    {dACDE dACDE' dEACD dEACD' dDEAC : ℕ → ℝ}
    {theta : ℕ → ℝ} {theta' c vStar dSelf' : ℝ}
    (hsStar : sStar ≤ m)
    (hmax : ∀ σ ≤ m, f σ ≤ f sStar)
    (hwinACDE' : ∀ σ ≤ m, dACDE' σ < 0)
    (hwinEACD' : ∀ σ ≤ m, dEACD' σ < 0)
    (hmonoACDE : ∀ σ ≤ m, dACDE σ ≤ dACDE' σ)
    (hmonoEACD : ∀ σ ≤ m, dEACD σ ≤ dEACD' σ)
    (hdeac : ∀ σ ≤ m, dDEAC σ
      = (1 - theta σ) * (c - vStar)
        + theta σ * (f σ - f sStar))
    (htheta0 : ∀ σ ≤ m, 0 ≤ theta σ)
    (htheta1 : ∀ σ ≤ m, theta σ < 1)
    (htheta' : theta' < 1)
    (hself' : dSelf' = (1 - theta') * (c - vStar))
    (hselfNeg' : dSelf' < 0) :
    ∀ σ ≤ m, dACDE σ < 0 ∧ dEACD σ < 0 ∧ dDEAC σ < 0 := by
  have hcv : c - vStar < 0 :=
    c_sub_vStar_neg htheta' hself' hselfNeg'
  intro σ hσ
  refine ⟨lt_of_le_of_lt (hmonoACDE σ hσ) (hwinACDE' σ hσ),
    lt_of_le_of_lt (hmonoEACD σ hσ) (hwinEACD' σ hσ), ?_⟩
  rw [hdeac σ hσ]
  exact deac_neg_of_max (htheta0 σ hσ) (htheta1 σ hσ) hcv
    (hmax σ hσ)

end CollatzConjecture.QBWInclusionAssembly
