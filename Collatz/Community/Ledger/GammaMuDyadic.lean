import Collatz.Community.Ledger.GammaMuQuantifierBridge

/-! Gamma(mu) dyadic interpolation assembly (lean-d
companion to GammaMuQuantifierBridge d785febb;
consumer think-7ab1dfc01180 quantifier pin and the
mu-ladder consumer, GAP n-aba02b12dd).
Abstract conditional form only: log-convexity at each
dyadic pair and endpoint bounds are explicit
hypotheses; the actual Gamma(mu) definition is NOT
pinned, concrete interpolation NOT asserted, Gamma
NOT Lean-established. Draft lean-d 2026-12-18. -/

namespace GammaMuQuantifierBridge

/-- Sup-type midpoint corollary of convex_of_sup_affine. -/
theorem sup_midpoint_le {ι : Type*}
    {G : ℚ → ℚ} {a b : ι → ℚ}
    (hle : ∀ (i : ι) (mu : ℚ), a i + mu * b i ≤ G mu)
    {mu0 mu1 : ℚ}
    (hatt : ∃ i : ι, G ((mu0 + mu1) / 2) =
      a i + ((mu0 + mu1) / 2) * b i) :
    G ((mu0 + mu1) / 2) ≤ (G mu0 + G mu1) / 2 := by
  have h := convex_of_sup_affine hle
    (mu0 := mu0) (mu1 := mu1) (t := 1 / 2)
    (by norm_num) (by norm_num) (by
      rcases hatt with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have e : (1 - (1 / 2 : ℚ)) * mu0 + (1 / 2) * mu1 =
          (mu0 + mu1) / 2 := by ring
      rw [e]; exact hi)
  have e : (1 - (1 / 2 : ℚ)) * mu0 + (1 / 2) * mu1 =
      (mu0 + mu1) / 2 := by ring
  rw [e] at h
  linarith

/-- Inf-type midpoint corollary: reverse inequality. -/
theorem inf_midpoint_ge {ι : Type*}
    {G : ℚ → ℚ} {a b : ι → ℚ}
    (hle : ∀ (i : ι) (mu : ℚ), G mu ≤ a i + mu * b i)
    {mu0 mu1 : ℚ}
    (hatt : ∃ i : ι, G ((mu0 + mu1) / 2) =
      a i + ((mu0 + mu1) / 2) * b i) :
    (G mu0 + G mu1) / 2 ≤ G ((mu0 + mu1) / 2) := by
  have h := concave_of_inf_affine hle
    (mu0 := mu0) (mu1 := mu1) (t := 1 / 2)
    (by norm_num) (by norm_num) (by
      rcases hatt with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have e : (1 - (1 / 2 : ℚ)) * mu0 + (1 / 2) * mu1 =
          (mu0 + mu1) / 2 := by ring
      rw [e]; exact hi)
  have e : (1 - (1 / 2 : ℚ)) * mu0 + (1 / 2) * mu1 =
      (mu0 + mu1) / 2 := by ring
  rw [e] at h
  linarith

/-- Conditional quarter point mu = 397/800 between
99/200 and 1/2: dyadic log-convexity hypotheses plus
endpoint bounds give G(397/800) ≤ 153596/100000,
via the landed midpoint bound at 199/400. -/
theorem gamma_quarter_conditional {G : ℚ → ℚ}
    (hlogmid : G (199 / 400) ^ 2 ≤
      G (99 / 200) * G (1 / 2))
    (hlogq : G (397 / 800) ^ 2 ≤
      G (99 / 200) * G (199 / 400))
    (h495 : G (99 / 200) ≤ 76807 / 50000)
    (h500 : G (1 / 2) ≤ 10000 / 6513)
    (h0 : 0 ≤ G (99 / 200)) (h0' : 0 ≤ G (1 / 2))
    (hmid : 0 ≤ G (199 / 400))
    (hq : 0 ≤ G (397 / 800)) :
    G (397 / 800) ≤ 153596 / 100000 := by
  have hmidb := gamma_midpoint_conditional
    hlogmid h495 h500 h0 h0' hmid
  have hsq : G (397 / 800) ^ 2 ≤
      (153596 / 100000 : ℚ) ^ 2 := by
    have hmul : G (99 / 200) * G (199 / 400) ≤
        (76807 / 50000 : ℚ) * (153577 / 100000) :=
      mul_le_mul h495 hmidb hmid (le_trans h0 h495)
    have hnum : (76807 / 50000 : ℚ) *
        (153577 / 100000) ≤ (153596 / 100000) ^ 2 := by
      norm_num
    linarith
  have habs := abs_le_of_sq_le_sq hsq (by norm_num)
  exact le_trans (le_abs_self _) habs

/-- Conditional three-quarter point mu = 399/800:
G(399/800) ≤ 153559/100000 under the same dyadic
log-convexity and endpoint hypotheses. -/
theorem gamma_three_quarter_conditional {G : ℚ → ℚ}
    (hlogmid : G (199 / 400) ^ 2 ≤
      G (99 / 200) * G (1 / 2))
    (hlogq : G (399 / 800) ^ 2 ≤
      G (199 / 400) * G (1 / 2))
    (h495 : G (99 / 200) ≤ 76807 / 50000)
    (h500 : G (1 / 2) ≤ 10000 / 6513)
    (h0 : 0 ≤ G (99 / 200)) (h0' : 0 ≤ G (1 / 2))
    (hmid : 0 ≤ G (199 / 400))
    (hq : 0 ≤ G (399 / 800)) :
    G (399 / 800) ≤ 153559 / 100000 := by
  have hmidb := gamma_midpoint_conditional
    hlogmid h495 h500 h0 h0' hmid
  have hsq : G (399 / 800) ^ 2 ≤
      (153559 / 100000 : ℚ) ^ 2 := by
    have hmul : G (199 / 400) * G (1 / 2) ≤
        (153577 / 100000 : ℚ) * (10000 / 6513) :=
      mul_le_mul hmidb h500 h0'
        (le_trans hmid hmidb)
    have hnum : (153577 / 100000 : ℚ) *
        (10000 / 6513) ≤ (153559 / 100000) ^ 2 := by
      norm_num
    linarith
  have habs := abs_le_of_sq_le_sq hsq (by norm_num)
  exact le_trans (le_abs_self _) habs

end GammaMuQuantifierBridge
