import Mathlib

/-!
# Death-branch conservation: telescoping `sum law_j(S)` with defect

Abstract lemmas (thinking-g slice 85 consumer).  With `D = Pb - R`,
`law_j = mu ᵥ* Pb^j` and `ginf = D *ᵥ finf = -c • 1_S`, the exact
one-step identity is

  `c * law_j(S) = law_j ⬝ᵥ finf - law_{j+1} ⬝ᵥ finf + defect_j`,

where `defect_j = law_j ⬝ᵥ (R *ᵥ finf - finf)`.  The defect vanishes
iff the `R`-invariance hypothesis `R *ᵥ finf = finf` is imposed (or
the defect terms happen to cancel); it is *not* assumed away.
Summing telescopes.  If moreover `law_J ⬝ᵥ finf -> 0` and the
`law_j(S)` are summable, the total is `mu ⬝ᵥ finf / c`, which is `1`
iff `mu ⬝ᵥ finf = c`.

Explicit hypotheses only: no census constants, no substochasticity
is used, persistence/instantiation are not established, and the
numeric death sum `1.00000` from the census is descriptive only.
-/

namespace DeathBranchConservation

open Finset Filter Topology Matrix

variable {n : ℕ} (Pb R : Matrix (Fin n) (Fin n) ℝ)
  (mu finf : Fin n → ℝ) (S : Finset (Fin n)) (c : ℝ)

/-- The evolved law `law_j = mu ᵥ* Pb^j`. -/
def law (j : ℕ) : Fin n → ℝ := mu ᵥ* Pb ^ j

/-- Mass of `law_j` on the death set `S`. -/
def massS (j : ℕ) : ℝ := ∑ i ∈ S, law Pb mu j i

/-- The defect term measuring failure of `R *ᵥ finf = finf`
along the law orbit. -/
def defect (j : ℕ) : ℝ :=
  law Pb mu j ⬝ᵥ (R *ᵥ finf - finf)

theorem law_succ (j : ℕ) : law Pb mu (j + 1) = law Pb mu j ᵥ* Pb := by
  unfold law
  rw [pow_succ, ← Matrix.vecMul_vecMul]

theorem law_zero : law Pb mu 0 = mu := by
  simp [law]

/-- Dot product against `-c • 1_S` (stated pointwise). -/
theorem dot_indicator (x : Fin n → ℝ) :
    x ⬝ᵥ (fun i => if i ∈ S then -c else 0) = -c * ∑ i ∈ S, x i := by
  rw [dotProduct]
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos hi]
    ring
  · intro i _ hi
    rw [if_neg hi, mul_zero]

/-- One-step death identity with explicit defect.  The only
hypothesis is `ginf = (Pb - R) *ᵥ finf = -c • 1_S` pointwise. -/
theorem step_identity
    (hginf : (Pb - R) *ᵥ finf = fun i => if i ∈ S then -c else 0)
    (j : ℕ) :
    c * massS Pb mu S j
      = law Pb mu j ⬝ᵥ finf - law Pb mu (j + 1) ⬝ᵥ finf
        + defect Pb R mu finf j := by
  have h1 : law Pb mu j ⬝ᵥ ((Pb - R) *ᵥ finf)
      = law Pb mu (j + 1) ⬝ᵥ finf - law Pb mu j ⬝ᵥ (R *ᵥ finf) := by
    rw [Matrix.sub_mulVec]
    have hdot : ∀ x y : Fin n → ℝ,
        law Pb mu j ⬝ᵥ (x - y)
          = law Pb mu j ⬝ᵥ x - law Pb mu j ⬝ᵥ y := by
      intro x y
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hdot, Matrix.dotProduct_mulVec, ← law_succ]
  have h2 : law Pb mu j ⬝ᵥ ((Pb - R) *ᵥ finf)
      = -c * massS Pb mu S j := by
    rw [hginf, dot_indicator]
    rfl
  have h3 : defect Pb R mu finf j
      = law Pb mu j ⬝ᵥ (R *ᵥ finf) - law Pb mu j ⬝ᵥ finf := by
    unfold defect
    simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
  linarith [h1, h2, h3]

/-- Finite-horizon conservation with defect sum kept explicit. -/
theorem sum_range_identity
    (hginf : (Pb - R) *ᵥ finf = fun i => if i ∈ S then -c else 0)
    (J : ℕ) :
    c * ∑ j ∈ range J, massS Pb mu S j
      = mu ⬝ᵥ finf - law Pb mu J ⬝ᵥ finf
        + ∑ j ∈ range J, defect Pb R mu finf j := by
  have hstep : ∀ j ∈ range J, c * massS Pb mu S j
      = (law Pb mu j ⬝ᵥ finf - law Pb mu (j + 1) ⬝ᵥ finf)
        + defect Pb R mu finf j := by
    intro j _
    rw [step_identity Pb R mu finf S c hginf j]
  calc c * ∑ j ∈ range J, massS Pb mu S j
      = ∑ j ∈ range J, c * massS Pb mu S j := by
        rw [Finset.mul_sum]
    _ = ∑ j ∈ range J,
          ((law Pb mu j ⬝ᵥ finf - law Pb mu (j + 1) ⬝ᵥ finf)
            + defect Pb R mu finf j) :=
        Finset.sum_congr rfl hstep
    _ = (∑ j ∈ range J,
          (law Pb mu j ⬝ᵥ finf - law Pb mu (j + 1) ⬝ᵥ finf))
        + ∑ j ∈ range J, defect Pb R mu finf j :=
        Finset.sum_add_distrib
    _ = mu ⬝ᵥ finf - law Pb mu J ⬝ᵥ finf
        + ∑ j ∈ range J, defect Pb R mu finf j := by
        rw [Finset.sum_range_sub' (fun j => law Pb mu j ⬝ᵥ finf) J,
          law_zero]

/-- `R`-invariance kills every defect term. -/
theorem defect_eq_zero_of_R_finf (hR : R *ᵥ finf = finf) (j : ℕ) :
    defect Pb R mu finf j = 0 := by
  unfold defect
  rw [hR, sub_self]
  simp [dotProduct]

/-- Finite-horizon conservation under `R`-invariance: no defect. -/
theorem sum_range_of_R_finf
    (hginf : (Pb - R) *ᵥ finf = fun i => if i ∈ S then -c else 0)
    (hR : R *ᵥ finf = finf) (J : ℕ) :
    c * ∑ j ∈ range J, massS Pb mu S j
      = mu ⬝ᵥ finf - law Pb mu J ⬝ᵥ finf := by
  rw [sum_range_identity Pb R mu finf S c hginf J]
  simp [defect_eq_zero_of_R_finf Pb R mu finf hR]

/-- Generic limit identification, isolated from `massS`/`law`
unfolding (the direct `HasSum.unique` application inside
`tsum_massS_eq` timed out at `isDefEq`/`whnf`). -/
theorem tsum_eq_of_tendsto_range {a : ℕ → ℝ} {L : ℝ}
    (hs : Summable a)
    (h : Tendsto (fun J => ∑ j ∈ range J, a j) atTop (𝓝 L)) :
    ∑' j, a j = L :=
  tendsto_nhds_unique hs.tendsto_sum_tsum_nat h

attribute [irreducible] massS law

set_option maxHeartbeats 1600000 in
/-- Limit form.  Under `R`-invariance, `law_J ⬝ᵥ finf -> 0`,
`c ≠ 0`, and summability of the death masses (stated explicitly;
partial-sum convergence alone is what the telescoping gives), the
total death mass is `mu ⬝ᵥ finf / c`. -/
theorem tsum_massS_eq
    (hginf : (Pb - R) *ᵥ finf = fun i => if i ∈ S then -c else 0)
    (hR : R *ᵥ finf = finf) (hc : c ≠ 0)
    (hlim : Tendsto (fun J => law Pb mu J ⬝ᵥ finf) atTop (𝓝 0))
    (hsumm : Summable (massS Pb mu S)) :
    ∑' j, massS Pb mu S j = (mu ⬝ᵥ finf) / c := by
  have hpartial : Tendsto (fun J => ∑ j ∈ range J, massS Pb mu S j)
      atTop (𝓝 ((mu ⬝ᵥ finf) / c)) := by
    have heq : ∀ J, ∑ j ∈ range J, massS Pb mu S j
        = (mu ⬝ᵥ finf - law Pb mu J ⬝ᵥ finf) / c := by
      intro J
      rw [eq_div_iff hc, mul_comm]
      exact sum_range_of_R_finf Pb R mu finf S c hginf hR J
    have hfun : (fun J => ∑ j ∈ range J, massS Pb mu S j)
        = fun J => (mu ⬝ᵥ finf - law Pb mu J ⬝ᵥ finf) / c :=
      funext heq
    rw [hfun]
    have hlim2 := ((tendsto_const_nhds (x := mu ⬝ᵥ finf)).sub hlim).div_const c
    simpa using hlim2
  exact @tsum_eq_of_tendsto_range (massS Pb mu S)
    ((mu ⬝ᵥ finf) / c) hsumm hpartial

/-- The total death mass is `1` iff `mu ⬝ᵥ finf = c`
(same hypotheses as `tsum_massS_eq`). -/
theorem tsum_massS_eq_one_iff
    (hginf : (Pb - R) *ᵥ finf = fun i => if i ∈ S then -c else 0)
    (hR : R *ᵥ finf = finf) (hc : c ≠ 0)
    (hlim : Tendsto (fun J => law Pb mu J ⬝ᵥ finf) atTop (𝓝 0))
    (hsumm : Summable (massS Pb mu S)) :
    ∑' j, massS Pb mu S j = 1 ↔ mu ⬝ᵥ finf = c := by
  rw [tsum_massS_eq Pb R mu finf S c hginf hR hc hlim hsumm]
  exact div_eq_one_iff_eq hc

/-- `prof_inf = c / Alo` corollary, with the head-sum link stated
exactly: if `profInf * Alo = c * (total death mass)` and the total
death mass is `1` (via `tsum_massS_eq_one_iff` hypotheses plus
`mu ⬝ᵥ finf = c`), then `profInf = c / Alo`. -/
theorem prof_inf_eq
    (hginf : (Pb - R) *ᵥ finf = fun i => if i ∈ S then -c else 0)
    (hR : R *ᵥ finf = finf) (hc : c ≠ 0)
    (hlim : Tendsto (fun J => law Pb mu J ⬝ᵥ finf) atTop (𝓝 0))
    (hsumm : Summable (massS Pb mu S))
    (hmu : mu ⬝ᵥ finf = c)
    (profInf Alo : ℝ) (hAlo : Alo ≠ 0)
    (hprof : profInf * Alo = c * ∑' j, massS Pb mu S j) :
    profInf = c / Alo := by
  have hone : ∑' j, massS Pb mu S j = 1 :=
    (tsum_massS_eq_one_iff Pb R mu finf S c hginf hR hc hlim hsumm).mpr hmu
  rw [hone, mul_one] at hprof
  rw [eq_div_iff hAlo]
  linarith

/-- Guard: without `R`-invariance the conclusion can fail at the
sequence level.  Constant `alpha = 1`, defect `1`, `c = 1`,
death mass `1` each step satisfies the one-step identity
`c * mass = alpha_j - alpha_{j+1} + defect`, yet the partial sums
are `J`, not `alpha_0 / c = 1`.  So the defect term in
`sum_range_identity` cannot be dropped in general. -/
theorem defect_guard :
    (∀ j : ℕ, (1 : ℝ) * 1
        = (fun _ : ℕ => (1 : ℝ)) j - (fun _ : ℕ => (1 : ℝ)) (j + 1) + 1) ∧
    (∀ J : ℕ, ∑ _j ∈ range J, (1 : ℝ) = J) ∧
    ∑ _j ∈ range 2, (1 : ℝ) ≠ 1 := by
  refine ⟨fun j => by norm_num, fun J => by simp, by norm_num⟩

end DeathBranchConservation

#print axioms DeathBranchConservation.step_identity
#print axioms DeathBranchConservation.sum_range_identity
#print axioms DeathBranchConservation.tsum_massS_eq
#print axioms DeathBranchConservation.prof_inf_eq
