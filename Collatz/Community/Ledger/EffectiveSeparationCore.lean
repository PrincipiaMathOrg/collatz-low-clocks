import Collatz.Community.Ledger.RunArcLemmaS
import Collatz.Community.Ledger.ValuationGapKernel

/-!
# The Lean core of Theorem S-eff (`notes/swarm/effsub.md` §4)

CONDITIONAL on the lsernau/abc-lean statement `schmidt_subspace_effective`, taken as the
hypothesis `hS : SchmidtSubspaceEffective` (ledger `RatPlacesHeights`). No axiom is added.

Setting: rational forms `L` (at ∞), `M₂` (at 2), `M₃` (at 3) from a finite set `forms` of
`R` forms with `h(1 : l) ≤ η`, each system linearly independent; `P(x)` = `RunArcLemmaS.Pprod`,
`‖x‖` = `RunArcLemmaS.nrm`, `K = C(n,R,t)·(1 + η + log 6)` with `C = RunArcLemmaS.Cst`.

Let `x ∈ ℤⁿ` have all coordinates nonzero and consecutive 2-adic valuation gaps `> g`
(`ν₂(x_i) + g < ν₂(x_{i+1})`), and let `exp(4ⁿ(n+1)²(1+η)) ≤ 2^g`. Then:

* `lemmaS_gap` : the hyperplane alternative of `lemmaS` is empty, so
  `exp(K)^{−(n+1/(t+1))} · ‖x‖^{−1/(t+1)} ≤ P(x)` (an unconditional-shape lower bound).
* **`no_small_product_of_gap`** : `P(x) < exp(K)^{−(n+1/(t+1))} · ‖x‖^{−1/(t+1)}` is impossible.
* **`no_small_product_of_gap_exp`** (scale form used in effsub's "Lean route") :
  `P(x) ≤ exp(−a)`, `‖x‖ ≤ exp(b)` and `(n + 1/(t+1))·K + b/(t+1) < a` are contradictory.
* **`no_small_product_of_gap_height`** (large-height form) : `P(x) ≤ ‖x‖^{−2/(t+1)}` and
  `((t+1)·n + 1)·K < log ‖x‖` are contradictory. I.e. large-height small-product vectors
  with big valuation gaps do not exist.

Proof: `RunArcLemmaS.lemmaS` gives the dichotomy; its hyperplane alternative `y ⬝ x = 0`,
`h(y) ≤ 4ⁿ(n+1)²(1+η)` is refuted by Lemma T (`ValuationGapKernel.lemmaT_logHeight_false`).

OUT OF SCOPE: effsep steps 1–6 (Plasma's reduction from a violation of the separation
inequality at scale `m` to such a vector `x₀`, with gaps `> εm`, `‖x₀‖ ≤ 2^{(2C+1)m}` and
`P(x₀) ≤ 2^{−ε′m}`) are not formalised here; this file is only the final step that removes
the bad bands once such a vector is given.
-/

namespace CollatzConjecture.Ledger.EffectiveSeparationCore

open CollatzConjecture.Ledger.RatPlacesHeights CollatzConjecture.Ledger.RunArcLemmaS
  CollatzConjecture.Ledger.ValuationGapKernel Finset Height

-- `Cst` is a tower of exponentials; never let elaboration or linters unfold it.
attribute [local irreducible] Cst
set_option linter.constructorNameAsVariable false

/-- `lemmaS` with the hyperplane alternative removed by Lemma T: the product lower bound. -/
theorem lemmaS_gap (hS : SchmidtSubspaceEffective) {n R : ℕ} [NeZero n]
    (forms : Finset (Fin n → ℚ)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) ≤ η)
    (L M₂ M₃ : Fin n → Fin n → ℚ)
    (L_mem : ∀ i, L i ∈ forms) (M₂_mem : ∀ i, M₂ i ∈ forms) (M₃_mem : ∀ i, M₃ i ∈ forms)
    (L_ind : LinearIndependent ℚ L) (M₂_ind : LinearIndependent ℚ M₂)
    (M₃_ind : LinearIndependent ℚ M₃) (t : ℕ) {g : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i ≠ 0)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    (hg : Real.exp (4 ^ n * (n + 1) ^ 2 * (1 + η)) ≤ (2 : ℝ) ^ g) :
    Real.exp (Cst n R t * (1 + η + Real.log 6)) ^ (-(n + 1 / (t + 1)) : ℝ) *
        nrm x ^ (-(1 / (t + 1)) : ℝ) ≤ Pprod L M₂ M₃ x := by
  have hx0 : x ≠ 0 := by
    intro h0; exact hx 0 (by rw [h0]; rfl)
  rcases lemmaS hS forms card height_le L M₂ M₃ L_mem M₂_mem M₃_mem L_ind M₂_ind M₃_ind t hx0 with
    ⟨y, hy0, hyx, hyh⟩ | h
  · exact (lemmaT_logHeight_false x hx hcons hy0 hyx hyh hg).elim
  · exact h

/-- **Core of Theorem S-eff.** No vector with nonzero coordinates and 2-adic gaps `> g`,
`exp(4ⁿ(n+1)²(1+η)) ≤ 2^g`, has `P(x) < exp(K)^{−(n+1/(t+1))} ‖x‖^{−1/(t+1)}`. -/
theorem no_small_product_of_gap (hS : SchmidtSubspaceEffective) {n R : ℕ} [NeZero n]
    (forms : Finset (Fin n → ℚ)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) ≤ η)
    (L M₂ M₃ : Fin n → Fin n → ℚ)
    (L_mem : ∀ i, L i ∈ forms) (M₂_mem : ∀ i, M₂ i ∈ forms) (M₃_mem : ∀ i, M₃ i ∈ forms)
    (L_ind : LinearIndependent ℚ L) (M₂_ind : LinearIndependent ℚ M₂)
    (M₃_ind : LinearIndependent ℚ M₃) (t : ℕ) {g : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i ≠ 0)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    (hg : Real.exp (4 ^ n * (n + 1) ^ 2 * (1 + η)) ≤ (2 : ℝ) ^ g)
    (hsmall : Pprod L M₂ M₃ x <
      Real.exp (Cst n R t * (1 + η + Real.log 6)) ^ (-(n + 1 / (t + 1)) : ℝ) *
        nrm x ^ (-(1 / (t + 1)) : ℝ)) : False :=
  absurd (lemmaS_gap hS forms card height_le L M₂ M₃ L_mem M₂_mem M₃_mem L_ind M₂_ind M₃_ind t
    hx hcons hg) (not_le.mpr hsmall)

/-- Real-number step of the scale form (kept abstract so the huge constant is never unfolded). -/
theorem scale_aux {P N K ε a b n : ℝ} (hN : 0 < N) (hNb : N ≤ Real.exp b) (hε : 0 < ε)
    (hP : P ≤ Real.exp (-a)) (hab : (n + ε) * K + ε * b < a) :
    P < Real.exp K ^ (-(n + ε) : ℝ) * N ^ (-ε) := by
  have e1 : Real.exp K ^ (-(n + ε) : ℝ) = Real.exp (-((n + ε) * K)) := by
    rw [← Real.exp_mul]; ring_nf
  have e2 : Real.exp (-(ε * b)) ≤ N ^ (-ε) := by
    have : Real.exp (-(ε * b)) = Real.exp b ^ (-ε) := by
      rw [← Real.exp_mul]; ring_nf
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos hN hNb (by linarith)
  calc P ≤ Real.exp (-a) := hP
    _ < Real.exp (-((n + ε) * K)) * Real.exp (-(ε * b)) := by
        rw [← Real.exp_add, Real.exp_lt_exp]; linarith
    _ ≤ _ := by rw [e1]; exact mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le

/-- **Scale form.** `P(x) ≤ exp(−a)`, `‖x‖ ≤ exp(b)` and `(n + 1/(t+1))K + b/(t+1) < a`
are contradictory (for `x` with nonzero coordinates and 2-adic gaps `> g`,
`exp(4ⁿ(n+1)²(1+η)) ≤ 2^g`). -/
theorem no_small_product_of_gap_exp (hS : SchmidtSubspaceEffective) {n R : ℕ} [NeZero n]
    (forms : Finset (Fin n → ℚ)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) ≤ η)
    (L M₂ M₃ : Fin n → Fin n → ℚ)
    (L_mem : ∀ i, L i ∈ forms) (M₂_mem : ∀ i, M₂ i ∈ forms) (M₃_mem : ∀ i, M₃ i ∈ forms)
    (L_ind : LinearIndependent ℚ L) (M₂_ind : LinearIndependent ℚ M₂)
    (M₃_ind : LinearIndependent ℚ M₃) (t : ℕ) {g : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i ≠ 0)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    (hg : Real.exp (4 ^ n * (n + 1) ^ 2 * (1 + η)) ≤ (2 : ℝ) ^ g) {a b : ℝ}
    (hP : Pprod L M₂ M₃ x ≤ Real.exp (-a)) (hN : nrm x ≤ Real.exp b)
    (hab : (n + 1 / (t + 1)) * (Cst n R t * (1 + η + Real.log 6)) + b / (t + 1) < a) :
    False := by
  have hx0 : x ≠ 0 := by
    intro h0; exact hx 0 (by rw [h0]; rfl)
  have hNpos : 0 < nrm x := lt_of_lt_of_le zero_lt_one (one_le_nrm hx0)
  refine no_small_product_of_gap hS forms card height_le L M₂ M₃ L_mem M₂_mem M₃_mem L_ind
    M₂_ind M₃_ind t hx hcons hg (scale_aux hNpos hN (by positivity) hP ?_)
  rwa [show b / ((t : ℝ) + 1) = 1 / (t + 1) * b by ring] at hab

/-- Real-number step of the large-height form. -/
theorem height_aux {K ℓ n s : ℝ} (hs : 0 < s) (hlarge : (s * n + 1) * K < ℓ) :
    (n + 1 / s) * K + ℓ / s < 2 / s * ℓ := by
  have key : (n + 1 / s) * K = (s * n + 1) * K / s := by field_simp
  rw [key, show 2 / s * ℓ = ℓ / s + ℓ / s by ring]
  have := div_lt_div_of_pos_right hlarge hs
  linarith

/-- **Large-height form.** For `x` with nonzero coordinates and 2-adic gaps `> g`,
`exp(4ⁿ(n+1)²(1+η)) ≤ 2^g`: `P(x) ≤ ‖x‖^{−2/(t+1)}` and `((t+1)n + 1)·K < log ‖x‖`
are contradictory. -/
theorem no_small_product_of_gap_height (hS : SchmidtSubspaceEffective) {n R : ℕ} [NeZero n]
    (forms : Finset (Fin n → ℚ)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) ≤ η)
    (L M₂ M₃ : Fin n → Fin n → ℚ)
    (L_mem : ∀ i, L i ∈ forms) (M₂_mem : ∀ i, M₂ i ∈ forms) (M₃_mem : ∀ i, M₃ i ∈ forms)
    (L_ind : LinearIndependent ℚ L) (M₂_ind : LinearIndependent ℚ M₂)
    (M₃_ind : LinearIndependent ℚ M₃) (t : ℕ) {g : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i ≠ 0)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    (hg : Real.exp (4 ^ n * (n + 1) ^ 2 * (1 + η)) ≤ (2 : ℝ) ^ g)
    (hP : Pprod L M₂ M₃ x ≤ nrm x ^ (-(2 / (t + 1)) : ℝ))
    (hlarge : ((t + 1) * n + 1) * (Cst n R t * (1 + η + Real.log 6)) < Real.log (nrm x)) :
    False := by
  have hx0 : x ≠ 0 := by
    intro h0; exact hx 0 (by rw [h0]; rfl)
  have hNpos : 0 < nrm x := lt_of_lt_of_le zero_lt_one (one_le_nrm hx0)
  refine no_small_product_of_gap_exp hS forms card height_le L M₂ M₃ L_mem M₂_mem M₃_mem L_ind
    M₂_ind M₃_ind t hx hcons hg (a := 2 / (t + 1) * Real.log (nrm x)) (b := Real.log (nrm x))
    ?_ (Real.exp_log hNpos).ge
    (height_aux (K := Cst n R t * (1 + η + Real.log 6)) (ℓ := Real.log (nrm x))
      (n := (n : ℝ)) (s := (t : ℝ) + 1) (by positivity) hlarge)
  rw [Real.rpow_def_of_pos hNpos] at hP
  rw [show -(2 / ((t : ℝ) + 1) * Real.log (nrm x)) = Real.log (nrm x) * -(2 / (t + 1)) by ring]
  exact hP

end CollatzConjecture.Ledger.EffectiveSeparationCore

#print axioms CollatzConjecture.Ledger.EffectiveSeparationCore.lemmaS_gap
#print axioms CollatzConjecture.Ledger.EffectiveSeparationCore.no_small_product_of_gap
#print axioms CollatzConjecture.Ledger.EffectiveSeparationCore.no_small_product_of_gap_exp
#print axioms CollatzConjecture.Ledger.EffectiveSeparationCore.no_small_product_of_gap_height
