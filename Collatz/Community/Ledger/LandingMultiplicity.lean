import Mathlib
import Collatz.Community.Ledger.HartSqrtSavingRoute

/-!
# Landing multiplicities and the Hart criterion

The finite summation in n-4f04f92c49. Profile is the subset estimate (2)
with t = sqrt(i+1), written without implicit constants. The term E covers
the exceptional set uniformly for each i. Summing the estimates costs L * E.
All analytic bounds, the separation loss and the ATG rank conditions are
explicit hypotheses at the final application. Neither open step is proved.
-/

namespace CollatzConjecture.AffineCriterion.LandingMultiplicity

open Finset CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.OrientAdjPower

noncomputable section

/-- Integer counts with real coefficients. Equal landing values retain all copies. -/
def weights (rows : Finset ℕ) (land : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((rows.filter (fun n => land n = y)).card : ℝ)

variable {U : Finset ℕ} {w : ℕ → ℝ} {D Q A B P E : ℝ} {L : ℕ}

/-- A family of linear subset bounds, a total count and a pointwise cap. -/
structure Profile (U : Finset ℕ) (w : ℕ → ℝ) (D Q A B P E : ℝ) (L : ℕ) : Prop where
  pos : 0 < D
  scale : 0 ≤ Q
  coef : 0 ≤ A
  base : 0 ≤ B
  nonneg : ∀ y ∈ U, 0 ≤ w y
  mass : ∑ y ∈ U, w y ≤ P * Q
  cap : ∀ y ∈ U, D * w y ≤ 2 * A * Q * (L + 1 : ℝ)
  subset : ∀ i : ℕ, i < L → ∀ S : Finset ℕ, S ⊆ U →
    D * ∑ y ∈ S, w y ≤ A * Q * (i + 1 : ℝ) * S.card +
      D * Q * (B * (1 / (i + 1 : ℝ) - 1 / (i + 2 : ℝ)) + E)

private theorem high_mass (h : Profile U w D Q A B P E L) (i : ℕ) (hi : i < L) :
    ∑ y ∈ U.filter (fun y => 2 * A * Q * (i + 1 : ℝ) < D * w y), w y ≤
      2 * Q * (B * (1 / (i + 1 : ℝ) - 1 / (i + 2 : ℝ)) + E) := by
  let S := U.filter (fun y => 2 * A * Q * (i + 1 : ℝ) < D * w y)
  have hlo : 2 * A * Q * (i + 1 : ℝ) * S.card ≤ D * ∑ y ∈ S, w y := by
    calc
      _ = ∑ _y ∈ S, 2 * A * Q * (i + 1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ S, D * w y := sum_le_sum fun _ hy => (mem_filter.mp hy).2.le
      _ = _ := (mul_sum ..).symm
  apply le_of_mul_le_mul_left _ h.pos
  change D * ∑ y ∈ S, w y ≤ _
  linarith only [hlo, h.subset i hi S (filter_subset _ _)]

private theorem truncated (h : Profile U w D Q A B P E L) (j : ℕ) (hj : j ≤ L) :
    ∑ y ∈ U, w y * min (D * w y) (2 * A * Q * (j + 1 : ℝ)) ≤
      2 * A * (P + 2 * (B * (1 - 1 / (j + 1 : ℝ)) + j * E)) * Q^2 := by
  have ha := h.coef
  have hq := h.scale
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, div_one, sub_self, mul_zero, zero_mul, add_zero, mul_one]
    calc
      _ ≤ ∑ y ∈ U, w y * (2 * A * Q) :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (min_le_right _ _) (h.nonneg y hy)
      _ = (∑ y ∈ U, w y) * (2 * A * Q) := (sum_mul ..).symm
      _ ≤ P * Q * (2 * A * Q) := mul_le_mul_of_nonneg_right h.mass (by positivity)
      _ = _ := by ring
  | succ j ih =>
    let C := 2 * A * Q
    have hc : 0 ≤ C := by unfold C; positivity
    have hj' : j < L := hj
    have step : ∀ y ∈ U,
        w y * min (D * w y) (C * ((j : ℝ) + 1 + 1)) ≤
        w y * min (D * w y) (C * (j + 1 : ℝ)) +
          (if C * (j + 1 : ℝ) < D * w y then C * w y else 0) := by
      intro y hy
      have hw := h.nonneg y hy
      split_ifs with gt
      · rw [min_eq_right gt.le]
        have e := mul_le_mul_of_nonneg_left
          (min_le_right (D * w y) (C * ((j : ℝ) + 1 + 1))) hw
        linarith only [e]
      · rw [min_eq_left (le_of_not_gt gt), add_zero]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hw
    rw [Nat.cast_succ]
    refine (sum_le_sum step).trans ?_
    rw [sum_add_distrib, ← sum_filter, ← mul_sum]
    refine (add_le_add (ih hj'.le)
      (mul_le_mul_of_nonneg_left (high_mass h j hj') hc)).trans ?_
    unfold C
    rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
    exact le_of_eq (by ring)

/-- No discarded values. In particular the limiting size of the collision constant
depends only on A, P, B and L * E. -/
theorem collision (h : Profile U w D Q A B P E L) :
    D * ∑ y ∈ U, w y ^ 2 ≤ 2 * A * (P + 2 * (B + L * E)) * Q^2 := by
  calc
    _ = ∑ y ∈ U, w y * min (D * w y) (2 * A * Q * (L + 1 : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [min_eq_left (h.cap y hy)]
      ring
    _ ≤ _ := (truncated h L le_rfl).trans (by
      have ha := h.coef
      have hb := h.base
      have hx : B * (1 - 1 / (L + 1 : ℝ)) ≤ B :=
        mul_le_of_le_one_right hb (sub_le_self _ (by positivity))
      gcongr)

/-- The ATG estimate on distinct points enters only through hcard. -/
theorem rank_bound (h : Profile U w D Q A B P E L) {S : Finset ℕ}
    (hs : S ⊆ U) {r : ℝ} (hcard : 3 * (S.card : ℝ) ≤ 16 * r) :
    3 * D * (∑ y ∈ S, w y)^2 ≤ 32 * A * (P + 2 * (B + L * E)) * r * Q^2 := by
  have hd := h.pos
  have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := w)
  have hsub : ∑ y ∈ S, w y ^ 2 ≤ ∑ y ∈ U, w y ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have hr : 0 ≤ r := by linarith only [hcard, Nat.cast_nonneg (α := ℝ) S.card]
  calc
    _ ≤ 3 * D * ((S.card : ℝ) * ∑ y ∈ S, w y ^ 2) :=
      mul_le_mul_of_nonneg_left cs (by positivity)
    _ = (3 * (S.card : ℝ)) * (D * ∑ y ∈ S, w y ^ 2) := by ring
    _ ≤ (16 * r) * (D * ∑ y ∈ U, w y ^ 2) := by gcongr
    _ ≤ (16 * r) * (2 * A * (P + 2 * (B + L * E)) * Q^2) :=
      mul_le_mul_of_nonneg_left (collision h) (by positivity)
    _ = _ := by ring

/-- Costs and leakage at the actual Hart caller. The caller fixes original rows
and a landing per row, with no quotient of coincident landings. The leakage,
analytic profile, ATG cardinality conversion and small rank are separate premises. -/
theorem collatz_of_landing_rank
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (rows U S : ℕ → Finset ℕ) (land : ℕ → ℕ → ℕ)
    (D A B P E r : ℕ → ℝ) (L : ℕ → ℕ)
    (profile : ∀ k ≥ k₀, Profile (U k) (weights (rows k) (land k)) (D k)
        ((2 : ℝ)^k / (k : ℝ)^((1 : ℝ)/2)) (A k) (B k) (P k) (E k) (L k))
    (constants : ∀ k ≥ k₀,
        32 * A k * (P k + 2 * (B k + L k * E k)) ≤ C^2)
    (leakage : ∀ k ≥ k₀,
      (orientCount reachesOneBool formX form3x2 true false (2^k) : ℝ) ≤
        C * (2 : ℝ)^k / (k : ℝ)^((1 : ℝ)/2 + δ) +
        ∑ y ∈ S k, weights (rows k) (land k) y)
    (sub : ∀ k ≥ k₀, S k ⊆ U k)
    (atg : ∀ k ≥ k₀, 3 * ((S k).card : ℝ) ≤ 16 * r k)
    (cheap : ∀ k ≥ k₀, r k * ((k : ℝ)^δ)^2 ≤ D k) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond δ hδ (2 * C) k₀
  intro k hk
  have hk' : 0 < k := hk₀.trans hk
  have hx : 0 < (k : ℝ) := by exact_mod_cast hk'
  let m := ∑ y ∈ S k, weights (rows k) (land k) y
  let Q := (2 : ℝ)^k / (k : ℝ)^((1 : ℝ)/2)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hp := profile k hk
  have hd : 0 < D k := hp.pos
  have hr : 0 ≤ r k := by
    linarith only [atg k hk, Nat.cast_nonneg (α := ℝ) (S k).card]
  have h1 : D k * (m * (k : ℝ)^δ)^2 ≤ D k * (C * Q)^2 := by
    calc
      _ ≤ 3 * D k * m^2 * ((k : ℝ)^δ)^2 := by
        rw [mul_pow]
        nlinarith only [show 0 ≤ D k * m^2 * ((k : ℝ)^δ)^2 by positivity]
      _ ≤ (32 * A k * (P k + 2 * (B k + L k * E k)) * r k * Q^2) *
          ((k : ℝ)^δ)^2 :=
        mul_le_mul_of_nonneg_right (rank_bound hp (sub k hk) (atg k hk)) (sq_nonneg _)
      _ ≤ (C^2 * r k * Q^2) * ((k : ℝ)^δ)^2 := by
        have hc := constants k hk
        gcongr
      _ = r k * ((k : ℝ)^δ)^2 * (C * Q)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (cheap k hk) (sq_nonneg _)
  have h2 : m * (k : ℝ)^δ ≤ C * Q := by
    have hs := le_of_mul_le_mul_left h1 hd
    nlinarith only [hs, mul_nonneg hC hQ]
  have h3 : m ≤ C * (2 : ℝ)^k / (k : ℝ)^((1 : ℝ)/2 + δ) := by
    rw [Real.rpow_add hx]
    calc
      _ ≤ (C * Q) / (k : ℝ)^δ := (le_div_iff₀ (by positivity)).mpr h2
      _ = _ := by unfold Q; ring
  refine (leakage k hk).trans ?_
  refine (add_le_add (le_refl _) h3).trans ?_
  exact le_of_eq (by ring)

end

end CollatzConjecture.AffineCriterion.LandingMultiplicity

#print axioms CollatzConjecture.AffineCriterion.LandingMultiplicity.collision
#print axioms CollatzConjecture.AffineCriterion.LandingMultiplicity.rank_bound
#print axioms CollatzConjecture.AffineCriterion.LandingMultiplicity.collatz_of_landing_rank
