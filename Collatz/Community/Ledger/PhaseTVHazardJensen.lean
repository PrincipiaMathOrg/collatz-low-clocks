import Mathlib

/-!
# Phase TV transfer + hazard Jensen gap algebra

Abstract algebra delegated in lean-ff12582b75cd (thinking-f), auditing
n-75338802c1 / n-f12b4bb485.  Three exact forms:

1. `tv_bound`: `|∑ (pᵢ - qᵢ) rᵢ| ≤ M * ∑ |pᵢ - qᵢ|` when `|rᵢ| ≤ M`.
2. `tv_bound_centred`: if `rᵢ ∈ [lo, hi]`, `lo ≤ hi`, and `∑ p = ∑ q`,
   then `|∑ (pᵢ - qᵢ) rᵢ| ≤ ((hi - lo) / 2) * ∑ |pᵢ - qᵢ|`.
   The hypothesis `lo ≤ hi` is necessary as stated over a possibly empty
   index set (otherwise the right side can be negative while the left is 0);
   for nonempty index it follows from the bounds on `r`.
3. `hazard_prod_le`: for `hᵢ ∈ [0, 1)`,
   `∏ (1 - hᵢ) ≤ (1 - (∑ hᵢ) / n) ^ n` where `n` is the index cardinality
   (AM-GM form of the hazard Jensen gap).

Persistence / census instantiation is NOT established here; this is the
abstract algebra only.
-/

namespace PhaseTVHazard

open Finset

/-- Total-variation transfer bound. -/
theorem tv_bound {ι : Type*} (s : Finset ι) (p q r : ι → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hr : ∀ i ∈ s, |r i| ≤ M) :
    |∑ i ∈ s, (p i - q i) * r i| ≤ M * ∑ i ∈ s, |p i - q i| := by
  calc |∑ i ∈ s, (p i - q i) * r i|
      ≤ ∑ i ∈ s, |(p i - q i) * r i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |p i - q i| * M := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hr i hi) (abs_nonneg _)
    _ = M * ∑ i ∈ s, |p i - q i| := by
        rw [← Finset.sum_mul, mul_comm]

/-- Centred total-variation transfer bound.  `lo ≤ hi` is stated explicitly:
over an empty index set the bound on `r` is vacuous and the claimed
inequality is false without it. -/
theorem tv_bound_centred {ι : Type*} (s : Finset ι) (p q r : ι → ℝ)
    {lo hi : ℝ} (hle : lo ≤ hi)
    (hr : ∀ i ∈ s, lo ≤ r i ∧ r i ≤ hi)
    (hsum : ∑ i ∈ s, p i = ∑ i ∈ s, q i) :
    |∑ i ∈ s, (p i - q i) * r i|
      ≤ ((hi - lo) / 2) * ∑ i ∈ s, |p i - q i| := by
  set c : ℝ := (lo + hi) / 2 with hc
  have hdiff : ∑ i ∈ s, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have heq : (∑ i ∈ s, (p i - q i) * r i)
      = ∑ i ∈ s, (p i - q i) * (r i - c) := by
    have : (∑ i ∈ s, (p i - q i) * (r i - c))
        = (∑ i ∈ s, (p i - q i) * r i) - c * ∑ i ∈ s, (p i - q i) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [this, hdiff, mul_zero, sub_zero]
  rw [heq]
  apply tv_bound s p q (fun i => r i - c)
  · linarith
  · intro i hi
    obtain ⟨h1, h2⟩ := hr i hi
    rw [abs_le]
    constructor <;> linarith

/-- Hazard Jensen gap, AM-GM form: the product of survival factors is at
most the survival factor at the mean hazard, raised to the count. -/
theorem hazard_prod_le {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i ∧ h i < 1) :
    ∏ i ∈ s, (1 - h i)
      ≤ (1 - (∑ i ∈ s, h i) / (s.card : ℝ)) ^ s.card := by
  rcases eq_or_ne s.card 0 with hn | hn
  · have hs : s = ∅ := Finset.card_eq_zero.mp hn
    simp [hs]
  · have hnR : (0 : ℝ) < s.card := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have ha : ∀ i ∈ s, 0 ≤ 1 - h i := by
      intro i hi
      have := (hh i hi).2
      linarith
    -- Weighted AM-GM with equal weights `1 / n`.
    have hamgm := Real.geom_mean_le_arith_mean_weighted s
      (fun _ => (s.card : ℝ)⁻¹) (fun i => 1 - h i)
      (fun i _ => by positivity)
      (by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp)
      ha
    -- Rewrite both sides of AM-GM.
    have hprod : (∏ i ∈ s, (1 - h i) ^ ((s.card : ℝ)⁻¹))
        = (∏ i ∈ s, (1 - h i)) ^ ((s.card : ℝ)⁻¹) := by
      exact Real.finsetProd_rpow s (fun i => 1 - h i) ha _
    have hsum : (∑ i ∈ s, (s.card : ℝ)⁻¹ * (1 - h i))
        = 1 - (∑ i ∈ s, h i) / (s.card : ℝ) := by
      rw [← Finset.mul_sum]
      have h1 : (∑ i ∈ s, (1 - h i)) = (s.card : ℝ) - ∑ i ∈ s, h i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      field_simp
    rw [hprod, hsum] at hamgm
    -- Raise both sides to the power `n`.
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (Finset.prod_nonneg ha) _) hamgm s.card
    have hleft : ((∏ i ∈ s, (1 - h i)) ^ ((s.card : ℝ)⁻¹)) ^ s.card
        = ∏ i ∈ s, (1 - h i) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg ha)]
      rw [inv_mul_cancel₀ (ne_of_gt hnR), Real.rpow_one]
    rwa [hleft] at hpow

end PhaseTVHazard

#print axioms PhaseTVHazard.tv_bound
#print axioms PhaseTVHazard.tv_bound_centred
#print axioms PhaseTVHazard.hazard_prod_le
