import Mathlib

namespace CollatzConjecture.SiblingDissipationFactorization

/-- Abstract core for lean-5814061609a9.
Sibling dissipation factors componentwise as `rho i = eta i * kappa i`
over `ℚ`.  Consequences formalized here:
* the component formula itself, and `kappa i = rho i / eta i` when
  `eta i ≠ 0`;
* a pointwise kappa lower bound: if `r ≤ rho i`, `0 < eta i ≤ E`,
  then `r / E ≤ kappa i` (for `0 ≤ r`);
* the averaged version: with weights `w i ≥ 0` summing to `1`, if
  every `rho i ≥ r` and `0 < eta i ≤ E`, then the weighted average
  of `kappa` is at least `r / E`;
* if `eta` is constant `E ≠ 0`, the weighted average of `rho`
  factors as `E` times the weighted average of `kappa`.
Identification of `rho`, `eta`, `kappa` with the actual sibling
dissipation components, and any AVG lower bound for `rho`, are
explicit unproved links, not established here. -/

theorem kappa_eq_div {rho eta kappa : ℚ} (h : rho = eta * kappa)
    (heta : eta ≠ 0) : kappa = rho / eta := by
  rw [h]
  field_simp

theorem kappa_lower {rho eta kappa r E : ℚ}
    (h : rho = eta * kappa) (hr : r ≤ rho) (hr0 : 0 ≤ r)
    (heta : 0 < eta) (hetaE : eta ≤ E) : r / E ≤ kappa := by
  have hE : 0 < E := lt_of_lt_of_le heta hetaE
  rw [div_le_iff₀ hE]
  have h1 : r ≤ eta * kappa := h ▸ hr
  have hk : 0 ≤ kappa := by
    by_contra hk
    push_neg at hk
    have : eta * kappa < 0 := mul_neg_of_pos_of_neg heta hk
    linarith
  calc r ≤ eta * kappa := h1
    _ ≤ E * kappa := by
        apply mul_le_mul_of_nonneg_right hetaE hk
    _ = kappa * E := by ring

theorem weighted_kappa_lower {ι : Type*} (s : Finset ι)
    {w rho eta kappa : ι → ℚ} {r E : ℚ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, rho i = eta i * kappa i)
    (hr : ∀ i ∈ s, r ≤ rho i) (hr0 : 0 ≤ r)
    (heta : ∀ i ∈ s, 0 < eta i) (hetaE : ∀ i ∈ s, eta i ≤ E) :
    r / E ≤ ∑ i ∈ s, w i * kappa i := by
  have hpoint : ∀ i ∈ s, w i * (r / E) ≤ w i * kappa i := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    exact kappa_lower (h i hi) (hr i hi) hr0 (heta i hi) (hetaE i hi)
  calc r / E = ∑ i ∈ s, w i * (r / E) := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i ∈ s, w i * kappa i := Finset.sum_le_sum hpoint

theorem weighted_rho_factor {ι : Type*} (s : Finset ι)
    {w rho kappa : ι → ℚ} {E : ℚ}
    (h : ∀ i ∈ s, rho i = E * kappa i) :
    ∑ i ∈ s, w i * rho i = E * ∑ i ∈ s, w i * kappa i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i hi]
  ring

theorem kappa_pos_of_rho_pos {rho eta kappa : ℚ}
    (h : rho = eta * kappa) (heta : 0 < eta) (hrho : 0 < rho) :
    0 < kappa := by
  by_contra hk
  push_neg at hk
  have : eta * kappa ≤ 0 := mul_nonpos_of_nonneg_of_nonpos heta.le hk
  linarith

end CollatzConjecture.SiblingDissipationFactorization
