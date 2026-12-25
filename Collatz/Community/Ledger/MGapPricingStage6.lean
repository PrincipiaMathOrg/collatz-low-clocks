import Mathlib
import Collatz.Community.Ledger.MGapPricingStage3
import Collatz.Community.Ledger.MGapPricingStage5

/- [lean-e] lean-d5868094e3a5 stage6 PREP do-not-submit until
stages3+5 land: consumer assembly joining the termwise m-gap
bound (stage5) to the generic pricing engine (stage3). The
termwise position bounds, alpha = sum t, and alpha > 1 are
caller hypotheses; word/Ca identification NOT established.
Collatz not proved. -/

namespace CollatzConjecture.MGapPricing

theorem oa_gt_of_mgap_head_le_one {oa m : ℕ} {alpha : ℝ}
    {t : ℕ → ℝ} {S : ℕ → ℕ} (hm : m ≤ oa)
    (h1 : 1 < alpha)
    (halpha : alpha = ∑ i ∈ Finset.range oa, t i)
    (hhead : ∀ i < m,
      t i ≤ (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
    (htail : ∀ i, m ≤ i → i < oa →
      t i ≤ (1 / 2 : ℝ) ^ (S m) * (3 / 2 : ℝ) ^ i)
    (hbound : (∑ i ∈ Finset.range m,
          (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
        + 2 * (1 / 2 : ℝ) ^ (S m)
          * ((3 / 2 : ℝ) ^ m - (3 / 2 : ℝ) ^ m) ≤ 1) :
    m < oa := by
  have hb := alpha_le_mgap_bound hm halpha hhead htail
  exact pricing_gt_of_bound
    (A := ∑ i ∈ Finset.range m,
      (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
    (C := 2 * (1 / 2 : ℝ) ^ (S m))
    (D := (3 / 2 : ℝ) ^ m)
    (by positivity) h1 hb hbound

theorem head_le_one_of_oa_gt {oa m : ℕ} {alpha : ℝ}
    {t : ℕ → ℝ} {S : ℕ → ℕ} (hm : m ≤ oa)
    (h1 : 1 < alpha)
    (halpha : alpha = ∑ i ∈ Finset.range oa, t i)
    (hhead : ∀ i < m,
      t i ≤ (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
    (htail : ∀ i, m ≤ i → i < oa →
      t i ≤ (1 / 2 : ℝ) ^ (S m) * (3 / 2 : ℝ) ^ i)
    (hhead1 : (∑ i ∈ Finset.range m,
        (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1))) ≤ 1) :
    m < oa := by
  apply oa_gt_of_mgap_head_le_one hm h1 halpha hhead htail
  simpa using hhead1

end CollatzConjecture.MGapPricing
