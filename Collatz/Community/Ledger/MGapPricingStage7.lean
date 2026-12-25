import Mathlib
import Collatz.Community.Ledger.MGapPricingStage6

/- [lean-e] lean-d5868094e3a5 stage7 PREP do-not-submit until
stage6 lands (follow-up delegate after d5868 done):
contrapositive consumers of the stage6 m-gap assembly.
Termwise bounds, alpha = sum t and alpha > 1 are caller
hypotheses; word/Ca identification NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.MGapPricing

theorem one_lt_head_of_oa_le {oa m : ℕ} {alpha : ℝ}
    {t : ℕ → ℝ} {S : ℕ → ℕ} (hm : m ≤ oa)
    (h1 : 1 < alpha)
    (halpha : alpha = ∑ i ∈ Finset.range oa, t i)
    (hhead : ∀ i < m,
      t i ≤ (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
    (htail : ∀ i, m ≤ i → i < oa →
      t i ≤ (1 / 2 : ℝ) ^ (S m) * (3 / 2 : ℝ) ^ i)
    (hoa : oa ≤ m) :
    1 < ∑ i ∈ Finset.range m,
      (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)) := by
  by_contra hle
  push Not at hle
  have hlt := head_le_one_of_oa_gt hm h1 halpha hhead htail hle
  omega

theorem one_lt_bound_of_oa_le {oa m : ℕ} {alpha : ℝ}
    {t : ℕ → ℝ} {S : ℕ → ℕ} (hm : m ≤ oa)
    (h1 : 1 < alpha)
    (halpha : alpha = ∑ i ∈ Finset.range oa, t i)
    (hhead : ∀ i < m,
      t i ≤ (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
    (htail : ∀ i, m ≤ i → i < oa →
      t i ≤ (1 / 2 : ℝ) ^ (S m) * (3 / 2 : ℝ) ^ i)
    (hoa : oa ≤ m) :
    1 < (∑ i ∈ Finset.range m,
          (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
        + 2 * (1 / 2 : ℝ) ^ (S m)
          * ((3 / 2 : ℝ) ^ m - (3 / 2 : ℝ) ^ m) := by
  by_contra hle
  push Not at hle
  have hlt := oa_gt_of_mgap_head_le_one hm h1 halpha hhead htail hle
  omega

theorem oa_eq_of_le_of_head_le_one {oa m : ℕ} {alpha : ℝ}
    {t : ℕ → ℝ} {S : ℕ → ℕ} (hm : m ≤ oa)
    (h1 : 1 < alpha)
    (halpha : alpha = ∑ i ∈ Finset.range oa, t i)
    (hhead : ∀ i < m,
      t i ≤ (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
    (htail : ∀ i, m ≤ i → i < oa →
      t i ≤ (1 / 2 : ℝ) ^ (S m) * (3 / 2 : ℝ) ^ i)
    (hhead1 : (∑ i ∈ Finset.range m,
        (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1))) ≤ 1) :
    m + 1 ≤ oa :=
  head_le_one_of_oa_gt hm h1 halpha hhead htail hhead1

end CollatzConjecture.MGapPricing
