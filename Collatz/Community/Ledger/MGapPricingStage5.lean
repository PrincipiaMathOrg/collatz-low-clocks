import Mathlib
import Collatz.Community.Ledger.MGapPricingStage4

/- [lean-e] lean-d5868094e3a5 stage5 PREP do-not-submit until
stage4 lands: general m-gap bound from termwise bounds
(n-513a339800). t i is the i-th normalized odd term and S the
gap prefix sums; the termwise position bounds are caller
hypotheses (word/Ca identification NOT established here).
Collatz not proved. -/

namespace CollatzConjecture.MGapPricing

theorem mgap_bound_of_termwise {oa m : ℕ} {t : ℕ → ℝ}
    {S : ℕ → ℕ} (hm : m ≤ oa)
    (hhead : ∀ i < m,
      t i ≤ (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
    (htail : ∀ i, m ≤ i → i < oa →
      t i ≤ (1 / 2 : ℝ) ^ (S m) * (3 / 2 : ℝ) ^ i) :
    ∑ i ∈ Finset.range oa, t i
      ≤ (∑ i ∈ Finset.range m,
          (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
        + 2 * (1 / 2 : ℝ) ^ (S m)
          * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ m) := by
  have hhead_sum : ∑ i ∈ Finset.range m, t i
      ≤ ∑ i ∈ Finset.range m,
          (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)) :=
    Finset.sum_le_sum fun i hi =>
      hhead i (Finset.mem_range.mp hi)
  have key : ∀ k : ℕ, m + k ≤ oa →
      ∑ i ∈ Finset.range (m + k), t i
        ≤ (∑ i ∈ Finset.range m,
            (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
          + 2 * (1 / 2 : ℝ) ^ (S m)
            * ((3 / 2 : ℝ) ^ (m + k) - (3 / 2 : ℝ) ^ m) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hhead_sum
    | succ k ih =>
      intro hk
      have hstep := ih (by omega)
      have hterm := htail (m + k) (by omega) (by omega)
      have hsum : ∑ i ∈ Finset.range (m + (k + 1)), t i
          = (∑ i ∈ Finset.range (m + k), t i) + t (m + k) := by
        rw [show m + (k + 1) = (m + k) + 1 by omega,
          Finset.sum_range_succ]
      have hpow : (3 / 2 : ℝ) ^ (m + (k + 1))
          = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + k) := by
        rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ]
        ring
      rw [hsum, hpow]
      linarith
  have h := key (oa - m) (by omega)
  rwa [show m + (oa - m) = oa by omega] at h

theorem alpha_le_mgap_bound {oa m : ℕ} {alpha : ℝ}
    {t : ℕ → ℝ} {S : ℕ → ℕ} (hm : m ≤ oa)
    (halpha : alpha = ∑ i ∈ Finset.range oa, t i)
    (hhead : ∀ i < m,
      t i ≤ (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
    (htail : ∀ i, m ≤ i → i < oa →
      t i ≤ (1 / 2 : ℝ) ^ (S m) * (3 / 2 : ℝ) ^ i) :
    alpha ≤ (∑ i ∈ Finset.range m,
        (3 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (S (i + 1)))
      + 2 * (1 / 2 : ℝ) ^ (S m)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ m) := by
  rw [halpha]
  exact mgap_bound_of_termwise hm hhead htail

end CollatzConjecture.MGapPricing
