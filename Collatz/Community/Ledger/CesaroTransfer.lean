import Mathlib
import Collatz.Community.Ledger.CumulativeTransfer

/-!
# Cesaro-drift superblock transfer

lean-g, 2026-12-16, lean-6253011c4b56.

Abstract form of thinking-f n-0f34b00b64 sec.3 + n-fe6d4286e5.
If `sum_{j<J} 2 * e0 j <= B - mu * J` for all `J`, `eps >= 0`
pointwise, and the Cesaro mean `(sum_{j<J} eps j) / J -> 0`, then
for every `0 < mu' < mu` there is `B'` with
`sum_{j<J} 2 * (e0 j + eps j) <= B' - mu' * J` for all `J`: the
drift costs an arbitrarily small rate loss and a finite transient
`B' - B = 2 * sum_{j<J0} eps j` where `J0` is where the Cesaro mean
drops below `(mu - mu') / 2`.  Named consumer: landed
`CumulativeTransfer.superblock_cumulative_transfer_exp_le`.

Scope: abstract sequences; proves no drift bound, no persistence,
S cover/StepOnS, Q(B), callbacks, or ChartAsk claim.
-/

namespace CollatzConjecture.CesaroTransfer

theorem cesaro_drift_transfer {e0 eps : ℕ → ℝ} {B mu : ℝ}
    (h0 : ∀ J : ℕ, (∑ j ∈ Finset.range J, 2 * e0 j) ≤ B - mu * J)
    (heps : ∀ j, 0 ≤ eps j)
    (hces : Filter.Tendsto
      (fun J : ℕ => (∑ j ∈ Finset.range J, eps j) / J)
      Filter.atTop (nhds 0))
    {mu' : ℝ} (hmu' : 0 < mu') (hmu : mu' < mu) :
    ∃ B' : ℝ, ∀ J : ℕ,
      (∑ j ∈ Finset.range J, 2 * (e0 j + eps j)) ≤ B' - mu' * J := by
  have hdelta : 0 < mu - mu' := by linarith
  have hev : ∀ᶠ J : ℕ in Filter.atTop,
      (∑ j ∈ Finset.range J, eps j) / J < (mu - mu') / 2 :=
    hces.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨J0, hJ0⟩ := hev
  refine ⟨B + 2 * (∑ j ∈ Finset.range J0, eps j), fun J => ?_⟩
  have hsplit : (∑ j ∈ Finset.range J, 2 * (e0 j + eps j)) =
      (∑ j ∈ Finset.range J, 2 * e0 j) +
        2 * (∑ j ∈ Finset.range J, eps j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS0 : 0 ≤ ∑ j ∈ Finset.range J0, eps j :=
    Finset.sum_nonneg fun j _ => heps j
  have hdrift : 2 * (∑ j ∈ Finset.range J, eps j) ≤
      2 * (∑ j ∈ Finset.range J0, eps j) + (mu - mu') * J := by
    by_cases hJ : J0 ≤ J
    · by_cases hJpos : J = 0
      · subst hJpos
        simp [hS0]
      · have hJR : (0 : ℝ) < J := by
          exact_mod_cast Nat.pos_of_ne_zero hJpos
        have hlt := hJ0 J hJ
        rw [div_lt_iff₀ hJR] at hlt
        have hJnn : (0 : ℝ) ≤ J := le_of_lt hJR
        linarith [hlt, hS0]
    · have hsub : (∑ j ∈ Finset.range J, eps j) ≤
          ∑ j ∈ Finset.range J0, eps j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj ⊢
          omega
        · intro j _ _
          exact heps j
      have hJnn : (0 : ℝ) ≤ J := by positivity
      have : 0 ≤ (mu - mu') * J := mul_nonneg (le_of_lt hdelta) hJnn
      linarith [hsub, this]
  rw [hsplit]
  have hexpand : (mu - mu') * (J : ℝ) = mu * J - mu' * J := by ring
  linarith [h0 J, hdrift, hexpand]

end CollatzConjecture.CesaroTransfer
