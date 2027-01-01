import Mathlib
import Collatz.Community.Ledger.FiniteSuperblockBridge

/-!
# Signed Cesaro transfer + superblock assembly identification

lean-e, 2026-12-16, lean-b2bdaae8e45a.

Abstract form of thinking-f n-e1b594c31a secs.2-3.  (a) Signed Cesaro
transfer: the landed `CesaroTransfer.cesaro_drift_transfer` (c119ffd6)
assumes `eps >= 0`; here `eps` is signed with no sign hypothesis, only
Cesaro mean tending to `0`.  Only the upper bound on the Cesaro mean is
used; the signed initial segment is bounded by `sum |eps|` instead of
`sum eps`, which is the sole change.  (b) Assembly identification:
per-slot `x` with pair excess `e j = (x (2j) + x (2j+1)) / 2` stated
explicitly, hit set `H` first hit at least `19`, distinct hits at
least `21` apart, `e j <= E` on `H`, `e j <= -sigma` off `H`,
`0 <= E + sigma`, `E / 20 < sigma`, and signed Cesaro drift `eps`,
imply `exists B' mu' > 0, forall J, sum_{j<J} ((x (2j) + eps j) +
(x (2j+1) + eps j)) <= B' - mu' * J`, exactly the hypothesis form
consumed by landed
`CumulativeTransfer.superblock_cumulative_transfer_exp_le`, by
composing landed `FiniteSuperblockBridge.finite_superblock_B_mu`
(b3af3b7c) with (a) at rate `mu' = (20 * sigma - E) / 21`.

Scope: abstract sequences only.  No slack, drift, persistence,
S cover/StepOnS, Q(B), callbacks, or ChartAsk claim.
-/

namespace CollatzConjecture.SignedCesaroAssembly

/-- Signed Cesaro transfer: `eps` signed, no `eps >= 0` hypothesis.
Strictly stronger than landed `CesaroTransfer.cesaro_drift_transfer`. -/
theorem signed_cesaro_drift_transfer {e0 eps : ℕ → ℝ} {B mu : ℝ}
    (h0 : ∀ J : ℕ, (∑ j ∈ Finset.range J, 2 * e0 j) ≤ B - mu * J)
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
  refine ⟨B + 2 * (∑ j ∈ Finset.range J0, |eps j|), fun J => ?_⟩
  have hsplit : (∑ j ∈ Finset.range J, 2 * (e0 j + eps j)) =
      (∑ j ∈ Finset.range J, 2 * e0 j) +
        2 * (∑ j ∈ Finset.range J, eps j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS0 : 0 ≤ ∑ j ∈ Finset.range J0, |eps j| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hdrift : 2 * (∑ j ∈ Finset.range J, eps j) ≤
      2 * (∑ j ∈ Finset.range J0, |eps j|) + (mu - mu') * J := by
    by_cases hJ : J0 ≤ J
    · by_cases hJpos : J = 0
      · subst hJpos
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
          mul_zero, add_zero]
        linarith [hS0]
      · have hJR : (0 : ℝ) < J := by
          exact_mod_cast Nat.pos_of_ne_zero hJpos
        have hlt := hJ0 J hJ
        rw [div_lt_iff₀ hJR] at hlt
        linarith [hlt, hS0]
    · have hsub : (∑ j ∈ Finset.range J, eps j) ≤
          ∑ j ∈ Finset.range J0, |eps j| := by
        refine le_trans (Finset.sum_le_sum fun j _ => le_abs_self _) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj ⊢
          omega
        · intro j _ _
          exact abs_nonneg _
      have hJnn : (0 : ℝ) ≤ J := by positivity
      have hnn : 0 ≤ (mu - mu') * J := mul_nonneg (le_of_lt hdelta) hJnn
      linarith [hsub, hnn]
  rw [hsplit]
  have hexpand : (mu - mu') * (J : ℝ) = mu * J - mu' * J := by ring
  linarith [h0 J, hdrift, hexpand]

/-- Assembly identification: per-slot `x`, pair excess
`e j = (x (2j) + x (2j+1)) / 2` explicit, hit-set bounds and signed
Cesaro drift give the `B' - mu' * J` hypothesis form consumed by
landed `CumulativeTransfer.superblock_cumulative_transfer_exp_le`. -/
theorem superblock_assembly_identification {x e eps : ℕ → ℝ}
    {H : ℕ → Prop} [DecidablePred H] {E sigma : ℝ}
    (hEsigma : 0 ≤ E + sigma) (hsigmaE : E / 20 < sigma)
    (hfirst : ∀ h, H h → 19 ≤ h)
    (hgap : ∀ a b, H a → H b → a < b → a + 21 ≤ b)
    (he : ∀ j, e j = (x (2 * j) + x (2 * j + 1)) / 2)
    (hE : ∀ j, H j → e j ≤ E) (hsigma : ∀ j, ¬ H j → e j ≤ -sigma)
    (hces : Filter.Tendsto
      (fun J : ℕ => (∑ j ∈ Finset.range J, eps j) / J)
      Filter.atTop (nhds 0)) :
    ∃ B' mu' : ℝ, 0 < mu' ∧ ∀ J : ℕ,
      (∑ j ∈ Finset.range J,
        ((x (2 * j) + eps j) + (x (2 * j + 1) + eps j))) ≤
        B' - mu' * J := by
  have hmu0 : 0 < 2 * (20 * sigma - E) / 21 := by linarith
  have h0 : ∀ J : ℕ, (∑ j ∈ Finset.range J, 2 * e j) ≤
      2 * (E + sigma) / 21 - 2 * (20 * sigma - E) / 21 * J :=
    fun J => FiniteSuperblockBridge.finite_superblock_B_mu
      hEsigma hfirst hgap hE hsigma J
  obtain ⟨B', hB'⟩ := signed_cesaro_drift_transfer h0 hces
    (mu' := 2 * (20 * sigma - E) / 21 / 2) (by linarith) (by linarith)
  refine ⟨B', 2 * (20 * sigma - E) / 21 / 2, by linarith, fun J => ?_⟩
  have hsum : (∑ j ∈ Finset.range J,
        ((x (2 * j) + eps j) + (x (2 * j + 1) + eps j))) =
      ∑ j ∈ Finset.range J, 2 * (e j + eps j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he j]
    ring
  rw [hsum]
  exact hB' J

end CollatzConjecture.SignedCesaroAssembly
