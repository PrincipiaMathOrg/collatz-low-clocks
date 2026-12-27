import Collatz.Community.Ledger.RankIntegralSignCore

namespace RankIntegralCover

/-- Sixth staged slice, rank-integral lemma: cover at most one
pointwise (disjointness model) bounds total length by `T`;
cover at most `g` bounds length by sum g; constant cover cap.
Greedy bases, rank identity, dimension argument, Subspace
Theorem unproved; neither open step discharged. -/
theorem length_le_T_of_cover_le_one {h T : ℕ} {s t : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hg : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card ≤ 1) :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ T := by
  have h := RankIntegral.length_le_of_cover_le ht hg
  simpa using h

theorem length_le_const_mul {h T c : ℕ} {s t : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hg : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card ≤ c) :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ T * c := by
  have h := RankIntegral.length_le_of_cover_le ht hg
  simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using h

theorem package {h T : ℕ} {s t : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hg : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card ≤ 1) :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ T ∧
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ T * 1 :=
  ⟨length_le_T_of_cover_le_one ht hg,
   length_le_const_mul ht hg⟩

end RankIntegralCover
