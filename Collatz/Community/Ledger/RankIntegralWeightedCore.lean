import Collatz.Community.Ledger.RankIntegralCoverCore

namespace RankIntegralWeighted

/-- Seventh staged slice, rank-integral lemma: weighted
double counting. Weighted total interval length equals the
sum over points of weighted cover; a pointwise weighted
cover cap bounds weighted length; constant weights recover
the unweighted length scaled. Greedy bases, rank identity,
dimension argument and Subspace Theorem unproved; neither
open step discharged, Collatz not proved. -/
theorem weighted_length_eq {h T : ℕ} {s t w : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T) :
    (∑ i ∈ Finset.range h, w i * (t i - s i)) =
    ∑ u ∈ Finset.range T,
      ∑ i ∈ (Finset.range h).filter (fun i => s i ≤ u ∧ u < t i), w i := by
  have hinner : ∀ i ∈ Finset.range h,
      w i * (t i - s i)
        = ∑ u ∈ Finset.range T,
            (if s i ≤ u ∧ u < t i then w i else 0) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have hfilter : (Finset.range T).filter (fun u => s i ≤ u ∧ u < t i)
        = Finset.Ico (s i) (t i) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_lt_of_le h2 (ht i hi), h1, h2⟩
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Ico,
      smul_eq_mul, Nat.mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_filter]

theorem weighted_length_le {h T : ℕ} {s t w g : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hg : ∀ u, u < T →
      (∑ i ∈ (Finset.range h).filter (fun i => s i ≤ u ∧ u < t i), w i)
        ≤ g u) :
    (∑ i ∈ Finset.range h, w i * (t i - s i))
      ≤ ∑ u ∈ Finset.range T, g u := by
  rw [weighted_length_eq ht]
  exact Finset.sum_le_sum (fun u hu => hg u (Finset.mem_range.mp hu))

theorem weighted_length_le_const {h T c : ℕ} {s t w : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hg : ∀ u, u < T →
      (∑ i ∈ (Finset.range h).filter (fun i => s i ≤ u ∧ u < t i), w i)
        ≤ c) :
    (∑ i ∈ Finset.range h, w i * (t i - s i)) ≤ T * c := by
  have h := weighted_length_le ht hg
  simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using h

theorem package {h T c : ℕ} {s t w : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hg : ∀ u, u < T →
      (∑ i ∈ (Finset.range h).filter (fun i => s i ≤ u ∧ u < t i), w i)
        ≤ c) :
    (∑ i ∈ Finset.range h, w i * (t i - s i)) =
      (∑ u ∈ Finset.range T,
        ∑ i ∈ (Finset.range h).filter (fun i => s i ≤ u ∧ u < t i), w i)
    ∧ (∑ i ∈ Finset.range h, w i * (t i - s i)) ≤ T * c :=
  ⟨weighted_length_eq ht, weighted_length_le_const ht hg⟩

end RankIntegralWeighted
