import Collatz.Community.Ledger.RankIntegralAssemblyCore

namespace RankIntegralSign

/-- Fifth staged slice for the rank-integral lemma: sign and
monotonicity consequences of the conditional assembly. Under
the pointwise rank inequality and rank identity with endpoint
difference `E`, total length is at most any `E' >= E`, and
positive total length forces `E` positive; zero endpoint
difference forces every interval length zero in sum. Greedy
bases, rank identity proof, dimension argument, and Subspace
Theorem hypothesis remain unproved; neither open step is
discharged. -/
theorem length_le_of_le_endpoint
    {h T d E E' : ℕ} {s t r2 r3 : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hrank : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d
        ≤ r2 u + r3 u)
    (hident : (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) = E + T * d)
    (hE : E ≤ E') :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ E' :=
  le_trans
    (RankIntegralAssembly.length_le_endpoint_of_rank_identity
      ht hrank hident) hE

theorem endpoint_pos_of_length_pos
    {h T d E : ℕ} {s t r2 r3 : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hrank : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d
        ≤ r2 u + r3 u)
    (hident : (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) = E + T * d)
    (hpos : 0 < ∑ i ∈ Finset.range h, (t i - s i)) :
    0 < E :=
  lt_of_lt_of_le hpos
    (RankIntegralAssembly.length_le_endpoint_of_rank_identity
      ht hrank hident)

theorem length_eq_zero_of_endpoint_eq_zero
    {h T d : ℕ} {s t r2 r3 : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hrank : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d
        ≤ r2 u + r3 u)
    (hident : (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) = 0 + T * d) :
    (∑ i ∈ Finset.range h, (t i - s i)) = 0 :=
  Nat.eq_zero_of_le_zero
    (RankIntegralAssembly.length_le_endpoint_of_rank_identity
      ht hrank hident)

theorem package
    {h T d E : ℕ} {s t r2 r3 : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hrank : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d
        ≤ r2 u + r3 u)
    (hident : (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) = E + T * d) :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ E ∧
    (0 < ∑ i ∈ Finset.range h, (t i - s i) → 0 < E) :=
  ⟨RankIntegralAssembly.length_le_endpoint_of_rank_identity
      ht hrank hident,
   fun hpos => endpoint_pos_of_length_pos ht hrank hident hpos⟩

end RankIntegralSign
