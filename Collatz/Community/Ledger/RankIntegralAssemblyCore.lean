import Collatz.Community.Ledger.RankIntegralEndpointCore

namespace RankIntegralAssembly

/-- Fourth staged slice for the rank-integral lemma: conditional
assembly. If the pointwise rank inequality
`cover u + d ≤ r2 u + r3 u` holds at every `u < T`, and the
rank-integral identity `Σ r2 + Σ r3 = E + T*d` holds for a
candidate endpoint difference `E` (in the application
`E = Σ_{I3} t - Σ_{I2} s` for the greedy bases), then total
interval length is at most `E`. Also the contrapositive form:
length exceeding `E` refutes the pointwise inequality or the
identity. Greedy-basis definitions, proof of the rank identity,
the subspace dimension argument giving the pointwise
inequality, and the Subspace Theorem hypothesis remain
unproved; neither open step is discharged. -/
theorem length_le_endpoint_of_rank_identity
    {h T d E : ℕ} {s t r2 r3 : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hrank : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d
        ≤ r2 u + r3 u)
    (hident : (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) = E + T * d) :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ E := by
  have h := RankIntegral.length_le_rank_integral ht hrank
  omega

theorem not_pointwise_or_not_identity_of_length_gt
    {h T d E : ℕ} {s t r2 r3 : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hgt : E < ∑ i ∈ Finset.range h, (t i - s i)) :
    (∃ u, u < T ∧ r2 u + r3 u
        < (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d)
      ∨ (∑ u ∈ Finset.range T, r2 u)
          + (∑ u ∈ Finset.range T, r3 u) ≠ E + T * d := by
  by_cases hident : (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) = E + T * d
  · left
    by_contra hcon
    push_neg at hcon
    have h := length_le_endpoint_of_rank_identity ht
      (fun u hu => hcon u hu) hident
    omega
  · exact Or.inr hident

theorem package {h T d E : ℕ} {s t r2 r3 : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hrank : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d
        ≤ r2 u + r3 u)
    (hident : (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) = E + T * d) :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ E ∧
    (∑ i ∈ Finset.range h, (t i - s i)) + T * d
      ≤ (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) :=
  ⟨length_le_endpoint_of_rank_identity ht hrank hident,
   RankIntegral.length_le_rank_integral ht hrank⟩

end RankIntegralAssembly
