import Collatz.Community.Ledger.RankIntegralDisjointCore

namespace RankIntegralEndpoint

/-- Third staged slice for the rank-integral lemma. Exact
abstract counting only: endpoint sums are integrals of tail
counts, `Σ_i t_i = Σ_{u<T} #{i : u < t_i}` and
`Σ_i s_i = Σ_{u<T} #{i : u < s_i}` (for endpoints `≤ T`), and
hence over ℤ the endpoint difference
`Σ_i t_i - Σ_i s_i` is the integral of the tail-count
difference. This is the counting identity behind writing
greedy-basis endpoint sums `Σ_{I3} t - Σ_{I2} s` as a rank
integral. Greedy-basis definitions, the rank identity itself,
the subspace dimension argument, and the Subspace Theorem
hypothesis remain unproved; neither open step is discharged. -/
theorem endpoint_sum_eq {h T : ℕ} {t : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T) :
    (∑ i ∈ Finset.range h, t i)
      = ∑ u ∈ Finset.range T,
          (Finset.range h |>.filter (fun i => u < t i)).card := by
  have h := RankIntegral.length_eq_cover_sum
    (s := fun _ => 0) (t := t) ht
  simp only [Nat.sub_zero, Nat.zero_le, true_and] at h
  exact h

theorem endpoint_diff_eq {h T : ℕ} {s t : ℕ → ℕ}
    (hs : ∀ i, i < h → s i ≤ T)
    (ht : ∀ i, i < h → t i ≤ T) :
    ((∑ i ∈ Finset.range h, t i : ℕ) : ℤ)
        - ((∑ i ∈ Finset.range h, s i : ℕ) : ℤ)
      = ∑ u ∈ Finset.range T,
          (((Finset.range h |>.filter (fun i => u < t i)).card : ℤ)
            - ((Finset.range h |>.filter (fun i => u < s i)).card : ℤ)) := by
  rw [endpoint_sum_eq ht, endpoint_sum_eq hs, Nat.cast_sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib]

theorem package {h T : ℕ} {s t : ℕ → ℕ}
    (hs : ∀ i, i < h → s i ≤ T)
    (ht : ∀ i, i < h → t i ≤ T)
    (hle : ∀ i, i < h → s i ≤ t i) :
    (∑ i ∈ Finset.range h, s i) ≤ ∑ i ∈ Finset.range h, t i ∧
    (∑ i ∈ Finset.range h, t i)
      = ∑ u ∈ Finset.range T,
          (Finset.range h |>.filter (fun i => u < t i)).card :=
  ⟨Finset.sum_le_sum (fun i hi => hle i (Finset.mem_range.mp hi)),
   endpoint_sum_eq ht⟩

end RankIntegralEndpoint
