import Collatz.Community.Ledger.RankIntegralCore

namespace RankIntegralDisjoint

/-- Second staged slice for the rank-integral lemma. Exact
abstract counting only: (1) if at every `u < T` at most one
interval covers `u` (the disjointness consequence), total
length `Σ_i (t_i - s_i) ≤ T`; (2) the covering count is at most
one whenever any two covering indices at the same `u` are equal;
(3) telescoping: `Σ_{u<T} (F (u+1) - F u) = F T - F 0` over ℤ,
the identity behind writing greedy-basis endpoint sums as a
rank integral. Greedy-basis definitions, the rank identity,
the subspace dimension argument, and the Subspace Theorem
hypothesis remain unproved; neither open step is discharged. -/
theorem length_le_T_of_cover_le_one {h T : ℕ} {s t : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hcover : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card
        ≤ 1) :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ T := by
  have h := RankIntegral.length_le_of_cover_le ht
    (g := fun _ => 1) hcover
  simpa using h

theorem cover_card_le_one {h : ℕ} {s t : ℕ → ℕ} {u : ℕ}
    (hdisj : ∀ i j, i < h → j < h →
      s i ≤ u → u < t i → s j ≤ u → u < t j → i = j) :
    (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card
      ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  exact hdisj i j hi.1 hj.1 hi.2.1 hi.2.2 hj.2.1 hj.2.2

theorem telescope (F : ℕ → ℤ) (T : ℕ) :
    (∑ u ∈ Finset.range T, (F (u + 1) - F u)) = F T - F 0 :=
  Finset.sum_range_sub F T

theorem package {h T : ℕ} {s t : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hdisj : ∀ u, u < T → ∀ i j, i < h → j < h →
      s i ≤ u → u < t i → s j ≤ u → u < t j → i = j) :
    (∑ i ∈ Finset.range h, (t i - s i)) ≤ T :=
  length_le_T_of_cover_le_one ht
    (fun u hu => cover_card_le_one (hdisj u hu))

end RankIntegralDisjoint
