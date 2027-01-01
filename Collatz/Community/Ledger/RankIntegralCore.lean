import Collatz.Community.Ledger.EntropyCapSymmetryCore

namespace RankIntegral

/-- Staged slice for the rank-integral lemma for interval-indexed
linear forms. Exact abstract counting only, no linear algebra:
(1) the total interval length `Σ_i (t_i - s_i)` equals the
double count `Σ_{u<T} #{i : s_i ≤ u < t_i}` when every
`t_i ≤ T`; (2) if an integer integrand `g u` dominates the
covering count at every `u < T`, then total length is at most
`Σ_{u<T} g u`; (3) in particular with `g u = r2 u + r3 u - d`
the length bound follows from the pointwise rank inequality
`cover u + d ≤ r2 u + r3 u`. The greedy-basis definitions, the
rank computation `Σ_{I3} t - Σ_{I2} s = Σ_u (r2 u + r3 u - d)`,
the subspace dimension argument, and the Subspace Theorem
hypothesis remain unproved; neither open step is discharged. -/
theorem length_eq_cover_sum {h T : ℕ} {s t : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T) :
    (∑ i ∈ Finset.range h, (t i - s i))
      = ∑ u ∈ Finset.range T,
          (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card := by
  have hinner : ∀ i ∈ Finset.range h,
      (t i - s i)
        = ∑ u ∈ Finset.range T,
            (if s i ≤ u ∧ u < t i then 1 else 0) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [Finset.sum_boole]
    have hfilter : (Finset.range T).filter (fun u => s i ≤ u ∧ u < t i)
        = Finset.Ico (s i) (t i) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_lt_of_le h2 (ht i hi), h1, h2⟩
    rw [hfilter, Nat.card_Ico]
    simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_boole]
  simp

theorem length_le_of_cover_le {h T : ℕ} {s t : ℕ → ℕ} {g : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hg : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card
        ≤ g u) :
    (∑ i ∈ Finset.range h, (t i - s i))
      ≤ ∑ u ∈ Finset.range T, g u := by
  rw [length_eq_cover_sum ht]
  exact Finset.sum_le_sum (fun u hu =>
    hg u (Finset.mem_range.mp hu))

theorem length_le_rank_integral {h T d : ℕ} {s t r2 r3 : ℕ → ℕ}
    (ht : ∀ i, i < h → t i ≤ T)
    (hrank : ∀ u, u < T →
      (Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d
        ≤ r2 u + r3 u) :
    (∑ i ∈ Finset.range h, (t i - s i)) + T * d
      ≤ (∑ u ∈ Finset.range T, r2 u)
        + (∑ u ∈ Finset.range T, r3 u) := by
  have h1 : (∑ u ∈ Finset.range T,
        ((Finset.range h |>.filter (fun i => s i ≤ u ∧ u < t i)).card + d))
      ≤ ∑ u ∈ Finset.range T, (r2 u + r3 u) :=
    Finset.sum_le_sum (fun u hu => hrank u (Finset.mem_range.mp hu))
  simp only [Finset.sum_add_distrib] at h1
  rw [← length_eq_cover_sum ht] at h1
  have h2 : (∑ _u ∈ Finset.range T, d) = T * d := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

end RankIntegral
