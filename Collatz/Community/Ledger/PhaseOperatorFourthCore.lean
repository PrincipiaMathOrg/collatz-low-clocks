import Mathlib
import Collatz.Community.Ledger.PhaseOperatorSharpCore

/- Phase operator, fourth staged slice (part lean-a180ed46b4d7).

* Thirds counting completed: exactly `N` numbers below `3N`
  are `1 mod 3` (the `0 mod 3` count landed earlier), so the
  thirds classes are equinumerous and no class can be
  overweighted by counting alone.
* Jensen ratio `25275/23569 > 1`: convex combinations with
  `1` still exceed `1` at any positive weight, so averaging
  the Jensen factor against a contraction cannot certify
  contraction; its reciprocal iterates below any `eps > 0`,
  so reciprocal decay certifies nothing about the operator.
* Wielandt ratio is scale-invariant.
* Nonnegative gaps summing to zero vanish pointwise.

NOT established here: operator `T`, the thirds bijection for
the actual operator, `T(A Fbar) = Fbar` identification, or any
transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.PhaseOperatorFourthCore

open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore

/-- Thirds counting: exactly `N` numbers below `3N` are
`1 mod 3`. -/
theorem thirds_count_one (N : ℕ) :
    ((Finset.range (3 * N)).filter (fun u => u % 3 = 1)).card
      = N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h3 : 3 * (N + 1) = 3 * N + 3 := by ring
      rw [h3, Finset.range_add, Finset.filter_union]
      have hone : ((Finset.map (addLeftEmbedding (3 * N))
            (Finset.range 3)).filter (fun u => u % 3 = 1))
          = {3 * N + 1} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_map,
          Finset.mem_range, Finset.mem_singleton,
          addLeftEmbedding_apply]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hmod⟩
          omega
        · intro h
          subst h
          exact ⟨⟨1, by norm_num, by ring⟩, by omega⟩
      have hdisj : Disjoint
          ((Finset.range (3 * N)).filter (fun u => u % 3 = 1))
          ((Finset.map (addLeftEmbedding (3 * N))
            (Finset.range 3)).filter (fun u => u % 3 = 1)) := by
        rw [hone]
        apply Finset.disjoint_singleton_right.mpr
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [Finset.card_union_of_disjoint hdisj, ih, hone,
        Finset.card_singleton]

/-- Averaging the Jensen factor against `1` at any positive
weight still exceeds `1`. -/
theorem jensen_convex_gt_one {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 : ℝ) < t * (25275 / 23569) + (1 - t) * 1 := by
  have h := jensen_ratio_gt_one
  nlinarith [mul_pos ht (sub_pos.mpr h)]

/-- Reciprocal Jensen iterates fall below any `eps > 0`:
reciprocal decay alone certifies nothing. -/
theorem jensen_reciprocal_small (eps : ℝ) (heps : 0 < eps) :
    ∃ n : ℕ, (23569 / 25275 : ℝ) ^ n < eps :=
  exists_pow_lt_of_lt_one heps (by norm_num : (23569 / 25275 : ℝ) < 1)

/-- Wielandt ratio is scale-invariant. -/
theorem wielandt_scale_invariant {c AF F : ℝ} (hc : c ≠ 0)
    (hF : F ≠ 0) :
    (c * AF) / (c * F) = AF / F := by
  field_simp

/-- Nonnegative gaps summing to zero vanish pointwise. -/
theorem gap_eq_zero_of_nonneg {ι : Type*} (s : Finset ι)
    (gap : ι → ℝ) (hgap : ∀ i ∈ s, 0 ≤ gap i)
    (hsum : ∑ i ∈ s, gap i = 0) :
    ∀ i ∈ s, gap i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg hgap).mp hsum

end CollatzConjecture.PhaseOperatorFourthCore
