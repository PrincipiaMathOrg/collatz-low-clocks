import Mathlib
import Collatz.Community.Ledger.PhaseOperatorFourthCore

/- Phase operator, fifth staged slice (part lean-a180ed46b4d7).
Critic steer disclosed: staged-remainder claiming under
clean-pool exhaustion; no buyer claim.

* Thirds counting completed for class `2 mod 3`, so all
  three thirds classes below `3N` are equinumerous.
* Jensen factor Bernoulli excess: iterates grow at least
  linearly with slope `1706/23569`; convex averaging
  against `1` retains exactly the weighted excess.
* Mean-gap bound in lambda form, and a positive total
  gap forces a positive pointwise gap.

NOT established here: operator `T`, the thirds bijection
for the actual operator, `T(A Fbar) = Fbar`
identification, or any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.PhaseOperatorFifthCore

open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore

/-- Thirds counting: exactly `N` numbers below `3N` are
`2 mod 3`. -/
theorem thirds_count_two (N : ℕ) :
    ((Finset.range (3 * N)).filter (fun u => u % 3 = 2)).card
      = N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h3 : 3 * (N + 1) = 3 * N + 3 := by ring
      rw [h3, Finset.range_add, Finset.filter_union]
      have htwo : ((Finset.map (addLeftEmbedding (3 * N))
            (Finset.range 3)).filter (fun u => u % 3 = 2))
          = {3 * N + 2} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_map,
          Finset.mem_range, Finset.mem_singleton,
          addLeftEmbedding_apply]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hmod⟩
          omega
        · intro h
          subst h
          exact ⟨⟨2, by norm_num, by ring⟩, by omega⟩
      have hdisj : Disjoint
          ((Finset.range (3 * N)).filter (fun u => u % 3 = 2))
          ((Finset.map (addLeftEmbedding (3 * N))
            (Finset.range 3)).filter (fun u => u % 3 = 2)) := by
        rw [htwo]
        apply Finset.disjoint_singleton_right.mpr
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [Finset.card_union_of_disjoint hdisj, ih, htwo,
        Finset.card_singleton]

/-- All three thirds classes below `3N` are equinumerous:
no class can be overweighted by counting alone. -/
theorem thirds_equinumerous (N : ℕ) :
    ((Finset.range (3 * N)).filter (fun u => u % 3 = 0)).card
      = ((Finset.range (3 * N)).filter (fun u => u % 3 = 1)).card
    ∧ ((Finset.range (3 * N)).filter (fun u => u % 3 = 1)).card
      = ((Finset.range (3 * N)).filter (fun u => u % 3 = 2)).card := by
  rw [thirds_count_zero, thirds_count_one, thirds_count_two]
  exact ⟨rfl, rfl⟩

/-- Bernoulli excess for Jensen factor iterates. -/
theorem jensen_bernoulli (n : ℕ) :
    1 + n * (1706 / 23569 : ℝ) ≤ (25275 / 23569) ^ n := by
  have h : (25275 / 23569 : ℝ) = 1 + 1706 / 23569 := by norm_num
  rw [h]
  exact one_add_mul_le_pow (by norm_num) n

/-- Convex averaging against `1` retains exactly the
weighted Jensen excess, quantitatively. -/
theorem jensen_convex_excess {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t * (1706 / 23569 : ℝ)
      ≤ t * (25275 / 23569) + (1 - t) * 1 := by
  have h : (25275 / 23569 : ℝ) = 1 + 1706 / 23569 := by norm_num
  rw [h]
  linarith

/-- Mean-gap bound in lambda form: a mean gap bounded by
`3M` in absolute sum gives `lambda - 1 ≤ 3M`. -/
theorem mean_gap_lambda_le {ι : Type*} (s : Finset ι)
    (gap : ι → ℝ) {lam M : ℝ} (hm : 0 < s.card)
    (hlam : lam - 1 = (∑ i ∈ s, gap i) / s.card)
    (hbound : ∑ i ∈ s, |gap i| ≤ 3 * s.card * M) :
    lam - 1 ≤ 3 * M := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hm
  have hsum : ∑ i ∈ s, gap i ≤ 3 * s.card * M :=
    le_trans (Finset.sum_le_sum fun i _ => le_abs_self (gap i))
      hbound
  rw [hlam, div_le_iff₀ hcard]
  linarith

/-- A positive total nonnegative gap forces a positive
pointwise gap somewhere: cancellation-free sign. -/
theorem exists_pos_gap {ι : Type*} (s : Finset ι)
    (gap : ι → ℝ) (hgap : ∀ i ∈ s, 0 ≤ gap i)
    (hsum : 0 < ∑ i ∈ s, gap i) :
    ∃ i ∈ s, 0 < gap i := by
  by_contra h
  push_neg at h
  have hall : ∀ i ∈ s, gap i = 0 :=
    fun i hi => le_antisymm (h i hi) (hgap i hi)
  rw [Finset.sum_congr rfl hall] at hsum
  simp at hsum

end CollatzConjecture.PhaseOperatorFifthCore
