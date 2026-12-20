import Collatz.Community.Ledger.PredWeightLiminf

/-!
# Antichain bound for the liminf predecessor weight

If no target of a finite set `S` reaches another, no start visits two of them: one orbit
visits its targets in a chain. The predecessor sets are therefore pairwise disjoint, so

* `sum_predecessorFraction_le_one`: `∑ a ∈ S, predecessorFraction a N ≤ 1` for every `N`;
* `sum_predWeight_le_one`: `∑ a ∈ S, predWeight a ≤ 1`.

Consequently fewer than `1/ε` pairwise incomparable targets have weight at least `ε`
(`card_le_of_predWeight_ge`). This is a mass bound only; by itself it proves neither
`noDivergentOrbit` nor `noNontrivialCycle`.
-/

namespace CollatzConjecture
namespace PredWeightAntichain

open Filter PredWeightLiminf

/-- Two targets visited by one orbit are comparable under reachability. -/
theorem reaches_comparable {a b n : ℕ} (ha : reachesTarget a n) (hb : reachesTarget b n) :
    reachesTarget b a ∨ reachesTarget a b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  rcases le_total i j with h | h
  · left
    refine ⟨j - i, ?_⟩
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hj]
  · right
    refine ⟨i - j, ?_⟩
    rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hi]

/-- Pairwise incomparable targets: no member of `S` reaches another. -/
def Antichain (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬reachesTarget b a

open Classical in
theorem predecessorFraction_eq_card (a N : ℕ) :
    predecessorFraction a N =
      (((Finset.range N).filter (fun j => reachesTarget a (j + 1))).card : ℝ) / N := by
  unfold predecessorFraction positiveStartsFraction
  congr 3

theorem sum_predecessorFraction_le_one {S : Finset ℕ} (hS : Antichain S) (N : ℕ) :
    ∑ a ∈ S, predecessorFraction a N ≤ 1 := by
  classical
  simp_rw [predecessorFraction_eq_card]
  rw [← Finset.sum_div]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_one hNpos]
  have hdisj : (S : Set ℕ).PairwiseDisjoint
      (fun a => (Finset.range N).filter (fun j => reachesTarget a (j + 1))) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.2 fun j hja hjb => ?_
    have hra := (Finset.mem_filter.1 hja).2
    have hrb := (Finset.mem_filter.1 hjb).2
    rcases reaches_comparable hra hrb with h | h
    · exact hS a ha b hb hab h
    · exact hS b hb a ha (Ne.symm hab) h
  have hcard : ∑ a ∈ S, ((Finset.range N).filter (fun j => reachesTarget a (j + 1))).card ≤ N := by
    rw [← Finset.card_biUnion hdisj]
    calc _ ≤ (Finset.range N).card :=
          Finset.card_le_card (Finset.biUnion_subset.2 fun a _ => Finset.filter_subset _ _)
      _ = N := Finset.card_range N
  exact_mod_cast hcard

/-- **Antichain bound.** Pairwise incomparable targets carry total weight at most one. -/
theorem sum_predWeight_le_one {S : Finset ℕ} (hS : Antichain S) :
    ∑ a ∈ S, predWeight a ≤ 1 := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hm : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hm1 : (0 : ℝ) < S.card + 1 := by linarith
  have hη : 0 < ε / (S.card + 1) := div_pos hε hm1
  have hev : ∀ a ∈ S, ∀ᶠ N in atTop,
      predWeight a - ε / (S.card + 1) < predecessorFraction a N := by
    intro a _
    exact eventually_lt_of_lt_liminf (by unfold predWeight; linarith) (isBoundedUnder_ge a)
  obtain ⟨N, hN⟩ := ((eventually_all_finset S).2 hev).exists
  have hsum : ∑ a ∈ S, (predWeight a - ε / (S.card + 1)) ≤ 1 :=
    (Finset.sum_le_sum fun a ha => (hN a ha).le).trans (sum_predecessorFraction_le_one hS N)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hmη : (S.card : ℝ) * (ε / (S.card + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hm1]
    nlinarith
  linarith

/-- At most `1/ε` pairwise incomparable targets have weight at least `ε`. -/
theorem card_le_of_predWeight_ge {S : Finset ℕ} (hS : Antichain S) {ε : ℝ}
    (hw : ∀ a ∈ S, ε ≤ predWeight a) : (S.card : ℝ) * ε ≤ 1 := by
  have h := (Finset.sum_le_sum hw).trans (sum_predWeight_le_one hS)
  rwa [Finset.sum_const, nsmul_eq_mul] at h

#print axioms reaches_comparable
#print axioms sum_predecessorFraction_le_one
#print axioms sum_predWeight_le_one
#print axioms card_le_of_predWeight_ge

end PredWeightAntichain
end CollatzConjecture
