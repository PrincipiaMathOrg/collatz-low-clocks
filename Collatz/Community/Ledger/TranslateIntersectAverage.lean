import Mathlib

/-!
# Translation averaging of intersection counts

For finite sets `A B` in a finite additive commutative group `G`, the number of
`a ∈ A` with `a + t ∈ B`, summed over all translations `t : G`, is exactly
`|A| * |B|`.  Hence some translate meets `B` in at least the mean
`|A| |B| / |G|` points and some translate meets it in at most the mean.

This is the counting core of Proposition M in note n-e3f7b48b75
(part m-7a1463fb1d29): averaged over box positions the two-level pair count
equals `N_C |𝒜'| / 2^{2C}`, so some position carries at least the mean, which
is what makes every twist-blind bound stop at the mean exponent.
-/

namespace CollatzConjecture.TranslateIntersectAverage

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Number of points of `A` that the translation `t` carries into `B`. -/
def hits (A B : Finset G) (t : G) : ℕ := (A.filter (fun a => a + t ∈ B)).card

/-- Exact average: summing the hit count over all translations gives `|A| |B|`. -/
theorem sum_hits (A B : Finset G) :
    ∑ t : G, hits A B t = A.card * B.card := by
  classical
  unfold hits
  simp only [card_filter]
  rw [Finset.sum_comm]
  have h : ∀ a ∈ A, (∑ t : G, if a + t ∈ B then 1 else 0) = B.card := by
    intro a _
    rw [← card_filter]
    have : (Finset.univ.filter (fun t : G => a + t ∈ B)) = B.image (fun b => b - a) := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro ht
        exact ⟨a + t, ht, by abel⟩
      · rintro ⟨b, hb, rfl⟩
        simpa using hb
    rw [this, card_image_of_injective _ (sub_left_injective)]
  rw [Finset.sum_congr rfl h, sum_const, smul_eq_mul]

/-- Lower bound: some translation hits at least the mean. -/
theorem exists_hits_ge (A B : Finset G) :
    ∃ t : G, A.card * B.card ≤ Fintype.card G * hits A B t := by
  classical
  by_contra hne
  simp only [not_exists, not_le] at hne
  have hlt : ∑ t : G, Fintype.card G * hits A B t
      < ∑ _t : G, A.card * B.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hne t)
  simp only [sum_const, card_univ, smul_eq_mul] at hlt
  rw [← Finset.mul_sum, sum_hits] at hlt
  simp at hlt

/-- Upper bound: some translation hits at most the mean. -/
theorem exists_hits_le (A B : Finset G) :
    ∃ t : G, Fintype.card G * hits A B t ≤ A.card * B.card := by
  classical
  by_contra hne
  simp only [not_exists, not_le] at hne
  have hlt : ∑ _t : G, A.card * B.card
      < ∑ t : G, Fintype.card G * hits A B t :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hne t)
  simp only [sum_const, card_univ, smul_eq_mul] at hlt
  rw [← Finset.mul_sum, sum_hits] at hlt
  simp at hlt

/-- Two-sided form: the maximum hit count is at least the mean and the minimum
is at most the mean (both scaled by `|G|`). -/
theorem exists_hits_two_sided (A B : Finset G) :
    (∃ t : G, A.card * B.card ≤ Fintype.card G * hits A B t) ∧
    (∃ t : G, Fintype.card G * hits A B t ≤ A.card * B.card) :=
  ⟨exists_hits_ge A B, exists_hits_le A B⟩

end CollatzConjecture.TranslateIntersectAverage
