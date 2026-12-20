import Mathlib.Tactic

/- Exact gain accounting core for part `lean-64ad3fca7577`.
Greedy menu picks contribute their *new* elements
`pick \ covered`, which are disjoint from everything already
covered, so gains add with no double counting. Which menu and
weights occur in the Shield callback remains external. -/
namespace GreedyMenuCoverage

open Finset

variable {α : Type*} [DecidableEq α] {w : α → ℚ}

/-- Weight of a finite set. -/
def weight (w : α → ℚ) (s : Finset α) : ℚ := ∑ x ∈ s, w x

/-- Incremental gain of a pick over already-covered elements. -/
def gain (w : α → ℚ) (covered pick : Finset α) : ℚ :=
  weight w (pick \ covered)

/-- No double count, one step: covered weight plus gain equals
weight of covered union pick. -/
theorem weight_union_eq (covered pick : Finset α) :
    weight w covered + gain w covered pick =
      weight w (covered ∪ pick) := by
  unfold gain weight
  rw [← sum_union (by rw [Finset.disjoint_iff_inter_eq_empty]; ext x; simp)]
  congr 1
  ext x
  simp only [mem_union, mem_sdiff]
  tauto

/-- Gain is nonnegative for nonnegative weights, and zero iff
the pick adds no positive-weight element (stated as: gain of a
subset pick is zero). -/
theorem gain_nonneg (hw : ∀ x, 0 ≤ w x) (covered pick : Finset α) :
    0 ≤ gain w covered pick := by
  unfold gain weight
  apply sum_nonneg
  intro x _
  exact hw x

theorem gain_eq_zero_of_subset {covered pick : Finset α}
    (h : pick ⊆ covered) : gain w covered pick = 0 := by
  unfold gain weight
  rw [sdiff_eq_empty_iff_subset.mpr h]
  simp

/-- Exact accounting over a greedy sequence: total gain of
successive picks (each measured against the union of previous
picks) plus initial covered weight equals final covered weight.
Stated for two picks, the induction step; iteration is the same
identity. -/
theorem gain_two_picks (covered p₁ p₂ : Finset α) :
    weight w covered + gain w covered p₁ +
        gain w (covered ∪ p₁) p₂ =
      weight w (covered ∪ p₁ ∪ p₂) := by
  have h1 := weight_union_eq (w := w) covered p₁
  have h2 := weight_union_eq (w := w) (covered ∪ p₁) p₂
  linarith

/-- Coverage certificate: if picks cover the universe `U`
(starting from empty), total exact gain equals `weight U`;
no element is counted twice. -/
theorem coverage_certificate {p₁ p₂ U : Finset α}
    (hcover : p₁ ∪ p₂ = U) :
    gain w ∅ p₁ + gain w p₁ p₂ = weight w U := by
  have h := gain_two_picks (w := w) ∅ p₁ p₂
  simp only [weight, sum_empty, empty_union] at h
  rw [hcover] at h
  unfold gain weight at *
  linarith

/-- Overcount guard: naive pick weights overcount by exactly
the overlap weight when picks intersect. -/
theorem overcount_eq_overlap (p₁ p₂ : Finset α) :
    weight w p₁ + weight w p₂ =
      weight w (p₁ ∪ p₂) + weight w (p₁ ∩ p₂) := by
  unfold weight
  exact (sum_union_inter).symm

#print axioms weight_union_eq
#print axioms coverage_certificate
#print axioms overcount_eq_overlap

end GreedyMenuCoverage
