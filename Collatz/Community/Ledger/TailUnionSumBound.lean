import Mathlib

/-!
Tail union sum bound, conditional-fibre form (abstract finite core).

A pattern-completion tail is a finite union of pattern sets `A i` inside a
fibre `F`. This file formalizes exactly the union-bound step:

* `card_biUnion_le_sum`: the union has cardinality at most the sum of the
  pattern cardinalities.
* `conditional_density_le_sum`: if each pattern occupies at most a fraction
  `c i` of the fibre (explicit hypothesis), the union occupies at most the
  fraction `∑ i, c i` of the fibre.
* `geom_half_sum_le`: the geometric tail `∑ i < n, b / 2^i ≤ 2 * b` for
  `b ≥ 0`.
* `tail_density_le`: packaged form — per-pattern conditional density at most
  `b / 2^i` gives total tail density at most `2 * b`.

Honest scope: this is the abstract union-bound core only. The per-pattern
density bounds for any concrete Psi/StepOnS fibre, and the instantiation of
patterns/fibres, are explicit hypotheses here, not proved. No density bound
of this shape reaches "every member of a sparse set" by itself.
-/

namespace CollatzConjecture.TailUnionSumBound

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Union bound, counting form. -/
theorem card_biUnion_le_sum (s : Finset ι) (A : ι → Finset α) :
    (s.biUnion A).card ≤ ∑ i ∈ s, (A i).card :=
  Finset.card_biUnion_le

/-- Union bound, conditional-fibre density form. The per-pattern bounds
`hA` are explicit hypotheses. -/
theorem conditional_density_le_sum (s : Finset ι) (F : Finset α)
    (A : ι → Finset α) (c : ι → ℚ) (hF : 0 < F.card)
    (hA : ∀ i ∈ s, ((A i).card : ℚ) ≤ c i * F.card) :
    ((s.biUnion A).card : ℚ) / F.card ≤ ∑ i ∈ s, c i := by
  have hcard : ((s.biUnion A).card : ℚ) ≤ ∑ i ∈ s, ((A i).card : ℚ) := by
    have h := card_biUnion_le_sum s A
    calc ((s.biUnion A).card : ℚ) ≤ ((∑ i ∈ s, (A i).card : ℕ) : ℚ) := by
          exact_mod_cast h
      _ = ∑ i ∈ s, ((A i).card : ℚ) := by push_cast; ring
  have hsum : (∑ i ∈ s, ((A i).card : ℚ)) ≤ (∑ i ∈ s, c i) * F.card := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hA
  have hFq : (0 : ℚ) < F.card := by exact_mod_cast hF
  rw [div_le_iff₀ hFq]
  exact le_trans hcard hsum

/-- Geometric tail bound: `∑ i < n, b / 2^i ≤ 2 * b` for `b ≥ 0`. -/
theorem geom_half_sum_le (b : ℚ) (hb : 0 ≤ b) (n : ℕ) :
    ∑ i ∈ Finset.range n, b / 2 ^ i ≤ 2 * b := by
  have hterm : ∀ i : ℕ, b / 2 ^ i = b * (1 / 2 : ℚ) ^ i := by
    intro i
    rw [div_pow, one_pow]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  have hgeom : ∑ i ∈ Finset.range n, (1 / 2 : ℚ) ^ i ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℚ) ≠ 1)]
    have hpos : (0 : ℚ) ≤ (1 / 2) ^ n := by positivity
    rw [div_le_iff_of_neg (by norm_num : (1 / 2 : ℚ) - 1 < 0)]
    linarith
  calc b * ∑ i ∈ Finset.range n, (1 / 2 : ℚ) ^ i
      ≤ b * 2 := by exact mul_le_mul_of_nonneg_left hgeom hb
    _ = 2 * b := by ring

/-- Packaged tail bound: per-pattern conditional density at most `b / 2^i`
(explicit hypothesis) gives total tail density at most `2 * b`. -/
theorem tail_density_le (n : ℕ) (F : Finset α) (A : ℕ → Finset α)
    (b : ℚ) (hb : 0 ≤ b) (hF : 0 < F.card)
    (hA : ∀ i ∈ Finset.range n, ((A i).card : ℚ) ≤ (b / 2 ^ i) * F.card) :
    (((Finset.range n).biUnion A).card : ℚ) / F.card ≤ 2 * b :=
  le_trans (conditional_density_le_sum (Finset.range n) F A
    (fun i => b / 2 ^ i) hF hA) (geom_half_sum_le b hb n)

end CollatzConjecture.TailUnionSumBound
