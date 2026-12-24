import Mathlib

/-!
Abstract Eeff residual decomposition identity (part lean-e02dc0032f12).
No DP/census specifics: masses, values and selection values are explicit.
Consumer context (paper): mig105/Eeff chain n-ac72c1c3c5.
-/

namespace EeffResidual

open Finset

variable {ι : Type*} {s : Finset ι} {m d sel : ι → ℝ} {a b : ℝ}

/-- Exact residual identity: with `M = ∑ mᵢ`, `selB = (∑ mᵢ selᵢ)/M`,
`EB = (∑ mᵢ dᵢ)/M` and `Eeff = (selB - a)/b`,
`Eeff = EB + (∑ mᵢ (selᵢ - a - b dᵢ)) / (M b)`. -/
theorem eeff_eq (hm : ∀ i ∈ s, 0 ≤ m i) (hM : 0 < ∑ i ∈ s, m i) (hb : b ≠ 0) :
    ((∑ i ∈ s, m i * sel i) / (∑ i ∈ s, m i) - a) / b
      = (∑ i ∈ s, m i * d i) / (∑ i ∈ s, m i)
        + (∑ i ∈ s, m i * (sel i - a - b * d i)) / ((∑ i ∈ s, m i) * b) := by
  have hM' : (∑ i ∈ s, m i) ≠ 0 := ne_of_gt hM
  have hsum : (∑ i ∈ s, m i * (sel i - a - b * d i))
      = (∑ i ∈ s, m i * sel i) - a * (∑ i ∈ s, m i)
        - b * (∑ i ∈ s, m i * d i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  field_simp
  ring

/-- Split version over the negative / nonnegative `d` partition of the index set. -/
theorem eeff_eq_split (hm : ∀ i ∈ s, 0 ≤ m i) (hM : 0 < ∑ i ∈ s, m i) (hb : b ≠ 0) :
    ((∑ i ∈ s, m i * sel i) / (∑ i ∈ s, m i) - a) / b
      = (∑ i ∈ s, m i * d i) / (∑ i ∈ s, m i)
        + (∑ i ∈ s.filter (fun i => d i < 0), m i * (sel i - a - b * d i))
            / ((∑ i ∈ s, m i) * b)
        + (∑ i ∈ s.filter (fun i => ¬ d i < 0), m i * (sel i - a - b * d i))
            / ((∑ i ∈ s, m i) * b) := by
  rw [eeff_eq (d := d) hm hM hb, add_assoc, ← add_div,
    Finset.sum_filter_add_sum_filter_not s (fun i => d i < 0)
      (fun i => m i * (sel i - a - b * d i))]

#print axioms eeff_eq
#print axioms eeff_eq_split

end EeffResidual
