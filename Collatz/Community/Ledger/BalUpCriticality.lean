import Mathlib

/-!
BAL-up reduction criticality identities (lean-6ba56bfabd64),
source tcejvan19 n-29a59e5c30: PAIR-lite Lyapunov critical
gamma* = 0.488077, both sums lambda exact; gap from defects;
ballot hypothesis explicit.

The source note gives no finite table or formula for gamma*,
so gamma*, lambda, the ballot bound and all census constants
are explicit hypotheses here.  What is proved is the abstract
finite tilted-sum algebra: the tilted identity, the critical
both-sums-equal-lambda defect identity, the defect gap, and
the conditional ballot consequence.  Neither Row314 callback
is discharged.
-/

namespace CollatzConjecture
namespace BalUpCriticality

open Finset

/-- Tilted sum at parameter `g`: weights times `exp (g * a i)`. -/
noncomputable def tiltedSum {ι : Type*} (s : Finset ι)
    (w a : ι → ℝ) (g : ℝ) : ℝ :=
  ∑ i ∈ s, w i * Real.exp (g * a i)

/-- Tilted identity: shifting the parameter factors out when
all exponents shift by a common constant. -/
theorem tiltedSum_shift {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (g c : ℝ) :
    tiltedSum s w (fun i => a i + c) g
      = Real.exp (g * c) * tiltedSum s w a g := by
  unfold tiltedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add, Real.exp_add]
  ring

/-- Criticality: both tilted sums at `g` equal `lambda`
(the two PAIR-lite sums of the source note). -/
def Critical {ι : Type*} (s : Finset ι) (w₁ a₁ w₂ a₂ : ι → ℝ)
    (g lambda : ℝ) : Prop :=
  tiltedSum s w₁ a₁ g = lambda ∧ tiltedSum s w₂ a₂ g = lambda

/-- At criticality the two tilted sums are equal. -/
theorem tiltedSum_eq_of_critical {ι : Type*} {s : Finset ι}
    {w₁ a₁ w₂ a₂ : ι → ℝ} {g lambda : ℝ}
    (h : Critical s w₁ a₁ w₂ a₂ g lambda) :
    tiltedSum s w₁ a₁ g = tiltedSum s w₂ a₂ g := by
  rw [h.1, h.2]

/-- Defect identity: if weights `γ` sum to `lambda` and the
`γ`-weighted defects `d` sum to `lambda * c`, then the
centered weighted defects sum to zero.  This is the exact
algebra behind "both sums lambda, gap from defects". -/
theorem centered_defect_sum_eq_zero {ι : Type*} {s : Finset ι}
    {γ d : ι → ℝ} {lambda c : ℝ}
    (hγ : ∑ i ∈ s, γ i = lambda)
    (hd : ∑ i ∈ s, γ i * d i = lambda * c) :
    ∑ i ∈ s, γ i * (d i - c) = 0 := by
  have : ∑ i ∈ s, γ i * (d i - c)
      = (∑ i ∈ s, γ i * d i) - c * (∑ i ∈ s, γ i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [this, hd, hγ]
  ring

/-- Defect gap: nonnegative weights and defects bounded below
by `δ` give a weighted defect sum at least `δ * lambda`. -/
theorem defect_gap {ι : Type*} {s : Finset ι} {γ d : ι → ℝ}
    {lambda δ : ℝ}
    (hγ : ∑ i ∈ s, γ i = lambda)
    (hγnn : ∀ i ∈ s, 0 ≤ γ i)
    (hd : ∀ i ∈ s, δ ≤ d i) :
    δ * lambda ≤ ∑ i ∈ s, γ i * d i := by
  rw [← hγ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm δ (γ i)]
  exact mul_le_mul_of_nonneg_left (hd i hi) (hγnn i hi)

/-- Conditional ballot consequence, ballot bound explicit:
a ballot bound `B` on the unweighted count plus a defect
gap `δ * lambda` bounds the total by `B - δ * lambda`
when the total decomposes as ballot minus defects. -/
theorem total_le_of_ballot_and_gap {total ballot defects lambda δ B : ℝ}
    (hdecomp : total = ballot - defects)
    (hballot : ballot ≤ B) (hgap : δ * lambda ≤ defects) :
    total ≤ B - δ * lambda := by
  rw [hdecomp]
  linarith

/-- Critical gamma* as a hypothesis package: existence of a
critical parameter with the source value is assumed, not
proved; the conclusion is only equality of the two sums. -/
theorem exists_critical_sums_eq {ι : Type*} {s : Finset ι}
    {w₁ a₁ w₂ a₂ : ι → ℝ} {lambda : ℝ}
    (h : ∃ g, Critical s w₁ a₁ w₂ a₂ g lambda) :
    ∃ g, tiltedSum s w₁ a₁ g = tiltedSum s w₂ a₂ g := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, tiltedSum_eq_of_critical hg⟩

end BalUpCriticality
end CollatzConjecture
