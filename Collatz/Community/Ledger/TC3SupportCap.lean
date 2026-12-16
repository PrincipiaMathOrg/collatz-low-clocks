import Mathlib.Tactic

/-!
# TC3 support/cap equivalence (abstract form)

Part `lean-3f36f678af52`.  Delta support, cap, uniform-bin
implication with explicit hypotheses.
-/

namespace CollatzConjecture.TC3SupportCap

open Finset

/-- Support: indices with positive weight. -/
def support (w : ℕ → ℚ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun i => 0 < w i)

theorem mem_support {w : ℕ → ℚ} {s : Finset ℕ} {i : ℕ} :
    i ∈ support w s ↔ i ∈ s ∧ 0 < w i := by
  unfold support
  simp [Finset.mem_filter]

/-- Cap: total weight bounded. -/
def Cap (w : ℕ → ℚ) (s : Finset ℕ) (C : ℚ) : Prop :=
  ∑ i ∈ s, w i ≤ C

/-- Uniform-bin implication: per-bin cap times bin count bounds
total. -/
theorem uniform_bin_cap {w : ℕ → ℚ} {bins : Finset ℕ}
    {binCap : ℚ} {binOf : ℕ → Finset ℕ}
    (hbin : ∀ b ∈ bins, ∑ i ∈ binOf b, w i ≤ binCap)
    (hdisj : ∀ b ∈ bins, ∀ b' ∈ bins, b ≠ b' →
      Disjoint (binOf b) (binOf b')) :
    ∑ b ∈ bins, ∑ i ∈ binOf b, w i ≤ bins.card * binCap := by
  calc ∑ b ∈ bins, ∑ i ∈ binOf b, w i
      ≤ ∑ _b ∈ bins, binCap := Finset.sum_le_sum hbin
    _ = bins.card * binCap := by
        rw [Finset.sum_const, nsmul_eq_mul]

theorem support_card_le {w : ℕ → ℚ} {s : Finset ℕ} :
    (support w s).card ≤ s.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

#print axioms uniform_bin_cap
#print axioms mem_support

end CollatzConjecture.TC3SupportCap
