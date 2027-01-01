import Mathlib
/- Multi-tau: sum eighth slice. Exact union/gain data NOT established. Abstract sum accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.MultiTauSumEighthCore

theorem sum_const_le {α : Type*} {s : Finset α} {f : α → ℕ} {B : ℕ}
    (h : ∀ i ∈ s, f i ≤ B) : ∑ i ∈ s, f i ≤ s.card * B := by
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]
theorem sum_mono {α : Type*} {s : Finset α} {f g : α → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i :=
  Finset.sum_le_sum h
theorem gain_window_le {gain base B : ℕ} (h : gain ≤ B) : base + gain ≤ base + B := by omega
theorem tau_triple_le {a b c B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) :
    a + b + c ≤ 3 * B := by omega
theorem union_card_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
end CollatzConjecture.MultiTauSumEighthCore
