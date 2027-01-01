import Mathlib
/- Exact multi-tau union: window slice. Exact e4/e5/e6 d24 union,
best-N, gain/orientation and replay data are NOT established.
Abstract finite window union accounting only. Collatz not proved;
neither open step discharged. -/
namespace CollatzConjecture.MultiTauWindowCore
open Finset
theorem window_union_subset_total {α : Type*} [DecidableEq α]
    (F : ℕ → Finset α) (n m : ℕ) :
    (Finset.range m).biUnion (fun i => F (n + i)) ⊆
      (Finset.range (n + m)).biUnion F := by
  intro x hx
  simp only [mem_biUnion, mem_range] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨n + i, by omega, hxi⟩
theorem window_card_le_total {α : Type*} [DecidableEq α]
    (F : ℕ → Finset α) (n m : ℕ) :
    ((Finset.range m).biUnion (fun i => F (n + i))).card ≤
      ((Finset.range (n + m)).biUnion F).card :=
  card_le_card (window_union_subset_total F n m)
theorem window_union_card_le_sum {α : Type*} [DecidableEq α]
    (F : ℕ → Finset α) (n m : ℕ) :
    ((Finset.range m).biUnion (fun i => F (n + i))).card ≤
      ∑ i ∈ Finset.range m, (F (n + i)).card :=
  card_biUnion_le
theorem window_mono_length {α : Type*} [DecidableEq α]
    (F : ℕ → Finset α) {n m k : ℕ} (h : m ≤ k) :
    (Finset.range m).biUnion (fun i => F (n + i)) ⊆
      (Finset.range k).biUnion (fun i => F (n + i)) := by
  intro x hx
  simp only [mem_biUnion, mem_range] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, by omega, hxi⟩
theorem gain_le_window {α : Type*} [DecidableEq α]
    (A W : Finset α) : (W \ A).card ≤ W.card :=
  card_le_card (sdiff_subset)
end CollatzConjecture.MultiTauWindowCore
