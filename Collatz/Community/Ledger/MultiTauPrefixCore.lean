import Mathlib

/- Exact multi-tau union e4/e5/e6 d24 deeper: prefix slice.
Fourth staged slice of lean-3cc34ead6b49, deepening
MultiTauGainCardCore and MultiTauIncrementCore. The exact union
computation, larger best-N data, same-pool split/replay data and
concrete F/tau/e instantiation are NOT established here. This file
proves the prefix accounting a best-N checker must satisfy: prefix
unions are monotone, each layer lies in the next prefix, gains are
at most the layer size, prefix cardinality equals the sum of gains,
and depth-24 share of a prefix is at most the sum of layer shares.
Collatz is not proved; neither open step (noDivergentOrbit,
noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.MultiTauPrefixCore

variable {α : Type} [DecidableEq α]

/-- Prefix unions are monotone in the number of layers. -/
theorem prefix_mono (F : ℕ → Finset α) {n m : ℕ} (h : n ≤ m) :
    (Finset.range n).biUnion F ⊆ (Finset.range m).biUnion F := by
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, by omega, hxi⟩

/-- Each layer lies in the prefix union that includes it. -/
theorem layer_subset_prefix (F : ℕ → Finset α) {i n : ℕ} (h : i < n) :
    F i ⊆ (Finset.range n).biUnion F := by
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_range]
  exact ⟨i, h, hx⟩

/-- One-step gain is at most the new layer's cardinality. -/
theorem gain_le_layer (F : ℕ → Finset α) (n : ℕ) :
    (F n \ (Finset.range n).biUnion F).card ≤ (F n).card :=
  Finset.card_le_card Finset.sdiff_subset

/-- Prefix cardinality equals the sum of incremental gains. -/
theorem prefix_card_eq_sum_gains (F : ℕ → Finset α) (n : ℕ) :
    ((Finset.range n).biUnion F).card
      = ∑ i ∈ Finset.range n,
          (F i \ (Finset.range i).biUnion F).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : (Finset.range (n + 1)).biUnion F
        = (Finset.range n).biUnion F ∪ F n := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
      constructor
      · rintro ⟨i, hi, hxi⟩
        by_cases h : i = n
        · exact Or.inr (h ▸ hxi)
        · exact Or.inl ⟨i, by omega, hxi⟩
      · rintro (⟨i, hi, hxi⟩ | hx)
        · exact ⟨i, by omega, hxi⟩
        · exact ⟨n, by omega, hx⟩
    rw [hsucc]
    have h1 := Finset.card_union_add_card_inter
      ((Finset.range n).biUnion F) (F n)
    have h2 := Finset.card_sdiff_add_card_inter (F n)
      ((Finset.range n).biUnion F)
    have h3 : (F n ∩ (Finset.range n).biUnion F)
        = ((Finset.range n).biUnion F ∩ F n) := Finset.inter_comm _ _
    rw [h3] at h2
    omega

/-- Prefix cardinality is monotone in the number of layers. -/
theorem prefix_card_mono (F : ℕ → Finset α) {n m : ℕ} (h : n ≤ m) :
    ((Finset.range n).biUnion F).card
      ≤ ((Finset.range m).biUnion F).card :=
  Finset.card_le_card (prefix_mono F h)

/-- Depth-24 share of a prefix union is at most the sum of the
layer shares (hypothesis-free form via cardinality bound). -/
theorem prefix_share_le_sum (F : ℕ → Finset α) (n : ℕ) :
    (((Finset.range n).biUnion F).card : ℚ) / 16777216
      ≤ (∑ i ∈ Finset.range n, (F i).card : ℕ) / 16777216 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast Finset.card_biUnion_le

end CollatzConjecture.MultiTauPrefixCore
