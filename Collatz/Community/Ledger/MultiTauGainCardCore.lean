import Mathlib

/- Exact multi-tau union e4/e5/e6 d24 deeper: gain-card slice.
Second staged slice of lean-3cc34ead6b49, deepening the landed
MultiTauUnionCore (check a5f2ff50). The exact union computation,
larger best-N data, same-pool split/replay data are NOT established
here. This file proves: nested-family gain cardinalities decompose
exactly as card(E6\E4) = card(E5\E4) + card(E6\E5); the two gain
layers are disjoint and union to E6\E4; best-N prefix unions are
monotone in N; an orientation predicate partitions a gain layer's
cardinality exactly; replaying a union layer is idempotent; and the
exact residual arithmetic 1 - 633140/1000000 = 366860/1000000 with
gain share bounds. Collatz is not proved; neither open step is
discharged. -/

namespace CollatzConjecture.MultiTauGainCardCore

variable {α : Type} [DecidableEq α]

/-- Gain layers are disjoint for nested families. -/
theorem gain_layers_disjoint {E4 E5 E6 : Finset α}
    (h45 : E4 ⊆ E5) (h56 : E5 ⊆ E6) :
    Disjoint (E5 \ E4) (E6 \ E5) := by
  rw [Finset.disjoint_left]
  intro x hx hx2
  simp only [Finset.mem_sdiff] at hx hx2
  exact hx2.2 hx.1

/-- The two gain layers union exactly to the total gain layer. -/
theorem gain_layers_union {E4 E5 E6 : Finset α}
    (h45 : E4 ⊆ E5) (h56 : E5 ⊆ E6) :
    (E5 \ E4) ∪ (E6 \ E5) = E6 \ E4 := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨hx5, hx4⟩ | ⟨hx6, hx5⟩)
    · exact ⟨h56 hx5, hx4⟩
    · exact ⟨hx6, fun hx4 => hx5 (h45 hx4)⟩
  · rintro ⟨hx6, hx4⟩
    by_cases hx5 : x ∈ E5
    · exact Or.inl ⟨hx5, hx4⟩
    · exact Or.inr ⟨hx6, hx5⟩

/-- Gain cardinality decomposition: total gain card splits at e5. -/
theorem gain_card_decomp {E4 E5 E6 : Finset α}
    (h45 : E4 ⊆ E5) (h56 : E5 ⊆ E6) :
    (E6 \ E4).card = (E5 \ E4).card + (E6 \ E5).card := by
  rw [← gain_layers_union h45 h56,
    Finset.card_union_of_disjoint (gain_layers_disjoint h45 h56)]

/-- Best-N prefix unions are monotone: larger N covers at least as much. -/
theorem bestN_union_mono (F : ℕ → Finset α) {n m : ℕ} (h : n ≤ m) :
    (Finset.range n).biUnion F ⊆ (Finset.range m).biUnion F := by
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, lt_of_lt_of_le hi h, hxi⟩

/-- Hence best-N union cardinalities are monotone in N. -/
theorem bestN_card_mono (F : ℕ → Finset α) {n m : ℕ} (h : n ≤ m) :
    ((Finset.range n).biUnion F).card ≤
      ((Finset.range m).biUnion F).card :=
  Finset.card_le_card (bestN_union_mono F h)

/-- Orientation split of a gain layer: a predicate partitions its
cardinality exactly into the two orientations. -/
theorem orientation_card_split (S : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (S.filter p).card + (S.filter (fun x => ¬ p x)).card = S.card :=
  Finset.card_filter_add_card_filter_not p

/-- Replay idempotence: re-adding an already-present layer changes
nothing, so replaying the e6 layer over e4 ∪ e6 is a no-op. -/
theorem replay_idempotent (E4 E6 : Finset α) :
    (E4 ∪ E6) ∪ E6 = E4 ∪ E6 := by
  rw [Finset.union_assoc, Finset.union_self]

/-- Exact residual arithmetic: after baseline 470540/1000000 plus
e6 gain 162600/1000000, the residual mass is 366860/1000000, and
the gain is less than half the residual. -/
theorem residual_arithmetic :
    (1 : ℚ) - 633140 / 1000000 = 366860 / 1000000 ∧
    (162600 : ℚ) / 1000000 < 366860 / 1000000 / 2 ∧
    (470540 : ℚ) / 1000000 < 633140 / 1000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end CollatzConjecture.MultiTauGainCardCore
