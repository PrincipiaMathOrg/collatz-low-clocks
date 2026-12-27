import Mathlib

/-
[lean-b] Row314 dyadic partition combine interface for lean-67902c5f6f73.

Abstract combine lemmas only: four depth-22 children of a depth-20 parent,
arbitrary finite piece partitions, and the three-way case split
(Keep absent / terminal merger / unshielded Local) used in
n-95b4cc65d9 and n-b17e2b58fe. The Keep/Shield/SourceLeaf exclusions and
the Row314ResidualBuyerRank comparison itself are NOT asserted here;
they must enter as explicit hypotheses or landed lemmas at the caller.
-/

namespace CollatzConjecture.Row314DyadicPartitionCombine

/-- Every depth-22 residue is a depth-20 parent plus one of four children. -/
theorem exists_child_eq {c : ℕ} (hc : c < 2 ^ 22) :
    c = c % 2 ^ 20 + (c / 2 ^ 20) * 2 ^ 20 ∧ c / 2 ^ 20 < 4 := by
  constructor
  · have h := (Nat.mod_add_div c (2 ^ 20)).symm
    rwa [mul_comm (2 ^ 20) (c / 2 ^ 20)] at h
  · apply Nat.div_lt_of_lt_mul
    calc c < 2 ^ 22 := hc
      _ = 4 * 2 ^ 20 := by norm_num

/-- Each of the four children reduces to its parent modulo `2 ^ 20`
    and stays below `2 ^ 22`. -/
theorem child_mod {r k : ℕ} (hr : r < 2 ^ 20) (hk : k < 4) :
    (r + k * 2 ^ 20) % 2 ^ 20 = r ∧ r + k * 2 ^ 20 < 2 ^ 22 := by
  constructor
  · rw [mul_comm k (2 ^ 20), Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hr
  · calc r + k * 2 ^ 20 < 2 ^ 20 + 3 * 2 ^ 20 := by
          apply Nat.add_lt_add_of_lt_of_le hr
          exact Nat.mul_le_mul_right _ (by omega : k ≤ 3)
      _ = 2 ^ 22 := by norm_num

/-- Pointwise combine over the four depth-22 children of one parent:
    if the comparison holds on every child, it holds at every depth-22
    residue reducing to the parent. -/
theorem combine_four {P : ℕ → Prop} {r : ℕ} (hr : r < 2 ^ 20)
    (h : ∀ k, k < 4 → P (r + k * 2 ^ 20))
    {c : ℕ} (hc : c < 2 ^ 22) (hcr : c % 2 ^ 20 = r) : P c := by
  obtain ⟨hceq, hk⟩ := exists_child_eq hc
  rw [hceq, hcr]
  exact h _ hk

/-- Pointwise combine over an arbitrary piece partition (the adaptive
    depth-23/24/25 pieces of n-b17e2b58fe are of this form). -/
theorem combine_of_mem {ι α : Type*} {pieces : ι → Set α} {P : α → Prop}
    (h : ∀ i x, x ∈ pieces i → P x) {i : ι} {x : α} (hx : x ∈ pieces i) :
    P x :=
  h i x hx

/-- Three-way case combine: Keep absent, terminal merger, or unshielded
    Local, each implying the target comparison, gives the comparison. -/
theorem combine_three_cases {KeepAbsent Merger Local P : Prop}
    (hK : KeepAbsent → P) (hM : Merger → P) (hL : Local → P)
    (h : KeepAbsent ∨ Merger ∨ Local) : P := by
  rcases h with h | h | h
  · exact hK h
  · exact hM h
  · exact hL h

end CollatzConjecture.Row314DyadicPartitionCombine
