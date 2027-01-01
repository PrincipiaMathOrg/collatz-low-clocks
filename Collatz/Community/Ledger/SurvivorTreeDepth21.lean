import Collatz.Community.Ledger.SurvivorTreeKraft

/-!
# B15 survivor tree at depth 21 (n-bd6fd974d1)

Uses the general survivor tree of `SurvivorTreeKraft` (`S 0 = {0}`,
`S (k+1) = children (S k) \ H k`, `H k` = paper's `H_{24+k}`).

* `child_mod`: `(c + d·3^k) mod 3^j = c mod 3^j` for `j ≤ k` (children keep the
  congruence state of their ancestors at every coarser level).
* `mem_S_mod`: every node of `S (k+1)` descends from a node of `S k` with the same
  residue mod `3^k`.
* `b15_level8`: the level-7 histogram `[0,22,198,391]` forces `|S_7| = 611`,
  `|S_8| = 1591`, `killed_8 = 242`, and `mu_8 = |S_8|/|S_7| = 1591/611`.
* `b15_kraft8`: given `|S_8| = 1591`, `Σ_{k=1}^8 killed_k/3^k + 1591/6561 = 1`.
-/

namespace CollatzConjecture.SurvivorTreeDepth21

open Finset CollatzConjecture.SurvivorTreeKraft

theorem child_mod (c d j k : ℕ) (hjk : j ≤ k) :
    (c + d * 3 ^ k) % 3 ^ j = c % 3 ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [pow_add, ← mul_assoc, mul_comm d, mul_assoc, Nat.add_mul_mod_self_left]

theorem mem_S_mod (H : ℕ → Finset ℕ) (k x : ℕ) (hx : x ∈ S H (k + 1)) :
    ∃ c ∈ S H k, x % 3 ^ k = c ∧ x ∉ H k := by
  simp only [S, children, childSet, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range] at hx
  obtain ⟨⟨c, hc, d, _, rfl⟩, hH⟩ := hx
  refine ⟨c, hc, ?_, hH⟩
  rw [child_mod c d k k le_rfl, Nat.mod_eq_of_lt (Finset.mem_range.mp (S_subset H k hc))]

theorem b15_level8 (H : ℕ → Finset ℕ) (e0 : hist H 7 0 = 0) (e1 : hist H 7 1 = 22)
    (e2 : hist H 7 2 = 198) (e3 : hist H 7 3 = 391) :
    (S H 7).card = 611 ∧ (S H 8).card = 1591 ∧ killed H 7 = 242 ∧
      ((S H 8).card : ℚ) / (S H 7).card = 1591 / 611 := by
  obtain ⟨h7, h8'⟩ := cards_of_hist H 7 0 22 198 391 e0 e1 e2 e3
  have h8 : (S H 8).card = 1591 := h8'
  have k7 : killed H 7 + (S H 8).card = 3 * (S H 7).card := killed_add H 7
  refine ⟨h7, h8, by omega, ?_⟩
  rw [h7, h8]
  norm_num

theorem b15_kraft8 (H : ℕ → Finset ℕ) (h8 : (S H 8).card = 1591) :
    ∑ k ∈ range 8, (killed H k : ℚ) / 3 ^ (k + 1) + 1591 / 6561 = 1 := by
  have := kraft H 8
  rw [h8] at this
  norm_num at this ⊢
  linarith

theorem b15_checksum8 :
    (1:ℚ)/3 + 1/9 + 2/27 + 4/81 + 15/243 + 45/729 + 64/2187 + 242/6561 + 1591/6561 = 1 := by
  norm_num

end CollatzConjecture.SurvivorTreeDepth21
