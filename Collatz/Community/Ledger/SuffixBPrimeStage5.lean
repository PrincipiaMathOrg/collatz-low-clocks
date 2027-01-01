import Mathlib

/- All-zero suffix + Lemma B-prime stage 5 (lean-280ba41f576b).
Predecessor step-type recovery core, abstract only: the two sw=0
predecessor b-values in the delegate goal, 2*bb and 2*bb + 3^hh,
have opposite parity (3^hh is odd), so parity of b recovers the
step type, and bb is recoverable within each type at fixed hh.
NOT established: that these are exactly the coin-BFS predecessors,
sw = 0 for all all-zero-suffix states, the 2^(s-1) counting
bijection, mu/Gamma. Abstract-conditional only. -/

namespace SuffixBPrimeStage5

theorem pred_type_parity (hh bb : ℕ) :
    Even (2 * bb) ∧ Odd (2 * bb + 3 ^ hh) := by
  refine ⟨⟨bb, by ring⟩, ?_⟩
  have hodd : Odd (3 ^ hh) := Odd.pow (by decide)
  obtain ⟨k, hk⟩ := hodd
  exact ⟨bb + k, by omega⟩

theorem pred_types_distinct (hh bb1 bb2 : ℕ) :
    2 * bb1 ≠ 2 * bb2 + 3 ^ hh := by
  intro h
  have hodd : Odd (3 ^ hh) := Odd.pow (by decide)
  obtain ⟨k, hk⟩ := hodd
  omega

theorem pred_bb_recover_even {bb1 bb2 : ℕ}
    (h : 2 * bb1 = 2 * bb2) : bb1 = bb2 := by omega

theorem pred_bb_recover_odd {hh bb1 bb2 : ℕ}
    (h : 2 * bb1 + 3 ^ hh = 2 * bb2 + 3 ^ hh) : bb1 = bb2 := by omega

end SuffixBPrimeStage5
