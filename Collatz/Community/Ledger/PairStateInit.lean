import Collatz.Community.Ledger.MersenneAffine

namespace PairStateInit

open CollatzConjecture MersenneAffine

/-- Pair-state initialisation at clock 13 on the Mersenne family:
    T^13 B = 328049 + 177147u, T^13 X = 12149 + 6561u, and the
    pair-state constant C = T^13 B - 27 * T^13 X = 26, corresponding
    to odd-count difference Delta = 3 (9 odd steps on B, 4 on X,
    Delta = 9 - 4 - 2). -/
theorem pair_state_init (u : ℕ) :
    shortcutStep^[13] (136522 + 73728 * u) = 328049 + 177147 * u ∧
    shortcutStep^[13] (1228697 + 663552 * u) = 12149 + 6561 * u ∧
    (328049 + 177147 * u) - 27 * (12149 + 6561 * u) = 26 ∧
    9 - 4 - 2 = 3 := by
  refine ⟨mersenne_B13 u, mersenne_X13 u, ?_, rfl⟩
  have h : 27 * (12149 + 6561 * u) + 26 = 328049 + 177147 * u := by ring
  omega

theorem pair_state_merge_iff_clock21 (t : ℕ) :
    shortcutStep^[21] (136522 + 73728 * (253 + 256 * t)) =
    shortcutStep^[21] (1228697 + 663552 * (253 + 256 * t)) := by
  rw [(mersenne_merge_253 t).1, (mersenne_merge_253 t).2]

#print axioms pair_state_init
#print axioms pair_state_merge_iff_clock21

end PairStateInit
