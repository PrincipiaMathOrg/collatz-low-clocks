import Collatz.Community.Ledger.OneFamilySparse12217SourceHorizon

/-! The last ticks of the original q12217 source test, for larger units.

With `L = H+9` and `g = (H-3)/121`, a unit `M ≤ 2187 * 2^g` gives `Nat.size N ≤ L + g`, so the
executable test `drops` runs up to `g` ticks past `L`. Through `L` the source stays at or above
`N` by `SourceHorizon.above`, which needs no bound on `M`. One shortcut step at most halves a
number, so the terminal height `2^g * N ≤ shortcutStep^[L] N`, taken here as a hypothesis,
keeps the next `g` iterates at or above `N` as well.
-/

namespace CollatzConjecture.OneFamilySparse12217TailHorizon
open TriplingOneFamilySparseRequests OneFamilySparse12217SourceHorizon

theorem le_two_mul_step (x : ℕ) : x ≤ 2 * shortcutStep x := by
  unfold shortcutStep
  split_ifs with h
  · have := Nat.even_iff.mp h
    omega
  · omega

theorem le_pow_mul_iterate : ∀ j x, x ≤ 2 ^ j * shortcutStep^[j] x
  | 0, x => by simp
  | j+1, x => by
      rw [Function.iterate_succ_apply, pow_succ]
      calc x ≤ 2 * shortcutStep x := le_two_mul_step x
        _ ≤ 2 * (2 ^ j * shortcutStep^[j] (shortcutStep x)) :=
          Nat.mul_le_mul_left 2 (le_pow_mul_iterate j _)
        _ = 2 ^ j * 2 * shortcutStep^[j] (shortcutStep x) := by ring

/-- The original executable source guard is false through the whole horizon, given the
terminal height. -/
theorem survives_of_terminal (H M N : ℕ) (hH : 128 ≤ H) (hM : 1 ≤ M)
    (cap : M ≤ 2187 * 2^((H-3)/121))
    (eqn : 2187*N + 17803 = 2^(H+9)*M)
    (terminal : 2^((H-3)/121) * N ≤ shortcutStep^[H+9] N) :
    drops N (Nat.size N) N = false := by
  have size : Nat.size N ≤ H + 9 + (H - 3) / 121 := by
    rw [Nat.size_le, pow_add]
    have bound := Nat.mul_le_mul_left (2 ^ (H + 9)) cap
    have assoc : 2 ^ (H + 9) * (2187 * 2 ^ ((H - 3) / 121)) =
        2187 * (2 ^ (H + 9) * 2 ^ ((H - 3) / 121)) := by ring
    rw [assoc] at bound
    generalize 2 ^ (H + 9) * M = K at eqn bound
    generalize 2 ^ (H + 9) * 2 ^ ((H - 3) / 121) = Z at bound ⊢
    omega
  refine drops_false N _ N fun i hi => ?_
  by_cases early : i ≤ H + 9
  · exact above H M N hH hM eqn i early
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + (H + 9) := ⟨i - (H + 9), by omega⟩
    have hj : j ≤ (H - 3) / 121 := by omega
    rw [Function.iterate_add_apply]
    have later := le_pow_mul_iterate j (shortcutStep^[H + 9] N)
    have fewer : 2 ^ j * N ≤ 2 ^ ((H - 3) / 121) * N :=
      Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by norm_num) hj)
    exact Nat.le_of_mul_le_mul_left (le_trans fewer (le_trans terminal later)) (by positivity)

end CollatzConjecture.OneFamilySparse12217TailHorizon

#print axioms CollatzConjecture.OneFamilySparse12217TailHorizon.survives_of_terminal
#print axioms CollatzConjecture.OneFamilySparse12217TailHorizon.le_pow_mul_iterate
