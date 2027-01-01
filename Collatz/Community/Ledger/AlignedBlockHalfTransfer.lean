import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Aligned blocks: the `u = B/2` versus `81u` transfer

Support for lean-56fe718d9867 (n-b7df0be760, the `u, 81u` clause). With `T = shortcutStep`,
let `B = 16m + 10` (that is, `B ≡ 10 mod 16`), `u = B/2 = 8m + 5` and `X = 9B - 1`.

* `step_B`: `T B = u`.
* `step3_81u`: `T^3 (81u) = 243m + 152`. `step4_X`: `T^4 X = 243m + 152`.
* `transfer`: suppose `T^i u = T^i' (81u)`. Then some `d ≤ 3` gives
  `T^(i+1+d) B = T^(i'+1+d) X`: advance by at most three common steps and adjust the clocks
  by one. So a `u, 81u` meeting with clocks `≤ H - 4` yields a `B, X` meeting with clocks `≤ H`.
* `small_81u`: the first three states of `81u` satisfy `B < K v` with `K = 196609`, so they
  fail the small-value test.

The bound `H - 4 ≥ Nat.size N` on the 73 rays is instance data and is not proved here.
-/

namespace CollatzConjecture.AlignedBlockHalfTransfer
open Function

theorem step_B (m : ℕ) : shortcutStep (16 * m + 10) = 8 * m + 5 := by
  rw [show 16 * m + 10 = 2 * (8 * m + 5) by ring, shortcutStep_two_mul]

theorem step3_81u (m : ℕ) : shortcutStep^[3] (81 * (8 * m + 5)) = 243 * m + 152 := by
  rw [show 81 * (8 * m + 5) = 2 * (324 * m + 202) + 1 by ring]
  show shortcutStep (shortcutStep (shortcutStep (2 * (324 * m + 202) + 1))) = _
  rw [shortcutStep_two_mul_add_one, show 3 * (324 * m + 202) + 2 = 2 * (486 * m + 304) by ring,
    shortcutStep_two_mul, show 486 * m + 304 = 2 * (243 * m + 152) by ring, shortcutStep_two_mul]

theorem step4_X (m : ℕ) : shortcutStep^[4] (9 * (16 * m + 10) - 1) = 243 * m + 152 := by
  rw [show 9 * (16 * m + 10) - 1 = 2 * (72 * m + 44) + 1 by omega]
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (2 * (72 * m + 44) + 1)))) = _
  rw [shortcutStep_two_mul_add_one, show 3 * (72 * m + 44) + 2 = 2 * (108 * m + 67) by ring,
    shortcutStep_two_mul, show 108 * m + 67 = 2 * (54 * m + 33) + 1 by ring,
    shortcutStep_two_mul_add_one, show 3 * (54 * m + 33) + 2 = 2 * (81 * m + 50) + 1 by ring,
    shortcutStep_two_mul_add_one]
  ring

theorem iter_eq (m e : ℕ) :
    shortcutStep^[e + 3] (81 * (8 * m + 5)) = shortcutStep^[e + 4] (9 * (16 * m + 10) - 1) := by
  rw [iterate_add_apply, iterate_add_apply, step3_81u, step4_X]

/-- **Transfer.** A `u, 81u` meeting gives a `B, X` meeting after `d ≤ 3` common steps. -/
theorem transfer (m i i' : ℕ)
    (h : shortcutStep^[i] (8 * m + 5) = shortcutStep^[i'] (81 * (8 * m + 5))) :
    ∃ d ≤ 3, shortcutStep^[i + 1 + d] (16 * m + 10) =
      shortcutStep^[i' + 1 + d] (9 * (16 * m + 10) - 1) := by
  have key : ∀ d, 3 ≤ i' + d → shortcutStep^[i + 1 + d] (16 * m + 10) =
      shortcutStep^[i' + 1 + d] (9 * (16 * m + 10) - 1) := by
    intro d hd
    obtain ⟨e, he⟩ : ∃ e, i' + d = e + 3 := ⟨i' + d - 3, by omega⟩
    have hB : shortcutStep^[i + 1 + d] (16 * m + 10) =
        shortcutStep^[d] (shortcutStep^[i] (8 * m + 5)) := by
      rw [show i + 1 + d = (d + i) + 1 by ring, iterate_succ_apply, step_B, iterate_add_apply]
    rw [hB, h, ← iterate_add_apply, show d + i' = e + 3 by omega, iter_eq,
      show i' + 1 + d = e + 4 by omega]
  by_cases h3 : 3 ≤ i'
  · exact ⟨0, by omega, key 0 (by omega)⟩
  · exact ⟨3 - i', by omega, key (3 - i') (by omega)⟩

/-- The clock bound: meetings with clocks `≤ H - 4` transfer to clocks `≤ H`. -/
theorem transfer_clock {H m i i' : ℕ} (hH : 4 ≤ H) (hi : i ≤ H - 4) (hi' : i' ≤ H - 4)
    (h : shortcutStep^[i] (8 * m + 5) = shortcutStep^[i'] (81 * (8 * m + 5))) :
    ∃ j j', j ≤ H ∧ j' ≤ H ∧
      shortcutStep^[j] (16 * m + 10) = shortcutStep^[j'] (9 * (16 * m + 10) - 1) := by
  obtain ⟨d, hd, e⟩ := transfer m i i' h
  exact ⟨i + 1 + d, i' + 1 + d, by omega, by omega, e⟩

/-- The first three states of `81u` fail the small-value test `K v ≤ B`. -/
theorem small_81u (m k : ℕ) (hk : k < 3) :
    16 * m + 10 < 196609 * shortcutStep^[k] (81 * (8 * m + 5)) := by
  interval_cases k
  · show 16 * m + 10 < 196609 * (81 * (8 * m + 5)); omega
  · show 16 * m + 10 < 196609 * shortcutStep (81 * (8 * m + 5))
    rw [show 81 * (8 * m + 5) = 2 * (324 * m + 202) + 1 by ring, shortcutStep_two_mul_add_one]
    omega
  · show 16 * m + 10 < 196609 * shortcutStep (shortcutStep (81 * (8 * m + 5)))
    rw [show 81 * (8 * m + 5) = 2 * (324 * m + 202) + 1 by ring, shortcutStep_two_mul_add_one,
      show 3 * (324 * m + 202) + 2 = 2 * (486 * m + 304) by ring, shortcutStep_two_mul]
    omega

end CollatzConjecture.AlignedBlockHalfTransfer
