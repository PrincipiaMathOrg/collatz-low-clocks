import Mathlib

/-!
# Mirror control for the 64-step block estimate: the 17-cycle of `T'` pays `+1968` per 11 blocks

`T'(y) = y/2` (even), `(3y-1)/2` (odd) is `T` conjugated by `x ↦ -x`. Its cycle through 17 is
`17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34` (11 steps, 7 odd) and stays above 15, so the stop
of n-a9bd8a5d1a §3 never fires on it.

* `cycle17`: `T'^[11] 17 = 17`, and every point of the cycle is `≥ 16`.
* `cost11`: `∑_{j<11} (W'_j(17)^2 - 128) = 1968`, with `W'_j(z) = 2 J'_64(T'^{64 j} z) - 64`.
* `cost_mul`: `P'(17, 11 m) = 1968 m` for every `m`.

So for `T'` a row on the 17-cycle has signed block sum `+1968 m` over `11 m` blocks:
`123/44` per step, growing linearly. If the restarts of the mirror octave fall into the 17-basin
with positive density, then `P'_k ≥ c Q M` and the estimate `P_k ≤ C Q log k` fails for `3x-1`.
Any proof of the estimate for `T` must therefore use a property that `T'` lacks.
(Constants first computed in general chat by fabianfranz and mali; here checked by the kernel.)
-/

namespace CollatzConjecture.MirrorCycleCost


/-- The mirror shortcut map. -/
def mstep (y : ℕ) : ℕ := if y % 2 = 0 then y / 2 else (3 * y - 1) / 2

/-- Number of odd departures in the first `ℓ` steps of `mstep`. -/
def moc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | ℓ + 1, y => (if y % 2 = 0 then 0 else 1) + moc ℓ (mstep y)

/-- Mirror block cost of a row of `m` complete 64-step blocks. -/
def mP (z m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, (((2 : ℤ) * moc 64 (mstep^[64 * j] z) - 64) ^ 2 - 128)

theorem cycle17 : mstep^[11] 17 = 17 ∧ ∀ i < 11, 16 ≤ mstep^[i] 17 := by
  decide +kernel

theorem period704 : mstep^[704] 17 = 17 := by
  decide +kernel

theorem cost11 : mP 17 11 = 1968 := by
  decide +kernel

theorem mP_add (z a b : ℕ) : mP z (a + b) = mP z a + mP (mstep^[64 * a] z) b := by
  unfold mP
  rw [Finset.sum_range_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Function.iterate_add_apply, show 64 * j + 64 * a = 64 * (a + j) by ring]

theorem cost_mul : ∀ m : ℕ, mP 17 (11 * m) = 1968 * m
  | 0 => by
    simp only [mP, Nat.cast_zero, mul_zero, Finset.range_zero, Finset.sum_empty]
  | m + 1 => by
    rw [show 11 * (m + 1) = 11 * m + 11 by ring, mP_add, cost_mul m]
    have : mstep^[64 * (11 * m)] 17 = 17 := by
      rw [show 64 * (11 * m) = 704 * m by ring]
      induction m with
      | zero => rfl
      | succ n ih => rw [show 704 * (n + 1) = 704 + 704 * n by ring, Function.iterate_add_apply, ih, period704]
    rw [this, cost11]
    push_cast
    ring

end CollatzConjecture.MirrorCycleCost
