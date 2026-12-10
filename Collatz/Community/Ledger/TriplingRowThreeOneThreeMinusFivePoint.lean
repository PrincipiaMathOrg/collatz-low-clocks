import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# Row (3;1,3): the 2-adic mixed point `k = -34/81`

Source: @mali, findings `n-148fd38019` section 4 (numeric checks for `k < 2000`).

The clock-3 callback row `(d,D) = (1,3)` has a second exact 2-adic mixed point at
`k = -34/81`.  Writing `n = v₂(81k+34)` and `81k+34 = 2ⁿ z` with `z` odd:

* the `u` arm `59+144k` reaches `2·(81k+34) − 1 = 2^(n+1) z − 1` in three shortcut
  steps, hence runs the whole `−1` tower of height `n+1` and lands on `3^(n+1) z − 1`;
* the `v` arm `199+486k` satisfies `v + 5 = 3·2^(n+1)·z`, i.e. `v ≡ −5` modulo
  `3·2^(n+1)`, the same 2-adic precision as the `u` arm's tower height.

Nothing here closes the row.  These are the identities any new receiver, step letter,
gate or interval proposed for row `(3;1,3)` has to serve.  No comparison hypothesis,
no `Below` premise, no extra axioms.
-/

namespace CollatzConjecture.TriplingRowThreeOneThreeMinusFivePoint

open Function

/-- The shortcut map restated as a local lemma, so no foreign definition is unfolded. -/
private theorem step_eq (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem stepEven (n m : ℕ) (h : n = 2 * m) : shortcutStep n = m := by
  subst h
  rw [step_eq, if_pos (even_two_mul m)]
  omega

private theorem stepOdd (n a m : ℕ) (h : n = 2 * a + 1) (h' : m = 3 * a + 2) :
    shortcutStep n = m := by
  subst h
  subst h'
  rw [step_eq, if_neg (by rw [Nat.even_iff]; omega)]
  omega

/-- A shortcut-invariant predicate is constant along any shortcut iterate. -/
private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- (1) Three shortcut steps carry the `u` arm of the point to the bottom of the
`−1` tower over `81k+34`. -/
theorem u_three_steps (k : ℕ) :
    shortcutStep^[3] (59 + 144 * k) = 2 * (81 * k + 34) - 1 := by
  show shortcutStep (shortcutStep (shortcutStep (59 + 144 * k))) = 2 * (81 * k + 34) - 1
  rw [stepOdd (59 + 144 * k) (29 + 72 * k) (89 + 216 * k) (by ring) (by ring),
    stepOdd (89 + 216 * k) (44 + 108 * k) (134 + 324 * k) (by ring) (by ring),
    stepEven (134 + 324 * k) (67 + 162 * k) (by ring)]
  omega

/-- (2) With `81k+34 = 2ⁿ z` and `z > 0`, the `u` arm runs the full `−1` tower:
`n+4` shortcut steps reach `3^(n+1) z − 1`. -/
theorem u_tower (k n z : ℕ) (hz : 0 < z) (h : 81 * k + 34 = 2 ^ n * z) :
    shortcutStep^[n + 4] (59 + 144 * k) = 3 ^ (n + 1) * z - 1 := by
  have hb : 2 * (2 ^ n * z) = 2 ^ (n + 1) * z := by ring
  have e3 : shortcutStep^[3] (59 + 144 * k) = 2 ^ (n + 1) * z - 1 := by
    rw [u_three_steps k, h, hb]
  have hn : n + 4 = n + 1 + 3 := by omega
  rw [hn, iterate_add_apply, e3]
  exact adaptive_odd_shift (n + 1) z hz

/-- (3) The `v` arm of the point is exactly `−5` relative to `6·(81k+34)`. -/
theorem v_minus_five (k : ℕ) : 199 + 486 * k + 5 = 6 * (81 * k + 34) := by ring

/-- (3, corollary) When the `u` arm's tower has height `n`, the `v` arm is `−5`
modulo `3·2^(n+1)`: the same 2-adic precision. -/
theorem v_minus_five_tower (k n z : ℕ) (h : 81 * k + 34 = 2 ^ n * z) :
    199 + 486 * k + 5 = 3 * 2 ^ (n + 1) * z := by
  rw [v_minus_five k, h]; ring

/-- (4) Every shortcut-invariant predicate transfers from the `u` arm of the point to
the top of its `−1` tower.  Only shortcut invariance of `P` is used. -/
theorem transfer {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k n z : ℕ)
    (hz : 0 < z) (h : 81 * k + 34 = 2 ^ n * z) :
    P (59 + 144 * k) ↔ P (3 ^ (n + 1) * z - 1) :=
  iter_label hp (u_tower k n z hz h)

end CollatzConjecture.TriplingRowThreeOneThreeMinusFivePoint
