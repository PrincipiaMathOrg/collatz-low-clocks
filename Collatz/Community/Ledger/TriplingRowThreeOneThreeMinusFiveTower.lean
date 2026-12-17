import Collatz.Community.Ledger.TriplingRowThreeOneThreeMinusFivePoint

/-!
# Row (3;1,3): the `v` arm of the point `k = -34/81` as a `−5` tower

Companion to `TriplingRowThreeOneThreeMinusFivePoint`, which gives the `u` arm as a
`−1` tower and pins the `v` arm `199+486k` at `−5` modulo `3·2^(n+1)`.

Three shortcut steps peel three factors of 2 off `2^a·m − 5` and multiply by 9:
`2^a m − 5 → 3·2^(a−1) m − 7 → 9·2^(a−2) m − 10 → 9·2^(a−3) m − 5`
(odd, odd, even for `a ≥ 3`).  Iterating gives the `−5` tower; on the `v` arm,
with `81k+34 = 2ⁿ z`, it has height `⌊(n+1)/3⌋` blocks.

Nothing here closes the row.  No comparison hypothesis, no `Below`, no extra axioms.
-/

namespace CollatzConjecture.TriplingRowThreeOneThreeMinusFiveTower

open Function

private theorem stepEven (n m : ℕ) (h : n = 2 * m) : shortcutStep n = m := by
  subst h
  show (if Even (2 * m) then 2 * m / 2 else (3 * (2 * m) + 1) / 2) = m
  rw [if_pos (even_two_mul m)]
  omega

private theorem stepOdd (n a m : ℕ) (h : n = 2 * a + 1) (h' : m = 3 * a + 2) :
    shortcutStep n = m := by
  subst h h'
  show (if Even (2 * a + 1) then (2 * a + 1) / 2 else (3 * (2 * a + 1) + 1) / 2) = _
  rw [if_neg (by rw [Nat.even_iff]; omega)]
  omega

/-- A shortcut-invariant predicate is constant along any shortcut iterate. -/
private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Three steps on `8c − 5`, `c ≥ 1`: odd, odd, even, landing on `9c − 5`. -/
private theorem block_core (c : ℕ) (hc : 0 < c) :
    shortcutStep^[3] (8 * c - 5) = 9 * c - 5 := by
  show shortcutStep (shortcutStep (shortcutStep (8 * c - 5))) = 9 * c - 5
  rw [stepOdd (8 * c - 5) (4 * c - 3) (12 * c - 7) (by omega) (by omega),
    stepOdd (12 * c - 7) (6 * c - 4) (18 * c - 10) (by omega) (by omega),
    stepEven (18 * c - 10) (9 * c - 5) (by omega)]

/-- (1) One block of the `−5` tower: three shortcut steps take `2^a m − 5` to
`9·2^(a−3) m − 5`.  The bound `a ≥ 3` is exact (the third step needs evenness). -/
theorem minus_five_block (a m : ℕ) (ha : 3 ≤ a) (hm : 0 < m) :
    shortcutStep^[3] (2 ^ a * m - 5) = 9 * 2 ^ (a - 3) * m - 5 := by
  have e : 2 ^ a * m = 8 * (2 ^ (a - 3) * m) := by
    rw [show a = a - 3 + 3 by omega, pow_add]; simp only [Nat.add_sub_cancel]; ring
  rw [e, block_core _ (Nat.mul_pos (Nat.two_pow_pos _) hm), mul_assoc]

/-- (2) The `−5` tower: `3j` shortcut steps take `2^a m − 5` to `9^j·2^(a−3j) m − 5`
whenever `3j ≤ a`. -/
theorem minus_five_tower (a m j : ℕ) (hm : 0 < m) (h : 3 * j ≤ a) :
    shortcutStep^[3 * j] (2 ^ a * m - 5) = 9 ^ j * 2 ^ (a - 3 * j) * m - 5 := by
  induction j generalizing a m with
  | zero => simp
  | succ j ih =>
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, iterate_add_apply,
      minus_five_block a m (by omega) hm,
      show 9 * 2 ^ (a - 3) * m = 2 ^ (a - 3) * (9 * m) by ring,
      ih (a - 3) (9 * m) (by omega) (by omega),
      show a - 3 - 3 * j = a - (3 * j + 3) by omega]
    ring_nf

/-- (3) The `v` arm of the point `k = −34/81` runs the `−5` tower over the same
2-adic data as the `u` arm: with `81k+34 = 2ⁿ z`, `z > 0`, and `3j ≤ n+1`. -/
theorem v_tower (k n z j : ℕ) (hz : 0 < z) (h : 81 * k + 34 = 2 ^ n * z)
    (hj : 3 * j ≤ n + 1) :
    shortcutStep^[3 * j] (199 + 486 * k) = 9 ^ j * 2 ^ (n + 1 - 3 * j) * 3 * z - 5 := by
  have hv := TriplingRowThreeOneThreeMinusFivePoint.v_minus_five_tower k n z h
  have e : 199 + 486 * k = 2 ^ (n + 1) * (3 * z) - 5 := by
    rw [show 2 ^ (n + 1) * (3 * z) = 3 * 2 ^ (n + 1) * z by ring]; omega
  rw [e, minus_five_tower (n + 1) (3 * z) j (by omega) hj, ← mul_assoc]

/-- (4) Transfer form: every shortcut-invariant predicate takes the same value on the
`v` arm and on the `j`-th floor of its `−5` tower. -/
theorem v_transfer {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k n z j : ℕ)
    (hz : 0 < z) (h : 81 * k + 34 = 2 ^ n * z) (hj : 3 * j ≤ n + 1) :
    P (199 + 486 * k) ↔ P (9 ^ j * 2 ^ (n + 1 - 3 * j) * 3 * z - 5) :=
  iter_label hp (v_tower k n z j hz h hj)

end CollatzConjecture.TriplingRowThreeOneThreeMinusFiveTower
