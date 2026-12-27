import Collatz.Community.Ledger.OneFamilyBoundedRank

/-!
# The one family `B = 10 + 144 k`: shell normal form at the first wall

Line (a) of the 10 Dec steer, item 1. For a parent `B = 10 + 144 k` of the one family the upper arm
`9 B - 1` equals `4 x - 1` after two forced steps, with `x = 243 k + 17`, so its 2-adic wall point is
`k = -17/243`. On the class `k % 8 = 5` (`8 ∣ x`) the lower arm follows the orbit `1/9, 2/3, 1/3, 1` of
the wall point and lands on a dyadic value. `q_first_wall`: with `243 k + 17 = 2^(V+3) w`, the
comparison `P B ↔ P (9 B - 1)` is exactly `P (1 + 2^V w) ↔ P (3^(V+5) w - 1)`, a dyadic value against a
tower value, for every shortcut-invariant `P`. Forced steps only; no rank, no agreement hypothesis, no
sparseness. It has the same shape as the bottom-row shell forms (`ThreeRow303EvenShellForm`) and is one
instance family of the tower family of the steer.

It proves no comparison: it is a normal form of an open one. Exact count: the class `k % 8 = 5` holds
3,885,300 of the 12,634,218 members of the sparse set below `2^34` (computed, not proved here).
-/

namespace CollatzConjecture.OneFamilyFirstWallForm
open Function

private theorem ss_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

private theorem ss_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih (shortcutStep x))

private theorem lab_even {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (a b : ℕ)
    (h : a % 2 = 0) (hb : a / 2 = b) : P a ↔ P b := by
  have c := hp a
  rw [ss_even a h, hb] at c
  exact c

private theorem lab_odd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (a b : ℕ)
    (h : a % 2 = 1) (hb : (3 * a + 1) / 2 = b) : P a ↔ P b := by
  have c := hp a
  rw [ss_odd a h, hb] at c
  exact c

/-- The escalator: `i` forced odd steps on `2^i u - 1`. -/
theorem odd_run (i u : ℕ) (hu : 0 < u) : shortcutStep^[i] (2 ^ i * u - 1) = 3 ^ i * u - 1 := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have s1 : shortcutStep (2 ^ (i + 1) * u - 1) = 2 ^ i * (3 * u) - 1 := by
      have hpos : 0 < 2 ^ i * u := Nat.mul_pos (by positivity) hu
      have hX : 2 ^ (i + 1) * u = 2 * (2 ^ i * u) := by ring
      have hY : 2 ^ i * (3 * u) = 3 * (2 ^ i * u) := by ring
      rw [hX, hY]
      generalize 2 ^ i * u = X at hpos ⊢
      rw [ss_odd (2 * X - 1) (by omega)]
      omega
    rw [s1, ih (3 * u) (by omega)]
    have e : 3 ^ i * (3 * u) = 3 ^ (i + 1) * u := by ring
    rw [e]

/-- **One family, first wall, shell normal form.** For a family parent `B = 10 + 144 k` write the shell
coordinate `243 k + 17 = 2^(V+3) w`. Then the lower arm reaches the dyadic value `1 + 2^V w` after 7
forced steps and the upper arm reaches the tower value `3^(V+5) w - 1` after `V + 7` forced steps, so
the comparison at `B` is exactly the comparison of these two values. No rank, no agreement hypothesis,
no sparseness and no parity hypothesis on `w` is used. -/
theorem q_first_wall {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k V w : ℕ) (hx : 243 * k + 17 = 2 ^ (V + 3) * w) (hw : 0 < w) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (1 + 2 ^ V * w) ↔ P (3 ^ (V + 5) * w - 1)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ V * w := ⟨_, rfl⟩
  have hx' : 243 * k + 17 = 8 * D := by rw [hD, hx]; ring
  -- lower arm
  have L : P (10 + 144 * k) ↔ P (1 + 2 ^ V * w) := by
    rw [← hD]
    have s1 := lab_even hp (10 + 144 * k) (5 + 72 * k) (by omega) (by omega)
    have s2 := lab_odd hp (5 + 72 * k) (8 + 108 * k) (by omega) (by omega)
    have s3 := lab_even hp (8 + 108 * k) (4 + 54 * k) (by omega) (by omega)
    have s4 := lab_even hp (4 + 54 * k) (2 + 27 * k) (by omega) (by omega)
    obtain ⟨z1, hz1⟩ : ∃ z1, 3 * z1 = 4 * D + 2 := ⟨(4 * D + 2) / 3, by omega⟩
    obtain ⟨z2, hz2⟩ : ∃ z2, 3 * z2 = 2 * D + 1 := ⟨(2 * D + 1) / 3, by omega⟩
    have s5 := lab_odd hp (2 + 27 * k) z1 (by omega) (by omega)
    have s6 := lab_even hp z1 z2 (by omega) (by omega)
    have s7 := lab_odd hp z2 (1 + D) (by omega) (by omega)
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  -- upper arm
  have U : P (9 * (10 + 144 * k) - 1) ↔ P (3 ^ (V + 5) * w - 1) := by
    have t1 := lab_odd hp (9 * (10 + 144 * k) - 1) (134 + 1944 * k) (by omega) (by omega)
    have t2 := lab_even hp (134 + 1944 * k) (32 * D - 1) (by omega) (by omega)
    have e : 32 * D = 2 ^ (V + 5) * w := by rw [hD]; ring
    have t3 : P (32 * D - 1) ↔ P (3 ^ (V + 5) * w - 1) := by
      have c := iter_label hp (V + 5) (2 ^ (V + 5) * w - 1)
      rw [odd_run (V + 5) w hw] at c
      rw [e]
      exact c
    exact t1.trans (t2.trans t3)
  exact iff_congr L U

/-- The class of the first wall is `k % 8 = 5`: there the shell coordinate `243 k + 17` is divisible by
`8`, and `q_first_wall` applies with `V = 0`. Deeper shells `V` are the higher powers of two. -/
theorem q_first_wall_class {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (hk : k % 8 = 5) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (1 + (243 * k + 17) / 8) ↔ P (243 * ((243 * k + 17) / 8) - 1)) := by
  have h := q_first_wall hp k 0 ((243 * k + 17) / 8) (by omega) (by omega)
  simpa using h

end CollatzConjecture.OneFamilyFirstWallForm
