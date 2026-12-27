import Collatz.Community.Ledger.OneFamilyBoundedRank

/-!
# Row 303 at the original Three rank, every even height: the shell normal form

For a row-303 parent `B = 91 + 144 i` at an even height `a = 2 h` (`3 B - 1 = 4^h n`), write the shell
coordinate `3^h n + 1 = 2^V w`. `q303_even_shell_form`: the callback `P B ↔ P (9 B - 1)` is exactly
`P (1 + 2^V w) ↔ P (3^(V+1) w - 1)`, a dyadic value against a tower value, for every shortcut-invariant
`P`, every height and every shell. Forced steps only (`ladder`, `odd_run`); no rank, no agreement
hypothesis, no parity hypothesis on `n` or `w`.

This is the even-height companion of `ThreeRow303OddFarShell.q303_odd_shell_iff` and one instance of the
tower family of the 10 Dec steer. It proves no callback: it is a normal form of an open one.
-/

namespace CollatzConjecture.ThreeRow303EvenShellForm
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

private theorem step2 (X : ℕ) : shortcutStep (shortcutStep (1 + 4 * X)) = 1 + 3 * X := by
  rw [ss_odd (1 + 4 * X) (by omega)]
  have e : (3 * (1 + 4 * X) + 1) / 2 = 2 + 6 * X := by omega
  rw [e, ss_even (2 + 6 * X) (by omega)]
  omega

/-- The dyadic ladder: `2 m` forced steps on `1 + 4^m u`. -/
theorem ladder (m u : ℕ) : shortcutStep^[2 * m] (1 + 4 ^ m * u) = 1 + 3 ^ m * u := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e, Function.iterate_add_apply]
    have two : shortcutStep^[2] (1 + 4 ^ (m + 1) * u) = 1 + 4 ^ m * (3 * u) := by
      have hX : 1 + 4 ^ (m + 1) * u = 1 + 4 * (4 ^ m * u) := by ring
      have hY : 1 + 4 ^ m * (3 * u) = 1 + 3 * (4 ^ m * u) := by ring
      rw [hX, hY]
      exact step2 (4 ^ m * u)
    rw [two, ih (3 * u)]
    ring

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

/-- **Row 303, every even height `a = 2 h`, shell normal form.** The parent is `B = 91 + 144 i` with
`3 B - 1 = 272 + 432 i = 4^h n`. Write `3^h n + 1 = 2^V w`. Then the lower arm reaches the dyadic value
`1 + 2^V w` after `2 h` forced steps and the upper arm reaches the tower value `3^(V+1) w - 1` after
`2 h + V` forced steps, so the callback at `B` is exactly the comparison of these two values. No rank
and no agreement hypothesis is used. -/
theorem q303_even_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (i n h V w : ℕ) (hh : 1 ≤ h) (hB : 272 + 432 * i = 4 ^ h * n)
    (hx : 3 ^ h * n + 1 = 2 ^ V * w) (hw : 0 < w) :
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1)) ↔
      (P (1 + 2 ^ V * w) ↔ P (3 ^ (V + 1) * w - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ k * n := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 3 ^ k * n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ V * w := ⟨_, rfl⟩
  have hB' : 272 + 432 * i = 4 * A := by rw [hA, hB]; ring
  have hx' : 3 * C + 1 = D := by rw [hC, hD, ← hx]; ring
  -- lower arm
  have l1 : shortcutStep (91 + 144 * i) = 1 + 2 * A := by
    rw [ss_odd (91 + 144 * i) (by omega)]; omega
  have l2 : shortcutStep^[2 * k] (1 + 2 * A) = 1 + 2 * C := by
    have e1 : 1 + 2 * A = 1 + 4 ^ k * (2 * n) := by rw [hA]; ring
    have e2 : 1 + 2 * C = 1 + 3 ^ k * (2 * n) := by rw [hC]; ring
    rw [e1, e2]; exact ladder k (2 * n)
  have l3 : shortcutStep (1 + 2 * C) = 1 + D := by
    rw [ss_odd (1 + 2 * C) (by omega)]; omega
  have L : P (91 + 144 * i) ↔ P (1 + 2 ^ V * w) := by
    have c1 := hp (91 + 144 * i)
    rw [l1] at c1
    have c2 := iter_label hp (2 * k) (1 + 2 * A)
    rw [l2] at c2
    have c3 := hp (1 + 2 * C)
    rw [l3, hD] at c3
    exact c1.trans (c2.trans c3)
  -- upper arm
  have u1 : shortcutStep (9 * (91 + 144 * i) - 1) = 1 + 6 * A := by
    rw [ss_even (9 * (91 + 144 * i) - 1) (by omega)]; omega
  have u2 : shortcutStep^[2 * k] (1 + 6 * A) = 1 + 6 * C := by
    have e1 : 1 + 6 * A = 1 + 4 ^ k * (6 * n) := by rw [hA]; ring
    have e2 : 1 + 6 * C = 1 + 3 ^ k * (6 * n) := by rw [hC]; ring
    rw [e1, e2]; exact ladder k (6 * n)
  have u3 : shortcutStep (1 + 6 * C) = 3 * D - 1 := by
    rw [ss_odd (1 + 6 * C) (by omega)]; omega
  have u4 : shortcutStep^[V] (3 * D - 1) = 3 ^ (V + 1) * w - 1 := by
    have e1 : 3 * D = 2 ^ V * (3 * w) := by rw [hD]; ring
    have e2 : 3 ^ V * (3 * w) = 3 ^ (V + 1) * w := by ring
    rw [e1, odd_run V (3 * w) (by omega), e2]
  have U : P (9 * (91 + 144 * i) - 1) ↔ P (3 ^ (V + 1) * w - 1) := by
    have c1 := hp (9 * (91 + 144 * i) - 1)
    rw [u1] at c1
    have c2 := iter_label hp (2 * k) (1 + 6 * A)
    rw [u2] at c2
    have c3 := hp (1 + 6 * C)
    rw [u3] at c3
    have c4 := iter_label hp V (3 * D - 1)
    rw [u4] at c4
    exact c1.trans (c2.trans (c3.trans c4))
  exact iff_congr L U

end CollatzConjecture.ThreeRow303EvenShellForm
