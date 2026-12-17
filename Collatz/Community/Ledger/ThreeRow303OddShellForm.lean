import Collatz.Community.Ledger.OneFamilyBoundedRank

/-!
# Row 303 at the original Three rank, every odd height: the shell normal form

For a row-303 parent `B = 91 + 144 i` at an odd height `a = 2 h + 1` (`3 B - 1 = 2 * 4^h n`), write the
shell coordinate `3^h n + 1 = 2^V w`, `V >= 1`. `q303_odd_shell_form`: the callback `P B ↔ P (9 B - 1)`
is exactly `P w ↔ P (3^V w - 1)`, the right side of `SecondaryComparisonForms.Q_of_dyadic`, for every
shortcut-invariant `P`, every odd height and every shell. Forced steps only; no rank and no agreement
hypothesis. Companion of `ThreeRow303EvenShellForm` and of `ThreeRow303OddFarShell.q303_odd_shell_iff`
(which, under the agreement below `B`, moves the left side onto the tower for `a >= 17`, `V >= 11`).
No callback is proved: this is a normal form of an open one.
-/

namespace CollatzConjecture.ThreeRow303OddShellForm
open Function

private theorem ss_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

private theorem ss_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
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

private theorem ladder (m u : ℕ) : shortcutStep^[2 * m] (1 + 4 ^ m * u) = 1 + 3 ^ m * u := by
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

private theorem odd_run (i u : ℕ) (hu : 0 < u) : shortcutStep^[i] (2 ^ i * u - 1) = 3 ^ i * u - 1 := by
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

private theorem halvings (i u : ℕ) : shortcutStep^[i] (2 ^ i * u) = u := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have s1 : shortcutStep (2 ^ (i + 1) * u) = 2 ^ i * u := by
      have hX : 2 ^ (i + 1) * u = 2 * (2 ^ i * u) := by ring
      rw [hX, ss_even (2 * (2 ^ i * u)) (by omega)]
      omega
    rw [s1, ih u]

/-- **Row 303, every odd height `a = 2 h + 1`, shell normal form.** The parent is `B = 91 + 144 i` with
`3 B - 1 = 272 + 432 i = 2 * 4^h n`. Write `3^h n + 1 = 2^V w`, `V >= 1`. The lower arm reaches `w` and
the upper arm reaches the tower value `3^V w - 1`, so the callback at `B` is exactly
`P w ↔ P (3^V w - 1)`. Forced steps only; no rank and no agreement hypothesis. -/
theorem q303_odd_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (i n h V w : ℕ) (hB : 272 + 432 * i = 2 * 4 ^ h * n)
    (hx : 3 ^ h * n + 1 = 2 ^ V * w) (hw : 0 < w) (hV : 1 ≤ V) :
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1)) ↔ (P w ↔ P (3 ^ V * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ h * n := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 3 ^ h * n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  have hB' : 272 + 432 * i = 2 * A := by rw [hA, hB]; ring
  have hx' : C + 1 = 2 * D := by
    rw [hC, hD, show 2 * (2 ^ v * w) = 2 ^ (v + 1) * w by ring]
    exact hx
  -- lower arm
  have l1 : shortcutStep (91 + 144 * i) = 1 + A := by
    rw [ss_odd (91 + 144 * i) (by omega)]; omega
  have l2 : shortcutStep^[2 * h] (1 + A) = 2 ^ (v + 1) * w := by
    rw [hA, ladder h n, ← hx]; ring
  have l3 : shortcutStep^[v + 1] (2 ^ (v + 1) * w) = w := halvings (v + 1) w
  have L : P (91 + 144 * i) ↔ P w := by
    have c1 := hp (91 + 144 * i)
    rw [l1] at c1
    have c2 := iter_label hp (2 * h) (1 + A)
    rw [l2] at c2
    have c3 := iter_label hp (v + 1) (2 ^ (v + 1) * w)
    rw [l3] at c3
    exact c1.trans (c2.trans c3)
  -- upper arm
  have u1 : shortcutStep (9 * (91 + 144 * i) - 1) = 1 + 3 * A := by
    rw [ss_even (9 * (91 + 144 * i) - 1) (by omega)]; omega
  have u2 : shortcutStep^[2 * h] (1 + 3 * A) = 1 + 3 * C := by
    have e1 : 1 + 3 * A = 1 + 4 ^ h * (3 * n) := by rw [hA]; ring
    have e2 : 1 + 3 * C = 1 + 3 ^ h * (3 * n) := by rw [hC]; ring
    rw [e1, e2]; exact ladder h (3 * n)
  have u3 : shortcutStep (1 + 3 * C) = 2 ^ v * (3 * w) - 1 := by
    have e : 2 ^ v * (3 * w) = 3 * D := by rw [hD]; ring
    rw [e, ss_even (1 + 3 * C) (by omega)]; omega
  have u4 : shortcutStep^[v] (2 ^ v * (3 * w) - 1) = 3 ^ (v + 1) * w - 1 := by
    have e : 3 ^ v * (3 * w) = 3 ^ (v + 1) * w := by ring
    rw [odd_run v (3 * w) (by omega), e]
  have U : P (9 * (91 + 144 * i) - 1) ↔ P (3 ^ (v + 1) * w - 1) := by
    have c1 := hp (9 * (91 + 144 * i) - 1)
    rw [u1] at c1
    have c2 := iter_label hp (2 * h) (1 + 3 * A)
    rw [u2] at c2
    have c3 := hp (1 + 3 * C)
    rw [u3] at c3
    have c4 := iter_label hp v (2 ^ v * (3 * w) - 1)
    rw [u4] at c4
    exact c1.trans (c2.trans (c3.trans c4))
  exact iff_congr L U

end CollatzConjecture.ThreeRow303OddShellForm
