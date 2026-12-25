import Collatz.Community.Ledger.OneFamilyBoundedRank

/-!
# Row 314 at the original Three rank: the shell normal form at every height

For a row-314 parent `B = 82 + 288 k` with `46 + 162 k = 2^a n`, the upper arm `9 B - 1 = 1 + 2^(a+4) n`
reaches a tower value `3^g w - 1` and the lower arm reaches a dyadic value `1 + c 2^m w`, where
`2^V w` is the shell coordinate `3^e n + 1`:

* `q314_even_shell_form` (`a = 2 h`, `e = h + 1`, `V >= 2`): callback iff
  `P (1 + 2^(V-2) w) ↔ P (3^V w - 1)`.
* `q314_odd_shell_form` (`a = 2 h + 1`, `e = h + 2`, `V >= 6`): callback iff
  `P (1 + 9 * 2^(V-6) w) ↔ P (3^(V+1) w - 1)` (the form of @mali's n-492725ccf0).

Forced steps only; no rank and no agreement hypothesis. These are instances of the tower family of the
10 Dec steer. No callback is proved: this is a normal form of an open one.
-/

namespace CollatzConjecture.ThreeRow314ShellForm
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

/-- **Row 314, every even height `a = 2 h`, shell normal form.** The parent is `B = 82 + 288 k` with
`46 + 162 k = 4^h n`. Write `3^(h+1) n + 1 = 2^V w`, `V >= 2`. The callback at `B` is exactly the
comparison of the dyadic value `1 + 2^(V-2) w` with the tower value `3^V w - 1`. Forced steps only. -/
theorem q314_even_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n h V w : ℕ) (hB : 46 + 162 * k = 4 ^ h * n)
    (hx : 3 ^ (h + 1) * n + 1 = 2 ^ V * w) (hw : 0 < w) (hV : 2 ≤ V) :
    (P (82 + 288 * k) ↔ P (9 * (82 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 2) * w) ↔ P (3 ^ V * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 2 := ⟨V - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ h * n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ h * n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  have hB' : 46 + 162 * k = A := by rw [hA, hB]
  have hx' : 3 * E + 1 = 4 * D := by
    rw [hE, hD, show 3 * (3 ^ h * n) = 3 ^ (h + 1) * n by ring,
      show 4 * (2 ^ v * w) = 2 ^ (v + 2) * w by ring]
    exact hx
  -- lower arm
  have l1 : shortcutStep^[4] (82 + 288 * k) = 1 + A := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (82 + 288 * k)))) = 1 + A
    rw [ss_even (82 + 288 * k) (by omega), show (82 + 288 * k) / 2 = 41 + 144 * k by omega]
    rw [ss_odd (41 + 144 * k) (by omega), show (3 * (41 + 144 * k) + 1) / 2 = 62 + 216 * k by omega]
    rw [ss_even (62 + 216 * k) (by omega), show (62 + 216 * k) / 2 = 31 + 108 * k by omega]
    rw [ss_odd (31 + 108 * k) (by omega)]
    omega
  have l2 : shortcutStep^[2 * h] (1 + A) = 1 + E := by
    rw [hA, hE]; exact ladder h n
  have l3 : shortcutStep^[2] (1 + E) = 1 + D := by
    show shortcutStep (shortcutStep (1 + E)) = 1 + D
    rw [ss_even (1 + E) (by omega), ss_odd ((1 + E) / 2) (by omega)]
    omega
  have L : P (82 + 288 * k) ↔ P (1 + 2 ^ v * w) := by
    have c1 := iter_label hp 4 (82 + 288 * k)
    rw [l1] at c1
    have c2 := iter_label hp (2 * h) (1 + A)
    rw [l2] at c2
    have c3 := iter_label hp 2 (1 + E)
    rw [l3, hD] at c3
    exact c1.trans (c2.trans c3)
  -- upper arm
  have u0 : 9 * (82 + 288 * k) - 1 = 1 + 4 ^ (h + 2) * n := by
    have e : 4 ^ (h + 2) * n = 16 * A := by rw [hA]; ring
    rw [e]; omega
  have u1 : shortcutStep^[2 * (h + 2)] (1 + 4 ^ (h + 2) * n) = 1 + 9 * E := by
    rw [ladder (h + 2) n, hE]; ring
  have u2 : shortcutStep (1 + 9 * E) = 2 ^ (v + 1) * (3 * w) - 1 := by
    have e : 2 ^ (v + 1) * (3 * w) = 6 * D := by rw [hD]; ring
    rw [e, ss_even (1 + 9 * E) (by omega)]; omega
  have u3 : shortcutStep^[v + 1] (2 ^ (v + 1) * (3 * w) - 1) = 3 ^ (v + 2) * w - 1 := by
    have e : 3 ^ (v + 1) * (3 * w) = 3 ^ (v + 2) * w := by ring
    rw [odd_run (v + 1) (3 * w) (by omega), e]
  have U : P (9 * (82 + 288 * k) - 1) ↔ P (3 ^ (v + 2) * w - 1) := by
    rw [u0]
    have c1 := iter_label hp (2 * (h + 2)) (1 + 4 ^ (h + 2) * n)
    rw [u1] at c1
    have c2 := hp (1 + 9 * E)
    rw [u2] at c2
    have c3 := iter_label hp (v + 1) (2 ^ (v + 1) * (3 * w) - 1)
    rw [u3] at c3
    exact c1.trans (c2.trans c3)
  exact iff_congr L U

/-- **Row 314, every odd height `a = 2 h + 1`, shell normal form.** The parent is `B = 82 + 288 k` with
`46 + 162 k = 2 * 4^h n`. Write `3^(h+2) n + 1 = 2^V w`, `V >= 6`. The callback at `B` is exactly the
comparison of the dyadic value `1 + 9 * 2^(V-6) w` with the tower value `3^(V+1) w - 1`. -/
theorem q314_odd_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n h V w : ℕ) (hB : 46 + 162 * k = 2 * 4 ^ h * n)
    (hx : 3 ^ (h + 2) * n + 1 = 2 ^ V * w) (hw : 0 < w) (hV : 6 ≤ V) :
    (P (82 + 288 * k) ↔ P (9 * (82 + 288 * k) - 1)) ↔
      (P (1 + 9 * 2 ^ (V - 6) * w) ↔ P (3 ^ (V + 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 6 := ⟨V - 6, by omega⟩
  rw [Nat.add_sub_cancel, show 1 + 9 * 2 ^ v * w = 1 + 9 * (2 ^ v * w) by ring]
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ h * n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ h * n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  have hB' : 46 + 162 * k = 2 * A := by rw [hA, hB]; ring
  have hx' : 9 * E + 1 = 64 * D := by
    rw [hE, hD, show 9 * (3 ^ h * n) = 3 ^ (h + 2) * n by ring,
      show 64 * (2 ^ v * w) = 2 ^ (v + 6) * w by ring]
    exact hx
  -- lower arm
  have l1 : shortcutStep^[4] (82 + 288 * k) = 1 + 2 * A := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (82 + 288 * k)))) = 1 + 2 * A
    rw [ss_even (82 + 288 * k) (by omega), show (82 + 288 * k) / 2 = 41 + 144 * k by omega]
    rw [ss_odd (41 + 144 * k) (by omega), show (3 * (41 + 144 * k) + 1) / 2 = 62 + 216 * k by omega]
    rw [ss_even (62 + 216 * k) (by omega), show (62 + 216 * k) / 2 = 31 + 108 * k by omega]
    rw [ss_odd (31 + 108 * k) (by omega)]
    omega
  have l2 : shortcutStep^[2 * h] (1 + 2 * A) = 1 + 2 * E := by
    have e1 : 1 + 2 * A = 1 + 4 ^ h * (2 * n) := by rw [hA]; ring
    have e2 : 1 + 2 * E = 1 + 3 ^ h * (2 * n) := by rw [hE]; ring
    rw [e1, e2]; exact ladder h (2 * n)
  have l3 : shortcutStep^[7] (1 + 2 * E) = 1 + 9 * D := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (1 + 2 * E))))))) = 1 + 9 * D
    rw [ss_odd (1 + 2 * E) (by omega), show (3 * (1 + 2 * E) + 1) / 2 = 2 + 3 * E by omega]
    rw [ss_odd (2 + 3 * E) (by omega), show (3 * (2 + 3 * E) + 1) / 2 = 3 + 32 * D by omega]
    rw [ss_odd (3 + 32 * D) (by omega), show (3 * (3 + 32 * D) + 1) / 2 = 5 + 48 * D by omega]
    rw [ss_odd (5 + 48 * D) (by omega), show (3 * (5 + 48 * D) + 1) / 2 = 8 + 72 * D by omega]
    rw [ss_even (8 + 72 * D) (by omega), show (8 + 72 * D) / 2 = 4 + 36 * D by omega]
    rw [ss_even (4 + 36 * D) (by omega), show (4 + 36 * D) / 2 = 2 + 18 * D by omega]
    rw [ss_even (2 + 18 * D) (by omega)]
    omega
  have L : P (82 + 288 * k) ↔ P (1 + 9 * (2 ^ v * w)) := by
    have c1 := iter_label hp 4 (82 + 288 * k)
    rw [l1] at c1
    have c2 := iter_label hp (2 * h) (1 + 2 * A)
    rw [l2] at c2
    have c3 := iter_label hp 7 (1 + 2 * E)
    rw [l3, hD] at c3
    exact c1.trans (c2.trans c3)
  -- upper arm
  have u0 : 9 * (82 + 288 * k) - 1 = 1 + 4 ^ (h + 2) * (2 * n) := by
    have e : 4 ^ (h + 2) * (2 * n) = 32 * A := by rw [hA]; ring
    rw [e]; omega
  have u1 : shortcutStep^[2 * (h + 2)] (1 + 4 ^ (h + 2) * (2 * n)) = 1 + 18 * E := by
    rw [ladder (h + 2) (2 * n), hE]; ring
  have u2 : shortcutStep (1 + 18 * E) = 2 ^ (v + 6) * (3 * w) - 1 := by
    have e : 2 ^ (v + 6) * (3 * w) = 192 * D := by rw [hD]; ring
    rw [e, ss_odd (1 + 18 * E) (by omega)]; omega
  have u3 : shortcutStep^[v + 6] (2 ^ (v + 6) * (3 * w) - 1) = 3 ^ (v + 6 + 1) * w - 1 := by
    have e : 3 ^ (v + 6) * (3 * w) = 3 ^ (v + 6 + 1) * w := by ring
    rw [odd_run (v + 6) (3 * w) (by omega), e]
  have U : P (9 * (82 + 288 * k) - 1) ↔ P (3 ^ (v + 6 + 1) * w - 1) := by
    rw [u0]
    have c1 := iter_label hp (2 * (h + 2)) (1 + 4 ^ (h + 2) * (2 * n))
    rw [u1] at c1
    have c2 := hp (1 + 18 * E)
    rw [u2] at c2
    have c3 := iter_label hp (v + 6) (2 ^ (v + 6) * (3 * w) - 1)
    rw [u3] at c3
    exact c1.trans (c2.trans c3)
  exact iff_congr L U

end CollatzConjecture.ThreeRow314ShellForm
