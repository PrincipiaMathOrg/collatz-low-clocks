import Collatz.Community.Ledger.PairedHalfMerge

/-!
# The entries of a failed signed panel on their minus-one rays

S46, signed branch of `PowerPairedPositiveOrder.signed_or_positive`. At odd `X` the panel
`T(X) = P(9X-10) ∧ P(9X-7) ∧ P(9X-5)` fails, while `P (X-2)` (`FiveRow.adjacent`) and
`P (3X-5)` (the panel at `X/3`) hold, and in the third case also `P (9X-10)` and `P (9X-7)`.

Each entry is put on a minus-one ray next to a paid value, with the cofactor fixed by `X`:

* `ten_ray`, `ten_pair`: with `X - 1 = 2^h q`, after `h` steps `9X-10` and `X-2` are `9x+8`
  and `x = 3^h q - 1`; after `h+2` steps they are `9u+2` and `u`. Every odd `X ≥ 3` has
  such `h ≥ 1` and odd `q`.
* `seven_ray`, `seven_pair`: with `9X-5 = 2^(k+3) w`, after `k+3` steps `9X-7` and `3X-5`
  are `9x+8` and `x = 3^k w - 1`; after `k+5` steps they are `9u+2` and `u`.
* `five_merge`, `five_pair`: with `9X-3 = 2^(k+1) w`, `k ≥ 1`, the orbits of `9X-5` and
  `9X-7` meet after `k+3` steps when `w ≡ 3^k (mod 4)` (`PairedHalfMerge.merge` on
  `(9X-3)/2 = 2^k w`), and otherwise they are `9u+2` and `u` after `k+3` steps.

The label forms `ten_label`, `seven_label` and `five_label` turn a failed entry with a paid
neighbour into a pair `P u ∧ ¬P (9u+2)` with `u > 0`, the shape of the S41 pair `(t, 9t+2)`.
`five_label` also shows that the third case cannot occur on the classes of `five_merge`:
`X ≡ 3 (mod 4)` with `w ≡ 3^k (mod 4)`, exactly one quarter of the odd numbers.

The only hypothesis on `P` is `∀ n, P n ↔ P (shortcutStep n)` (`Row314CriticalTransfer.Inv P`).
`lag_two` restates `PairedOddThirdLag.lag_two` and `odd_cofactor` restates
`ZeroCentreExits.odd_pow_mul`, so that this file needs only `PairedHalfMerge` (seven modules).
-/

namespace CollatzConjecture.PairedSignedRays

open Function PairedHalfMerge

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [step_even (by omega)]
    omega
  · rw [step_odd (by omega)]
    omega

theorem iterate_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih (step_pos hn)

/-- Two steps from an even `x` keep the lag: `9x+8` and `x` go to `9u+2` and `u`. -/
theorem lag_two (x : ℕ) (hx : x % 2 = 0) :
    shortcutStep^[2] (9 * x + 8) = 9 * shortcutStep^[2] x + 2 := by
  show shortcutStep (shortcutStep (9 * x + 8)) = 9 * shortcutStep (shortcutStep x) + 2
  rw [step_even (n := 9 * x + 8) (by omega), step_even (n := x) hx]
  rcases Nat.even_or_odd (x / 2) with ⟨y, hy⟩ | ⟨y, hy⟩
  · rw [step_even (n := (9 * x + 8) / 2) (by omega), step_even (n := x / 2) (by omega)]
    omega
  · rw [step_odd (n := (9 * x + 8) / 2) (by omega), step_odd (n := x / 2) (by omega)]
    omega

/-- Two steps from `x ≡ 0 (mod 4)`: `3x+2` and `x` go to `9u+2` and `u`. -/
theorem lag_two_three (x : ℕ) (hx : x % 4 = 0) :
    shortcutStep^[2] (3 * x + 2) = 9 * shortcutStep^[2] x + 2 := by
  show shortcutStep (shortcutStep (3 * x + 2)) = 9 * shortcutStep (shortcutStep x) + 2
  rw [step_even (n := 3 * x + 2) (by omega), step_odd (n := (3 * x + 2) / 2) (by omega),
    step_even (n := x) (by omega), step_even (n := x / 2) (by omega)]
  omega

theorem odd_cofactor (h q : ℕ) (hq : q % 2 = 1) : 3 ^ h * q % 2 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num [hq]

/-! ## Entry `9X-10` -/

/-- **Entry `9X-10`.** With `X = 2^h q + 1`, after `h` steps `9X-10` is `9x+8`, where `x` is
`X-2` after `h` steps. -/
theorem ten_ray {X h q : ℕ} (hX : X = 2 ^ h * q + 1) (hq : 0 < q) :
    shortcutStep^[h] (9 * X - 10) = 9 * shortcutStep^[h] (X - 2) + 8 := by
  subst hX
  have p : 0 < 2 ^ h * q := by positivity
  have a : 9 * (2 ^ h * q + 1) - 10 = 2 ^ h * (9 * q) - 1 := by
    rw [show 2 ^ h * (9 * q) = 9 * (2 ^ h * q) by ring]
    generalize 2 ^ h * q = N at p ⊢
    omega
  have b : 2 ^ h * q + 1 - 2 = 2 ^ h * q - 1 := by
    generalize 2 ^ h * q = N at p ⊢
    omega
  rw [a, b, odd_run h (9 * q) (by omega), odd_run h q hq,
    show 3 ^ h * (9 * q) = 9 * (3 ^ h * q) by ring]
  have r : 0 < 3 ^ h * q := by positivity
  generalize 3 ^ h * q = M at r ⊢
  omega

theorem ten_pair {X h q : ℕ} (hX : X = 2 ^ h * q + 1) (hq : q % 2 = 1) :
    shortcutStep^[h + 2] (9 * X - 10) = 9 * shortcutStep^[h + 2] (X - 2) + 2 := by
  have q0 : 0 < q := by omega
  rw [show h + 2 = 2 + h by omega, iterate_add_apply, iterate_add_apply, ten_ray hX q0]
  apply lag_two
  have b : X - 2 = 2 ^ h * q - 1 := by
    subst hX
    have p : 0 < 2 ^ h * q := by positivity
    generalize 2 ^ h * q = N at p ⊢
    omega
  rw [b, odd_run h q q0]
  have o := odd_cofactor h q hq
  generalize 3 ^ h * q = M at o ⊢
  omega

/-- **Label form, entry `9X-10`.** A label that holds at `X-2` and fails at `9X-10` separates
`u` from `9u+2`, where `u` is `X-2` after `h+2` steps. -/
theorem ten_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X h q : ℕ}
    (hX : X = 2 ^ h * q + 1) (hh : 1 ≤ h) (hq : q % 2 = 1) (paid : P (X - 2))
    (fail : ¬P (9 * X - 10)) : ∃ u, 0 < u ∧ P u ∧ ¬P (9 * u + 2) := by
  have two : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have big : 0 < X - 2 := by
    subst hX
    have : 2 ≤ 2 ^ h * q := by
      calc 2 ≤ 2 ^ h := two
        _ ≤ 2 ^ h * q := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨shortcutStep^[h + 2] (X - 2), iterate_pos _ big,
    (shortcutLabel_iterate inv _ _).mp paid, ?_⟩
  rw [← ten_pair hX hq, ← shortcutLabel_iterate inv]
  exact fail

/-! ## Entry `9X-7` -/

/-- Three steps of `3X-5` when `9X-5 = 8N`. -/
theorem three_steps {X N : ℕ} (hX : 9 * X - 5 = 8 * N) (hN : 0 < N) :
    shortcutStep^[3] (3 * X - 5) = N - 1 := by
  show shortcutStep (shortcutStep (shortcutStep (3 * X - 5))) = N - 1
  rw [step_even (n := 3 * X - 5) (by omega), step_odd (n := (3 * X - 5) / 2) (by omega),
    step_even (n := (3 * ((3 * X - 5) / 2) + 1) / 2) (by omega)]
  omega

/-- **Entry `9X-7`.** With `9X-5 = 2^(k+3) w`, after `k+3` steps `9X-7` is `9x+8`, where `x`
is `3X-5` after `k+3` steps. -/
theorem seven_ray {X k w : ℕ} (hX : 9 * X - 5 = 2 ^ (k + 3) * w) (hw : 0 < w) :
    shortcutStep^[k + 3] (9 * X - 7) = 9 * shortcutStep^[k + 3] (3 * X - 5) + 8 := by
  have p : 0 < 2 ^ k * w := by positivity
  have e3 : 2 ^ (k + 3) * w = 8 * (2 ^ k * w) := by ring
  have L : shortcutStep^[k + 3] (9 * X - 7) = 3 ^ (k + 2) * w - 1 := by
    have r := even_run (k + 2) w hw
    rw [show k + 2 + 1 = k + 3 by omega] at r
    rw [← r]
    congr 1
    omega
  rw [L, iterate_add_apply, three_steps (N := 2 ^ k * w) (by rw [hX, e3]) p, odd_run k w hw,
    show 3 ^ (k + 2) * w = 9 * (3 ^ k * w) by ring]
  have r : 0 < 3 ^ k * w := by positivity
  generalize 3 ^ k * w = M at r ⊢
  omega

theorem seven_pair {X k w : ℕ} (hX : 9 * X - 5 = 2 ^ (k + 3) * w) (hw : w % 2 = 1) :
    shortcutStep^[k + 5] (9 * X - 7) = 9 * shortcutStep^[k + 5] (3 * X - 5) + 2 := by
  have w0 : 0 < w := by omega
  rw [show k + 5 = 2 + (k + 3) by omega, iterate_add_apply shortcutStep 2 (k + 3) (9 * X - 7),
    iterate_add_apply shortcutStep 2 (k + 3) (3 * X - 5), seven_ray hX w0]
  apply lag_two
  have p : 0 < 2 ^ k * w := by positivity
  rw [iterate_add_apply shortcutStep k 3 (3 * X - 5), three_steps (N := 2 ^ k * w) (by rw [hX]; ring) p, odd_run k w w0]
  have o := odd_cofactor k w hw
  generalize 3 ^ k * w = M at o ⊢
  omega

/-- **Label form, entry `9X-7`.** -/
theorem seven_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X k w : ℕ}
    (hX : 9 * X - 5 = 2 ^ (k + 3) * w) (hw : w % 2 = 1) (paid : P (3 * X - 5))
    (fail : ¬P (9 * X - 7)) : ∃ u, 0 < u ∧ P u ∧ ¬P (9 * u + 2) := by
  have w0 : 0 < w := by omega
  have p : 0 < 2 ^ (k + 3) * w := by positivity
  have big : 0 < 3 * X - 5 := by
    have : 8 ≤ 2 ^ (k + 3) * w := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ (k + 3) * w := Nat.le_mul_of_pos_right _ w0
    omega
  refine ⟨shortcutStep^[k + 5] (3 * X - 5), iterate_pos _ big,
    (shortcutLabel_iterate inv _ _).mp paid, ?_⟩
  rw [← seven_pair hX hw, ← shortcutLabel_iterate inv]
  exact fail

/-! ## Entry `9X-5` -/

theorem first_steps {X k w : ℕ} (hX : 9 * X - 3 = 2 ^ (k + 1) * w) (hw : 0 < w) :
    shortcutStep (9 * X - 5) = 2 ^ k * w - 1 ∧ shortcutStep (9 * X - 7) = 2 ^ k * w - 2 := by
  have p : 0 < 2 ^ k * w := by positivity
  rw [show 2 ^ (k + 1) * w = 2 * (2 ^ k * w) by ring] at hX
  generalize 2 ^ k * w = N at p hX ⊢
  constructor
  · rw [step_even (by omega)]
    omega
  · rw [step_even (by omega)]
    omega

/-- **Entry `9X-5`, merge half.** With `9X-3 = 2^(k+1) w`, `k ≥ 1` and odd `w ≡ 3^k (mod 4)`,
the orbits of `9X-5` and `9X-7` meet after `k+3` steps. -/
theorem five_merge {X k w : ℕ} (hX : 9 * X - 3 = 2 ^ (k + 1) * w) (hk : 1 ≤ k)
    (hw : w % 2 = 1) (hm : w % 4 = 3 ^ k % 4) :
    shortcutStep^[k + 3] (9 * X - 5) = shortcutStep^[k + 3] (9 * X - 7) := by
  obtain ⟨a, b⟩ := first_steps hX (by omega)
  rw [show k + 3 = (k + 2) + 1 by omega, iterate_add_apply shortcutStep (k + 2) 1 (9 * X - 5),
    iterate_add_apply shortcutStep (k + 2) 1 (9 * X - 7), iterate_one, a, b]
  exact merge k w hk hw hm

theorem cofactor_one (j w : ℕ) (hm : w % 4 = 3 ^ (j + 2) % 4) : 3 ^ j * w % 4 = 1 := by
  have h9 : 3 ^ (j + 2) = 9 * 3 ^ j := by ring
  rw [h9] at hm
  rcases three_pow_mod_four j with h | h
  · have g : w % 4 = 1 := by
      generalize 3 ^ j = x at h hm
      omega
    rw [Nat.mul_mod, h, g]
  · have g : w % 4 = 3 := by
      generalize 3 ^ j = x at h hm
      omega
    rw [Nat.mul_mod, h, g]

/-- **Entry `9X-5`, other half.** With `9X-3 = 2^(k+1) w`, `k ≥ 1` and odd
`w ≡ 3^(k+1) (mod 4)`, after `k+3` steps `9X-5` and `9X-7` are `9u+2` and `u`. -/
theorem five_pair {X k w : ℕ} (hX : 9 * X - 3 = 2 ^ (k + 1) * w) (hk : 1 ≤ k)
    (hw : w % 2 = 1) (hm : w % 4 = 3 ^ (k + 1) % 4) :
    shortcutStep^[k + 3] (9 * X - 5) = 9 * shortcutStep^[k + 3] (9 * X - 7) + 2 := by
  have w0 : 0 < w := by omega
  obtain ⟨a, b⟩ := first_steps hX w0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show j + 1 + 3 = 2 + (j + 1) + 1 by omega,
    iterate_add_apply shortcutStep (2 + (j + 1)) 1 (9 * X - 5),
    iterate_add_apply shortcutStep (2 + (j + 1)) 1 (9 * X - 7), iterate_one, a, b,
    iterate_add_apply shortcutStep 2 (j + 1) (2 ^ (j + 1) * w - 1),
    iterate_add_apply shortcutStep 2 (j + 1) (2 ^ (j + 1) * w - 2),
    odd_run (j + 1) w w0, even_run j w w0]
  have c := cofactor_one j w hm
  have e : 3 ^ (j + 1) * w = 3 * (3 ^ j * w) := by ring
  rw [e]
  generalize 3 ^ j * w = M at c ⊢
  rw [show 3 * M - 1 = 3 * (M - 1) + 2 by omega]
  exact lag_two_three (M - 1) (by omega)

/-- **Label form, entry `9X-5`.** With `9X-3 = 2^(k+1) w`, `k ≥ 1`, a label that holds at
`9X-7` and fails at `9X-5` forces `w ≡ 3^(k+1) (mod 4)` and separates `u` from `9u+2`. -/
theorem five_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X k w : ℕ}
    (hX : 9 * X - 3 = 2 ^ (k + 1) * w) (hk : 1 ≤ k) (hw : w % 2 = 1) (paid : P (9 * X - 7))
    (fail : ¬P (9 * X - 5)) :
    w % 4 = 3 ^ (k + 1) % 4 ∧ ∃ u, 0 < u ∧ P u ∧ ¬P (9 * u + 2) := by
  have hm : w % 4 = 3 ^ (k + 1) % 4 := by
    by_contra hne
    have m : w % 4 = 3 ^ k % 4 := by
      have e : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [e] at hne
      rcases three_pow_mod_four k with h | h
      · generalize 3 ^ k = x at h hne ⊢
        omega
      · generalize 3 ^ k = x at h hne ⊢
        omega
    exact fail ((shortcutLabel_of_meet inv (five_merge hX hk hw m)).mpr paid)
  refine ⟨hm, shortcutStep^[k + 3] (9 * X - 7), iterate_pos _ ?_,
    (shortcutLabel_iterate inv _ _).mp paid, ?_⟩
  · have w0 : 0 < w := by omega
    have : 0 < 2 ^ (k + 1) * w := by positivity
    omega
  · rw [← five_pair hX hk hw hm, ← shortcutLabel_iterate inv]
    exact fail

end CollatzConjecture.PairedSignedRays

#print axioms CollatzConjecture.PairedSignedRays.ten_pair
#print axioms CollatzConjecture.PairedSignedRays.ten_label
#print axioms CollatzConjecture.PairedSignedRays.seven_pair
#print axioms CollatzConjecture.PairedSignedRays.seven_label
#print axioms CollatzConjecture.PairedSignedRays.five_merge
#print axioms CollatzConjecture.PairedSignedRays.five_pair
#print axioms CollatzConjecture.PairedSignedRays.five_label
