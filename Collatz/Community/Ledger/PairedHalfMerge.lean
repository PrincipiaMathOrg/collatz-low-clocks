import Collatz.Community.Ledger.ShortcutLabel

/-!
# A number meets its predecessor on half of the odd classes

For `h ≥ 1` and odd `q` with `q ≡ 3^h (mod 4)`, the shortcut orbits of `2^h q - 1` and
`2^h q - 2` meet after `h + 2` steps, both at `(3^h q - 1) / 4` (`merge`). The first climbs to
`3^h q - 1 ≡ 0 (mod 4)` by `h` odd steps (`odd_run`); the second halves once, climbs to
`3^(h-1) q - 1 ≡ 2 (mod 4)` (`even_run`), then halves and takes one odd step.

The classes are `X ≡ 2^h (3^h mod 4) - 1 (mod 2^(h+2))` for `X = 2^h q - 1`, that is
`5 mod 8`, `3 mod 16`, `23 mod 32`, `15 mod 64`, `95 mod 128`, … For each `h ≥ 1` they hold
`2^-(h+1)` of the odd numbers, so together exactly one half.

**Use in S46 (n-679359a123).** In the positive alternative of `signed_or_positive`,
`PositiveRow.link` gives `P (3*a/2)` at the rejected `X = 3a` outside its one exception. With
`paid_half` this excludes every such `X` with `X + 1 = 2^h q`, `q ≡ 3^h (mod 4)`, for every
`h ≥ 1`. The case `h = 2` is the conclusion `3*a%16≠3` of `PositiveRow.link`.

The only hypothesis on `P` is the label property `∀ n, P n ↔ P (shortcutStep n)`, which is
`Row314CriticalTransfer.Inv P`.

`step_odd`, `step_even`, `odd_run` and `three_pow_mod_four` restate ledger facts (for example
`FailedHelperTowerForm.tower`, `SparseMersenneBothArms`, `AdjacentMergeRow18717`). They are kept
here so that this file depends only on `ShortcutLabel` (six modules in all).
-/

namespace CollatzConjecture.PairedHalfMerge

open Function

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have e : ¬ Even n := by rw [Nat.not_even_iff]; exact h
  simp [shortcutStep, e]

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have e : Even n := Nat.even_iff.mpr h
  simp [shortcutStep, e]

/-- `2^k y - 1` climbs to `3^k y - 1` by `k` odd steps. -/
theorem odd_run : ∀ (k y : ℕ), 0 < y → shortcutStep^[k] (2 ^ k * y - 1) = 3 ^ k * y - 1
  | 0, y, _ => by simp
  | k + 1, y, hy => by
    rw [iterate_succ_apply]
    have a : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by ring
    have b : 2 ^ k * (3 * y) = 3 * (2 ^ k * y) := by ring
    have c : 3 ^ (k + 1) * y = 3 ^ k * (3 * y) := by ring
    have p : 0 < 2 ^ k * y := by positivity
    have s : shortcutStep (2 ^ (k + 1) * y - 1) = 2 ^ k * (3 * y) - 1 := by
      rw [a, b]
      generalize 2 ^ k * y = N at p ⊢
      rw [step_odd (by omega)]
      omega
    rw [s, odd_run k (3 * y) (by omega), c]

/-- `2^(k+1) y - 2` halves once and then climbs to `3^k y - 1`. -/
theorem even_run (k y : ℕ) (hy : 0 < y) :
    shortcutStep^[k + 1] (2 ^ (k + 1) * y - 2) = 3 ^ k * y - 1 := by
  rw [iterate_succ_apply]
  have a : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by ring
  have p : 0 < 2 ^ k * y := by positivity
  have s : shortcutStep (2 ^ (k + 1) * y - 2) = 2 ^ k * y - 1 := by
    rw [a]
    generalize 2 ^ k * y = N at p ⊢
    rw [step_even (by omega)]
    omega
  rw [s, odd_run k y hy]

theorem three_pow_mod_four (k : ℕ) : 3 ^ k % 4 = 1 ∨ 3 ^ k % 4 = 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    generalize 3 ^ k = x at ih ⊢
    omega

/-- On the class `q ≡ 3^(k+1) (mod 4)` the cofactor `3^k q` is `3 mod 4`. -/
theorem cofactor_mod (k q : ℕ) (hm : q % 4 = 3 ^ (k + 1) % 4) : 3 ^ k * q % 4 = 3 := by
  have hq : q % 4 = (3 * 3 ^ k) % 4 := by rw [hm, pow_succ, mul_comm]
  rcases three_pow_mod_four k with h | h
  · have g : q % 4 = 3 := by generalize 3 ^ k = x at h hq; omega
    rw [Nat.mul_mod, h, g]
  · have g : q % 4 = 1 := by generalize 3 ^ k = x at h hq; omega
    rw [Nat.mul_mod, h, g]

/-- The two final steps: from `3M - 1` and from `M - 1` with `M ≡ 3 (mod 4)`. -/
theorem last_two (M : ℕ) (hM : M % 4 = 3) :
    shortcutStep^[2] (3 * M - 1) = shortcutStep^[2] (M - 1) := by
  show shortcutStep (shortcutStep (3 * M - 1)) = shortcutStep (shortcutStep (M - 1))
  rw [step_even (n := 3 * M - 1) (by omega), step_even (n := (3 * M - 1) / 2) (by omega),
    step_even (n := M - 1) (by omega), step_odd (n := (M - 1) / 2) (by omega)]
  omega

/-- **The merge.** For `h ≥ 1` and odd `q ≡ 3^h (mod 4)`, the orbits of `2^h q - 1` and
`2^h q - 2` meet after `h + 2` steps. -/
theorem merge (h q : ℕ) (hh : 1 ≤ h) (hq : q % 2 = 1) (hm : q % 4 = 3 ^ h % 4) :
    shortcutStep^[h + 2] (2 ^ h * q - 1) = shortcutStep^[h + 2] (2 ^ h * q - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [show k + 1 + 2 = 2 + (k + 1) by omega,
    iterate_add_apply shortcutStep 2 (k + 1) (2 ^ (k + 1) * q - 1),
    iterate_add_apply shortcutStep 2 (k + 1) (2 ^ (k + 1) * q - 2),
    odd_run (k + 1) q (by omega), even_run k q (by omega),
    show 3 ^ (k + 1) * q = 3 * (3 ^ k * q) by ring]
  exact last_two _ (cofactor_mod k q hm)

/-- The label form of `merge`. -/
theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h q : ℕ) (hh : 1 ≤ h)
    (hq : q % 2 = 1) (hm : q % 4 = 3 ^ h % 4) : P (2 ^ h * q - 2) ↔ P (2 ^ h * q - 1) :=
  (shortcutLabel_of_meet inv (merge h q hh hq hm)).symm

/-- **The S46 form.** If `X + 1 = 2^h q` with `h ≥ 1` and odd `q ≡ 3^h (mod 4)`, a label has
the same value at `⌊X/2⌋` and at `X`. In `PositiveRow.link` the paid half is `P (3*a/2)` with
`X = 3a`, so the rejected `X` cannot lie on these classes. -/
theorem paid_half {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X h q : ℕ}
    (hX : X + 1 = 2 ^ h * q) (hh : 1 ≤ h) (hq : q % 2 = 1) (hm : q % 4 = 3 ^ h % 4) :
    P (X / 2) ↔ P X := by
  have e : 2 * (2 ^ (h - 1) * q) = 2 ^ h * q := by
    rw [← mul_assoc, ← pow_succ', show h - 1 + 1 = h by omega]
  have p : 0 < 2 ^ (h - 1) * q := by
    have : 0 < q := by omega
    positivity
  have x1 : X = 2 ^ h * q - 1 := by omega
  have x2 : X - 1 = 2 ^ h * q - 2 := by omega
  have half : shortcutStep (X - 1) = X / 2 := by
    rw [step_even (by omega)]
    omega
  rw [← half, ← inv (X - 1), x2, label inv h q hh hq hm, ← x1]

/-- The classes of `merge`: `X = 2^h q - 1` with `q ≡ 3^h (mod 4)` is
`X ≡ 2^h (3^h mod 4) - 1 (mod 2^(h+2))`. -/
theorem class_of (h q : ℕ) (hm : q % 4 = 3 ^ h % 4) :
    (2 ^ h * q - 1) % 2 ^ (h + 2) = 2 ^ h * (3 ^ h % 4) - 1 := by
  obtain ⟨j, hj⟩ : ∃ j, q = 4 * j + 3 ^ h % 4 := ⟨q / 4, by omega⟩
  have hr : 0 < 3 ^ h % 4 := by rcases three_pow_mod_four h with r | r <;> omega
  have hlt : 3 ^ h % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hp : 0 < 2 ^ h := by positivity
  have e : 2 ^ h * q = 2 ^ (h + 2) * j + 2 ^ h * (3 ^ h % 4) := by
    rw [hj, pow_add]; ring
  rw [e]
  have hb : 2 ^ h * (3 ^ h % 4) < 2 ^ (h + 2) := by
    rw [pow_add]; nlinarith
  have hb' : 0 < 2 ^ h * (3 ^ h % 4) := Nat.mul_pos hp hr
  generalize 2 ^ h * (3 ^ h % 4) = c at hb hb' ⊢
  generalize 2 ^ (h + 2) = M at hb ⊢
  rw [show M * j + c - 1 = M * j + (c - 1) by omega, Nat.add_mod, Nat.mul_mod_right, zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- The first classes, by evaluation: `5 mod 8`, `3 mod 16`, `23 mod 32`, `15 mod 64`,
`95 mod 128`. -/
example : (List.range 5).map (fun i => 2 ^ (i + 1) * (3 ^ (i + 1) % 4) - 1) = [5, 3, 23, 15, 95] := by
  decide

end CollatzConjecture.PairedHalfMerge

#print axioms CollatzConjecture.PairedHalfMerge.odd_run
#print axioms CollatzConjecture.PairedHalfMerge.even_run
#print axioms CollatzConjecture.PairedHalfMerge.merge
#print axioms CollatzConjecture.PairedHalfMerge.label
#print axioms CollatzConjecture.PairedHalfMerge.paid_half
#print axioms CollatzConjecture.PairedHalfMerge.class_of
