import Collatz.Community.Ledger.AdjacentPairChain

/-!
# The pair walk: one shortcut step on a relation `y = 3^e x + b`

`PairRel e b x y` means `y = 3^e x + b` (`b` an integer). One shortcut step on both points sends the
relation `(e, b)` to another one that depends only on `(e, b)` and the parity of `x`:

* `b` even, `x` even: `(e, b/2)` (`step_even_even`);
* `b` even, `x` odd: `(e, (3b+1-3^e)/2)` (`step_even_odd`);
* `b` odd, `x` even: `(e+1, (3b+1)/2)` (`step_odd_even`);
* `b` odd, `e ≥ 1`, `x` odd: `(e-1, (b-3^(e-1))/2)` (`step_odd_odd`);
* `e = 0`, `b` odd, `x` odd: the points exchange roles, `(1, (1-3b)/2)` (`step_zero_odd`).

Every comparison `P y ↔ P x` of a shortcut-invariant label is kept by the step (`cmp_step`); the
relation `(0, 0)` is equality and is entered only from `(1, 1)` at odd `x` (`merge_one_one`).
-/

namespace CollatzConjecture.AdjacentPairWalk
open Function

/-- The relation `(e, b)` between two points: `y = 3^e x + b`. -/
def PairRel (e : ℕ) (b : ℤ) (x y : ℕ) : Prop := (y : ℤ) = 3^e * (x : ℤ) + b

private theorem ev (n : ℕ) : shortcutStep (2*n) = n := by
  have e : Even (2*n) := ⟨n, by ring⟩
  rw [shortcutStep, if_pos e]; omega

private theorem od (n : ℕ) : shortcutStep (2*n+1) = 3*n+2 := by
  have o : ¬Even (2*n+1) := by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
  rw [shortcutStep, if_neg o]; omega

private theorem lab {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a b : ℕ}
    (h : shortcutStep a = b) : P a ↔ P b := by rw [← h]; exact inv a

private theorem pow_odd (e : ℕ) : ∃ q : ℤ, (3:ℤ)^e = 2*q+1 := by
  have h : Odd ((3:ℤ)^e) := Odd.pow ⟨1, by norm_num⟩
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq⟩

private theorem even_of {y : ℕ} {z : ℤ} (h : (y:ℤ) = 2*z) : ∃ m : ℕ, y = 2*m := ⟨y/2, by omega⟩

private theorem odd_of {y : ℕ} {z : ℤ} (h : (y:ℤ) = 2*z+1) : ∃ m : ℕ, y = 2*m+1 := ⟨y/2, by omega⟩

/-- One shortcut step on both points keeps every comparison. -/
theorem cmp_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (x y : ℕ) :
    (P y ↔ P x) ↔ (P (shortcutStep y) ↔ P (shortcutStep x)) := by
  rw [← inv y, ← inv x]

/-- `b` even, `x` even: `(e, b) → (e, b/2)`. -/
theorem step_even_even {e : ℕ} {b b' : ℤ} {s y : ℕ} (h : PairRel e b (2*s) y) (hb : b = 2*b') :
    PairRel e b' (shortcutStep (2*s)) (shortcutStep y) := by
  unfold PairRel at h ⊢
  push_cast at h
  obtain ⟨m, rfl⟩ := even_of (y := y) (z := 3^e * (s:ℤ) + b') (by rw [h, hb]; ring)
  rw [ev, ev]
  push_cast at h
  linarith

/-- `b` even, `x` odd: `(e, b) → (e, (3b+1-3^e)/2)`. -/
theorem step_even_odd {e : ℕ} {b b' : ℤ} {s y : ℕ} (h : PairRel e b (2*s+1) y)
    (hb : 2*b' = 3*b+1-3^e) : PairRel e b' (shortcutStep (2*s+1)) (shortcutStep y) := by
  unfold PairRel at h ⊢
  push_cast at h
  obtain ⟨q, hq⟩ := pow_odd e
  obtain ⟨m, rfl⟩ := odd_of (y := y) (z := 3^e * (s:ℤ) + 2*q + b' - b) (by rw [h]; linarith)
  rw [od, od]
  push_cast at h ⊢
  linarith

/-- `b` odd, `x` even: `(e, b) → (e+1, (3b+1)/2)` (also at `e = 0`). -/
theorem step_odd_even {e : ℕ} {b b' : ℤ} {s y : ℕ} (h : PairRel e b (2*s) y)
    (hb : 2*b' = 3*b+1) : PairRel (e+1) b' (shortcutStep (2*s)) (shortcutStep y) := by
  unfold PairRel at h ⊢
  push_cast at h
  obtain ⟨m, rfl⟩ := odd_of (y := y) (z := 3^e * (s:ℤ) + b' - b - 1) (by rw [h]; linarith)
  rw [ev, od, pow_succ]
  push_cast at h ⊢
  linarith

/-- `b` odd, `e ≥ 1`, `x` odd: `(e+1, b) → (e, (b-3^e)/2)`. -/
theorem step_odd_odd {e : ℕ} {b b' : ℤ} {s y : ℕ} (h : PairRel (e+1) b (2*s+1) y)
    (hb : 2*b' = b-3^e) : PairRel e b' (shortcutStep (2*s+1)) (shortcutStep y) := by
  unfold PairRel at h ⊢
  rw [pow_succ] at h
  push_cast at h
  obtain ⟨m, rfl⟩ := even_of (y := y) (z := 3 * (3^e * (s:ℤ)) + 2 * 3^e + b') (by rw [h]; linarith)
  rw [od, ev]
  push_cast at h ⊢
  linarith

/-- `e = 0`, `b` odd, `x` odd: the two points exchange roles, `(0, b) → (1, (1-3b)/2)`. -/
theorem step_zero_odd {b b' : ℤ} {s y : ℕ} (h : PairRel 0 b (2*s+1) y)
    (hb : 2*b' = 1-3*b) : PairRel 1 b' (shortcutStep y) (shortcutStep (2*s+1)) := by
  unfold PairRel at h ⊢
  rw [pow_zero, one_mul] at h
  rw [pow_one]
  push_cast at h
  obtain ⟨m, rfl⟩ := even_of (y := y) (z := (s:ℤ) + 2*b + b') (by rw [h]; linarith)
  rw [od, ev]
  push_cast at h ⊢
  linarith

/-- At `e = 0` the relation is symmetric up to the sign of `b`. -/
theorem rel_zero_symm {b : ℤ} {x y : ℕ} (h : PairRel 0 b x y) : PairRel 0 (-b) y x := by
  unfold PairRel at h ⊢
  rw [pow_zero, one_mul] at h ⊢
  linarith

/-- The relation `(0, 0)` is equality. -/
theorem rel_zero_zero {x y : ℕ} (h : PairRel 0 0 x y) : y = x := by
  unfold PairRel at h
  simpa using h

/-- The only entrance to `(0, 0)`: from `(1, 1)` at odd `x` the two points merge in one step. -/
theorem merge_one_one {s y : ℕ} (h : PairRel 1 1 (2*s+1) y) :
    shortcutStep y = shortcutStep (2*s+1) :=
  rel_zero_zero (step_odd_odd (e := 0) (b' := 0) h (by norm_num))

/-- A relation that merges after `n` common steps settles the comparison. -/
theorem cmp_of_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) {x y : ℕ}
    (h : shortcutStep^[n] y = shortcutStep^[n] x) : P y ↔ P x := by
  have it : ∀ (n z : ℕ), P z ↔ P (shortcutStep^[n] z) := by
    intro n
    induction n with
    | zero => intro z; exact Iff.rfl
    | succ k ih => intro z; rw [Function.iterate_succ_apply]; exact (inv z).trans (ih _)
  rw [it n y, it n x, h]

end CollatzConjecture.AdjacentPairWalk
