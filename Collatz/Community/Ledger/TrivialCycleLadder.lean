import Collatz.Ledger.TriplingJointReturnClosure
import Collatz.Community.Ledger.TriplingInitialInterval38

/-! # The trivial-cycle ladder in `upperFirst_depthZero`

Rows B (`b ≡ 7 mod 8`) and C (`b ≡ 11 mod 16`) of the branch `upperFirst_depthZero` are the
single line comparison `L(y) : P(1+y) ↔ P(1+3y)`; the line `q - 1 = 3(p - 1)` passes through
the trivial cycle `{1, 2}`, so `L(4^n m) ↔ L(3^n m)` for every `n` (the odd-even block
`x ↦ (3x+1)/4` fixes `1`). In row C (`b = 3 + 8t`), `3t + 1 = 4^n m` gives a ladder of
length `n`, uniformly in `m`. For `4^n ∣ 3t+1` with `n ≥ 17` both ladder endpoints lie below a
thirty-eighth of the parent weight, and `TriplingInitialInterval38.initial_interval`
pays the comparison for every cofactor. -/

namespace CollatzConjecture.TrivialCycleLadder
open Function

private theorem step_eval (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff]

/-- Two shortcut steps on the odd-even block fix `1`: `1 + 4k ↦ 1 + 3k`. -/
theorem two_steps (k : ℕ) : shortcutStep^[2] (1 + 4 * k) = 1 + 3 * k := by
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  rw [step_eval (1 + 4 * k), if_neg (by omega), step_eval, if_pos (by omega)]
  omega

/-- The ladder on the trivial-cycle line: `1 + 4^n m ↦ 1 + 3^n m` in `2n` steps. -/
theorem ladder (n : ℕ) : ∀ m : ℕ, shortcutStep^[2 * n] (1 + 4 ^ n * m) = 1 + 3 ^ n * m := by
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, iterate_add_apply,
      show 1 + 4 ^ (n + 1) * m = 1 + 4 * (4 ^ n * m) by ring, two_steps,
      show 1 + 3 * (4 ^ n * m) = 1 + 4 ^ n * (3 * m) by ring, ih]
    ring

theorem label_iterate {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [iterate_succ_apply']; exact (ih x).trans (hp _)

/-- The comparison `L(y) : P(1+y) ↔ P(1+3y)` is invariant under the ladder `4^n m ↦ 3^n m`. -/
theorem ladder_comparison {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (n m : ℕ) :
    ((P (1 + 4 ^ n * m) ↔ P (1 + 3 * (4 ^ n * m))) ↔
      (P (1 + 3 ^ n * m) ↔ P (1 + 3 * (3 ^ n * m)))) := by
  have h1 : P (1 + 4 ^ n * m) ↔ P (1 + 3 ^ n * m) := by
    rw [← ladder n m]; exact label_iterate hp _ _
  have h2 : P (1 + 3 * (4 ^ n * m)) ↔ P (1 + 3 * (3 ^ n * m)) := by
    rw [show 1 + 3 * (4 ^ n * m) = 1 + 4 ^ n * (3 * m) by ring,
      show 1 + 3 * (3 ^ n * m) = 1 + 3 ^ n * (3 * m) by ring, ← ladder n (3 * m)]
    exact label_iterate hp _ _
  rw [h1, h2]

/-- Row C of `upperFirst_depthZero` (`b ≡ 11 mod 16`) is the line comparison at `y = 12 + 18k`. -/
theorem rowC_comparison {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ) :
    (P (11 + 16 * k) ↔ P (9 * (11 + 16 * k) - 1)) ↔
      (P (1 + (12 + 18 * k)) ↔ P (1 + 3 * (12 + 18 * k))) := by
  have s1 : shortcutStep (11 + 16 * k) = 17 + 24 * k := by rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (17 + 24 * k) = 26 + 36 * k := by rw [step_eval, if_neg (by omega)]; omega
  have s3 : shortcutStep (26 + 36 * k) = 1 + (12 + 18 * k) := by
    rw [step_eval, if_pos (by omega)]; omega
  have r1 : shortcutStep (9 * (11 + 16 * k) - 1) = 49 + 72 * k := by
    rw [step_eval, if_pos (by omega)]; omega
  have r2 : shortcutStep (49 + 72 * k) = 74 + 108 * k := by rw [step_eval, if_neg (by omega)]; omega
  have r3 : shortcutStep (74 + 108 * k) = 1 + 3 * (12 + 18 * k) := by
    rw [step_eval, if_pos (by omega)]; omega
  have hl : shortcutStep^[3] (11 + 16 * k) = 1 + (12 + 18 * k) := by
    simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [s1, s2, s3]
  have hr : shortcutStep^[3] (9 * (11 + 16 * k) - 1) = 1 + 3 * (12 + 18 * k) := by
    simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [r1, r2, r3]
  rw [label_iterate hp 3 (11 + 16 * k), hl, label_iterate hp 3 (9 * (11 + 16 * k) - 1), hr]

/-- Row B of `upperFirst_depthZero` (`b ≡ 7 mod 8`) is the line comparison at `y = 10 + 12k`. -/
theorem rowB_comparison {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ) :
    (P (7 + 8 * k) ↔ P (9 * (7 + 8 * k) - 1)) ↔
      (P (1 + (10 + 12 * k)) ↔ P (1 + 3 * (10 + 12 * k))) := by
  have hl : shortcutStep (7 + 8 * k) = 1 + (10 + 12 * k) := by
    rw [step_eval, if_neg (by omega)]; omega
  have hr : shortcutStep (9 * (7 + 8 * k) - 1) = 1 + 3 * (10 + 12 * k) := by
    rw [step_eval, if_pos (by omega)]; omega
  rw [hp (7 + 8 * k), hl, hp (9 * (7 + 8 * k) - 1), hr]

/-- Row C with secondary exponent: if `3t+1 = 4^n m` (`b = 3 + 8t`), the comparison at `b`
is the line comparison at `3^n · 3m`, uniformly in `m`. -/
theorem rowC_ladder {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {t n m : ℕ}
    (ht : 3 * t + 1 = 4 ^ n * m) :
    (P (3 + 8 * t) ↔ P (9 * (3 + 8 * t) - 1)) ↔
      (P (1 + 3 ^ n * (3 * m)) ↔ P (1 + 3 * (3 ^ n * (3 * m)))) := by
  have e4 : 4 ^ n * (3 * m) = 3 * (3 * t + 1) := by rw [ht]; ring
  have s1 : shortcutStep (3 + 8 * t) = 5 + 12 * t := by rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (5 + 12 * t) = 8 + 18 * t := by rw [step_eval, if_neg (by omega)]; omega
  have s3 : shortcutStep (8 + 18 * t) = 1 + 4 ^ n * (3 * m) := by
    rw [step_eval, if_pos (by omega), e4]; omega
  have r1 : shortcutStep (9 * (3 + 8 * t) - 1) = 13 + 36 * t := by
    rw [step_eval, if_pos (by omega)]; omega
  have r2 : shortcutStep (13 + 36 * t) = 20 + 54 * t := by rw [step_eval, if_neg (by omega)]; omega
  have r3 : shortcutStep (20 + 54 * t) = 1 + 3 * (4 ^ n * (3 * m)) := by
    rw [step_eval, if_pos (by omega), e4]; omega
  have hl : shortcutStep^[3] (3 + 8 * t) = 1 + 4 ^ n * (3 * m) := by
    simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [s1, s2, s3]
  have hr : shortcutStep^[3] (9 * (3 + 8 * t) - 1) = 1 + 3 * (4 ^ n * (3 * m)) := by
    simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [r1, r2, r3]
  rw [label_iterate hp 3 (3 + 8 * t), hl, label_iterate hp 3 (9 * (3 + 8 * t) - 1), hr]
  exact ladder_comparison hp n (3 * m)

/-- `1026 · 3^n + 114 ≤ 8 · 4^n` from `n = 17` on. -/
theorem pow_gap : ∀ n : ℕ, 17 ≤ n → 1026 * 3 ^ n + 114 ≤ 8 * 4 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    omega

/-- The secondary tail of row C: whenever `3t + 1 = 4^n m` with `n ≥ 17` (equivalently
`2^37 ∣ 3b - 1` for `b = 3 + 8t`), the tripling comparison at `b` holds under ranked
agreement, for every compatible weight and every cofactor `m`. After the ladder both
endpoints lie below `W(b)/38`. -/
theorem rowC_secondaryTail {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {t n m : ℕ} (hn : 17 ≤ n)
    (ht : 3 * t + 1 = 4 ^ n * m)
    (below : TriplingAgreementBelowWith W P (3 + 8 * t)) :
    P (3 + 8 * t) ↔ P (9 * (3 + 8 * t) - 1) := by
  have hW : 3 + 8 * t ≤ W (3 + 8 * t) := (extendedTriplingWeight_ge _).trans (hw.1 _)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ht
    · exact h
  have key : 1026 * (3 ^ n * m) + 114 * m ≤ 8 * (4 ^ n * m) := by
    have h := Nat.mul_le_mul_right m (pow_gap n hn)
    calc 1026 * (3 ^ n * m) + 114 * m = (1026 * 3 ^ n + 114) * m := by ring
      _ ≤ 8 * 4 ^ n * m := h
      _ = 8 * (4 ^ n * m) := by ring
  rw [rowC_ladder hp ht]
  have hA : 3 ^ n * (3 * m) = 3 * (3 ^ n * m) := by ring
  rw [hA]
  generalize 3 ^ n * m = u at key ⊢
  generalize 4 ^ n * m = v at key ht
  have small1 : 38 * (1 + 3 * u) < W (3 + 8 * t) := by omega
  have small2 : 38 * (1 + 3 * (3 * u)) < W (3 + 8 * t) := by omega
  rw [TriplingInitialInterval38.initial_interval hp hw below (by omega) small1,
    TriplingInitialInterval38.initial_interval hp hw below (by omega) small2]

end CollatzConjecture.TrivialCycleLadder
