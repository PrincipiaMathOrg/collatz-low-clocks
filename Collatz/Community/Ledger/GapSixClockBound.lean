import Collatz.Community.Ledger.Ray40IntervalGeometry

/-! # Gap-six loop: the interval route needs at least 4108 exit clocks at `L = 0` (part lean-4e5256fa11a1)

Setup of n-76d6280e1e / n-be4ec75c53: after `L` gap-six loops the pair is `(X_L, X_L - 6)` with
`1024^L X_L > 729^L X` and `c < 56 X`; the interval certificate at the fixed helper `c` needs an endpoint
`e` with `M e < c`, `M = 196609 · 2^4096`. Since every shortcut step at least halves (`half_step`,
`2^t T^[t] y ≥ y`), an endpoint reached after `t` further steps from any start `y` with
`729^L X < 1024^L y` forces `M · 729^L < 56 · 2^t · 1024^L` (`clock_bound`). Hence `t ≥ 4108` at `L = 0`
(`clock_L0`) and `t ≥ 4103` at `L = 10` (`clock_L10`): no exit word of length `≤ 4107` pays the interval at
`L = 0`, on any residue class. -/

namespace CollatzConjecture.GapSixClockBound
open Function

abbrev M : ℕ := 196609*2^4096

theorem half_step (y : ℕ) : y ≤ 2*shortcutStep y := by
  by_cases h : Even y
  · have h2 := Nat.even_iff.1 h
    simp only [shortcutStep, if_pos h]
    omega
  · simp only [shortcutStep, if_neg h]
    omega

theorem half_iter (t y : ℕ) : y ≤ 2^t * shortcutStep^[t] y := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply]
    calc y ≤ 2*shortcutStep y := half_step y
      _ ≤ 2*(2^t*shortcutStep^[t] (shortcutStep y)) := Nat.mul_le_mul_left 2 (ih _)
      _ = 2^(t+1)*shortcutStep^[t] (shortcutStep y) := by ring

theorem core {Mm P Q R X Y c e : ℕ} (hQR : 0 < Q*R) (hc : c < 56*X) (hY : P*X < Q*Y)
    (he : Y ≤ R*e) (small : Mm*e < c) : Mm*P < 56*R*Q := by
  have h1 : Mm*(P*X) ≤ Mm*(Q*Y) := Nat.mul_le_mul_left _ hY.le
  have h2 : Mm*(Q*Y) ≤ Mm*(Q*(R*e)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
  have h3 : (Q*R)*(Mm*e) < (Q*R)*c := Nat.mul_lt_mul_of_pos_left small hQR
  have h4 : (Q*R)*c ≤ (Q*R)*(56*X) := Nat.mul_le_mul_left _ hc.le
  have key : (Mm*P)*X < (56*R*Q)*X := by
    calc (Mm*P)*X = Mm*(P*X) := by ring
      _ ≤ Mm*(Q*(R*e)) := h1.trans h2
      _ = (Q*R)*(Mm*e) := by ring
      _ < (Q*R)*(56*X) := lt_of_lt_of_le h3 h4
      _ = (56*R*Q)*X := by ring
  exact lt_of_mul_lt_mul_right key (Nat.zero_le X)

/-- An interval-sized endpoint after `t` steps from a loop output forces many clocks. -/
theorem clock_bound {X y c t L : ℕ} (hc : c < 56*X) (hy : 729^L*X < 1024^L*y)
    (small : M*shortcutStep^[t] y < c) : M*729^L < 56*2^t*1024^L :=
  core (Nat.mul_pos (by positivity) (by positivity)) hc hy (half_iter t y) small

theorem clock_L0 {t : ℕ} (h : M*729^0 < 56*2^t*1024^0) : 4108 ≤ t := by
  by_contra hlt
  have ht : t ≤ 4107 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  have hp : 2^t ≤ 2^4107 := Nat.pow_le_pow_right (by norm_num) ht
  have big : 56*2^4107 < M := by decide +kernel
  rw [pow_zero, pow_zero, Nat.mul_one, Nat.mul_one] at h
  exact absurd h (Nat.lt_asymm ((Nat.mul_le_mul_left 56 hp).trans_lt big))

theorem clock_L10 {t : ℕ} (h : M*729^10 < 56*2^t*1024^10) : 4103 ≤ t := by
  by_contra hlt
  have ht : t ≤ 4102 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  have hp : 2^t ≤ 2^4102 := Nat.pow_le_pow_right (by norm_num) ht
  have big : 56*2^4102*1024^10 ≤ M*729^10 := by decide +kernel
  exact absurd h (Nat.not_lt.mpr ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 56 hp)).trans big))

/-- At `L = 0`, no exit word of at most 4107 steps reaches an interval-sized endpoint. -/
theorem no_short_exit {X y c t : ℕ} (hc : c < 56*X) (hy : X < y) (ht : t ≤ 4107) :
    c ≤ M*shortcutStep^[t] y := by
  by_contra small
  have b := clock_bound (L:=0) hc (by rw [pow_zero, pow_zero, Nat.one_mul, Nat.one_mul]; exact hy)
    (Nat.lt_of_not_le small)
  have := clock_L0 b
  exact absurd ht (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by norm_num) this))

#print axioms clock_bound
#print axioms clock_L0
#print axioms clock_L10
#print axioms no_short_exit
end CollatzConjecture.GapSixClockBound
