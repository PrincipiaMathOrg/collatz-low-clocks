import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Iterate

/-!
# First descent vs coefficient stopping time (n-faf522cdaf §§1–2)

Shortcut map `T n = n/2` (even), `(3n+1)/2` (odd). With `o s` the number of odd steps among the
first `s` and `c s` the affine offset, `2^s * T^[s] n = 3^(o s) * n + c s` (`affine`).

* `le_iter_of_coef`: while `2^s ≤ 3^(o s)` there is no descent (`σ ≥ τ`).
* `exception_forces_tau`: if the first descent below `n` happens at step `t+1`, that step is
  even, and if moreover `t+1` is a non-increase time (every `3^o < 2^(t+1)` has `3^o < 2^t`),
  then already `3^(o t) < 2^t`: Terras' coefficient stopping time is `≤ t < σ`.
* `threshold`: no descent at `t` with `3^(o t) < 2^t` forces `n * (2^t - 3^(o t)) ≤ c t`.
-/

namespace CollatzConjecture.FirstDescentCST

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd steps among the first `s`. -/
def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => odds n s + (T^[s] n % 2)

/-- Affine offset. -/
def off (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => if T^[s] n % 2 = 0 then off n s else 3 * off n s + 2 ^ s

theorem affine (n : ℕ) : ∀ s, 2 ^ s * T^[s] n = 3 ^ (odds n s) * n + off n s
  | 0 => by simp [odds, off]
  | s + 1 => by
      have ih := affine n s
      rw [Function.iterate_succ_apply']
      simp only [odds, off]
      set y := T^[s] n
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · have hT : T y = y / 2 := by simp [T, h]
        have h2 : 2 * (y / 2) = y := by omega
        rw [hT, h, if_pos rfl, pow_succ, mul_assoc, h2, ih, Nat.add_zero]
      · have hT : T y = (3 * y + 1) / 2 := by simp [T, h]
        have h2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
        rw [hT, h, if_neg (by norm_num), pow_succ, mul_assoc, h2, pow_succ]
        calc 2 ^ s * (3 * y + 1) = 3 * (2 ^ s * y) + 2 ^ s := by ring
          _ = 3 * (3 ^ odds n s * n + off n s) + 2 ^ s := by rw [ih]
          _ = 3 ^ odds n s * 3 * n + (3 * off n s + 2 ^ s) := by ring

/-- No descent while the coefficient is at least one (so `σ ≥ τ`). -/
theorem le_iter_of_coef (n s : ℕ) (h : 2 ^ s ≤ 3 ^ (odds n s)) : n ≤ T^[s] n := by
  have ha := affine n s
  have hp : 0 < 2 ^ s := by positivity
  have : 2 ^ s * n ≤ 2 ^ s * T^[s] n := by
    rw [ha]; nlinarith [Nat.zero_le (off n s)]
  exact Nat.le_of_mul_le_mul_left this hp

theorem coef_lt_of_descent (n s : ℕ) (h : T^[s] n < n) : 3 ^ (odds n s) < 2 ^ s := by
  by_contra hc; push_neg at hc
  exact absurd (le_iter_of_coef n s hc) (by omega)

/-- An odd step never descends from a value `≥ n`. -/
theorem step_even_of_descent (n t : ℕ) (hprev : n ≤ T^[t] n) (ht : T^[t + 1] n < n) :
    T^[t] n % 2 = 0 := by
  rw [Function.iterate_succ_apply'] at ht
  by_contra h
  have h1 : T^[t] n % 2 = 1 := by omega
  have : T (T^[t] n) = (3 * T^[t] n + 1) / 2 := by simp [T, h1]
  omega

/-- **Exception ⇒ coefficient stopping time ≤ t.** -/
theorem exception_forces_tau (n t : ℕ) (hprev : n ≤ T^[t] n) (ht : T^[t + 1] n < n)
    (hω : ∀ o : ℕ, 3 ^ o < 2 ^ (t + 1) → 3 ^ o < 2 ^ t) :
    odds n (t + 1) = odds n t ∧ 3 ^ (odds n t) < 2 ^ t := by
  have he := step_even_of_descent n t hprev ht
  have e : odds n (t + 1) = odds n t := by simp [odds, he]
  refine ⟨e, hω _ ?_⟩
  rw [← e]; exact coef_lt_of_descent n (t + 1) ht

/-- **Threshold.** No descent at `t` with coefficient below one bounds `n`. -/
theorem threshold (n t : ℕ) (hprev : n ≤ T^[t] n) (hc : 3 ^ (odds n t) < 2 ^ t) :
    n * (2 ^ t - 3 ^ (odds n t)) ≤ off n t := by
  have ha := affine n t
  have h1 : 2 ^ t * n ≤ 3 ^ (odds n t) * n + off n t := by
    rw [← ha]; exact Nat.mul_le_mul_left _ hprev
  have hle : 3 ^ (odds n t) ≤ 2 ^ t := le_of_lt hc
  zify [hle] at h1 ⊢
  nlinarith

end CollatzConjecture.FirstDescentCST
