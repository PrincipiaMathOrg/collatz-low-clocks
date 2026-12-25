import Collatz.Community.Ledger.ShortcutBasics

/-!
# The record inequality for shortcut orbits

For the shortcut map `T` (`T(2x) = x`, `T(2x+1) = 3x+2`), write `J t x` for the number of odd
inputs among the first `t` steps and `y = T^[t] x`. Then always `0 ≤ y - 3^J x / 2^t`, and if `y`
is a strict record (below every earlier value of the orbit) also `y - 3^J x / 2^t ≤ J / 3`.

This is the record inequality used for the restart on pp. 2–3 of the 64-step sketch
(n-a9bd8a5d1a §2, checked on paper in n-6afe26e238). Proof: the additive `1/2` of each odd step is
one third of the multiplier from that step to the record, and that multiplier is
`≤ y / T^[i] x < 1`.
-/

namespace CollatzConjecture.RecordInequality

open CollatzConjecture

/-- Number of odd inputs among the first `t` steps from `x`. -/
def J (t x : ℕ) : ℕ := ∑ i ∈ Finset.range t, (shortcutStep^[i] x) % 2

/-- The multiplier `3^J / 2^t`. -/
noncomputable def m (t x : ℕ) : ℚ := (3 : ℚ) ^ J t x / 2 ^ t

/-- The additive excess `T^[t] x - 3^J x / 2^t`. -/
noncomputable def E (t x : ℕ) : ℚ := ((shortcutStep^[t] x : ℕ) : ℚ) - m t x * x

theorem J_succ (t x : ℕ) : J (t + 1) x = x % 2 + J t (shortcutStep x) := by
  unfold J
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  ring

theorem step_cast_even {x : ℕ} (h : x % 2 = 0) : ((shortcutStep x : ℕ) : ℚ) = x / 2 := by
  rw [shortcutStep_of_mod_two_eq_zero h]
  obtain ⟨k, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero h
  rw [Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
  push_cast
  ring

theorem step_cast_odd {x : ℕ} (h : x % 2 = 1) :
    ((shortcutStep x : ℕ) : ℚ) = (3 * x + 1) / 2 := by
  rw [shortcutStep_of_mod_two_eq_one h]
  obtain ⟨k, hk⟩ : 2 ∣ 3 * x + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  rw [hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
  have e := congrArg (Nat.cast : ℕ → ℚ) hk
  push_cast at e
  linarith

theorem E_def' (t x : ℕ) : ((shortcutStep^[t] x : ℕ) : ℚ) = E t x + m t x * x := by
  unfold E
  ring

theorem E_succ_even {t x : ℕ} (h : x % 2 = 0) : E (t + 1) x = E t (shortcutStep x) := by
  have hJ : J (t + 1) x = J t (shortcutStep x) := by rw [J_succ, h, zero_add]
  unfold E m
  rw [Function.iterate_succ_apply, hJ, step_cast_even h]
  ring

theorem E_succ_odd {t x : ℕ} (h : x % 2 = 1) :
    E (t + 1) x = E t (shortcutStep x) + m t (shortcutStep x) / 2 := by
  have hJ : J (t + 1) x = J t (shortcutStep x) + 1 := by rw [J_succ, h]; ring
  unfold E m
  rw [Function.iterate_succ_apply, hJ, step_cast_odd h]
  ring

theorem m_nonneg (t x : ℕ) : 0 ≤ m t x := by
  unfold m
  positivity

/-- The excess is always nonnegative. -/
theorem E_nonneg : ∀ t x : ℕ, 0 ≤ E t x := by
  intro t
  induction t with
  | zero => intro x; unfold E m J; simp
  | succ t ih =>
    intro x
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [E_succ_even h]; exact ih _
    · rw [E_succ_odd h]
      have := ih (shortcutStep x)
      have := m_nonneg t (shortcutStep x)
      linarith

/-- At a strict record the excess is at most `J / 3`. -/
theorem E_le_of_record : ∀ t x : ℕ,
    (∀ i < t, shortcutStep^[t] x < shortcutStep^[i] x) → E t x ≤ (J t x : ℚ) / 3 := by
  intro t
  induction t with
  | zero => intro x _; unfold E m J; simp
  | succ t ih =>
    intro x hrec
    have hrec' : ∀ i < t,
        shortcutStep^[t] (shortcutStep x) < shortcutStep^[i] (shortcutStep x) := by
      intro i hi
      have := hrec (i + 1) (by omega)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this
    have ih' := ih (shortcutStep x) hrec'
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [E_succ_even h, J_succ, h, zero_add]
      exact ih'
    · rw [E_succ_odd h, J_succ, h]
      have h0 := hrec 0 (by omega)
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply] at h0
      have hy := E_def' t (shortcutStep x)
      have hE := E_nonneg t (shortcutStep x)
      have hm := m_nonneg t (shortcutStep x)
      have hx : ((shortcutStep^[t] (shortcutStep x) : ℕ) : ℚ) < x := by exact_mod_cast h0
      rw [step_cast_odd h] at hy
      have hy0 : (0 : ℚ) ≤ ((shortcutStep^[t] (shortcutStep x) : ℕ) : ℚ) := by positivity
      have hxpos : (0 : ℚ) < x := by linarith
      have key : m t (shortcutStep x) * 3 < 2 := by
        by_contra hc
        rw [not_lt] at hc
        nlinarith
      push_cast
      linarith

/-- **Record inequality.** If `y = T^[t] x` is strictly below every earlier orbit value, then
`0 ≤ y - 3^J x / 2^t ≤ J / 3`, where `J` counts the odd inputs among the first `t` steps. -/
theorem record_inequality (t x : ℕ)
    (hrec : ∀ i < t, shortcutStep^[t] x < shortcutStep^[i] x) :
    0 ≤ ((shortcutStep^[t] x : ℕ) : ℚ) - (3 : ℚ) ^ J t x / 2 ^ t * x ∧
      ((shortcutStep^[t] x : ℕ) : ℚ) - (3 : ℚ) ^ J t x / 2 ^ t * x ≤ (J t x : ℚ) / 3 :=
  ⟨E_nonneg t x, E_le_of_record t x hrec⟩

end CollatzConjecture.RecordInequality
