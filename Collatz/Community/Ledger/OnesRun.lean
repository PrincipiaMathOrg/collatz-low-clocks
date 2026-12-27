import Collatz.Community.Ledger.ShortcutBasics

/-!
A run of `n` odd shortcut steps multiplies `y + 1` by exactly `(3/2)^n`.
Hence `2^n ∣ y + 1`, the endpoint is at least `3^n - 1`, and after three or more
consecutive odd steps the endpoint cannot be `2`.
This is the deep-case lemma of the dyadic-lift obstruction n-22360c9a4e: an endpoint-2
center cannot follow the 2-adic `-1` cycle word for three or more steps.
-/

namespace CollatzConjecture.OnesRun

open Function

theorem scaled (y n : ℕ) (h : ∀ i < n, Odd (shortcutStep^[i] y)) :
    2^n * (shortcutStep^[n] y + 1) = 3^n * (y + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    have hodd := h n (by omega)
    have h2 : 2 * shortcutStep (shortcutStep^[n] y) = 3 * shortcutStep^[n] y + 1 :=
      two_mul_shortcutStep_of_mod_two_eq_one (Nat.odd_iff.mp hodd)
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    calc 2^n * 2 * (shortcutStep (shortcutStep^[n] y) + 1)
        = 2^n * (2 * shortcutStep (shortcutStep^[n] y) + 2) := by ring
      _ = 2^n * (3 * (shortcutStep^[n] y + 1)) := by rw [h2]; ring
      _ = 2^n * (shortcutStep^[n] y + 1) * 3 := by ring
      _ = 3^n * (y + 1) * 3 := by rw [hn]
      _ = 3^n * 3 * (y + 1) := by ring

theorem ones_run (y n : ℕ) (h : ∀ i < n, Odd (shortcutStep^[i] y)) :
    2^n ∣ y + 1 ∧ shortcutStep^[n] y + 1 = 3^n * ((y + 1) / 2^n) := by
  have e := scaled y n h
  have hd : 2^n ∣ y + 1 := by
    have h3 : 2^n ∣ 3^n * (y + 1) := ⟨_, e.symm⟩
    exact (Nat.Coprime.pow n n (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3
  refine ⟨hd, ?_⟩
  obtain ⟨q, hq⟩ := hd
  rw [hq, Nat.mul_div_cancel_left q (by positivity)]
  rw [hq] at e
  have h4 : 2^n * (shortcutStep^[n] y + 1) = 2^n * (3^n * q) := by rw [e]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h4

theorem ones_run_ge (y n : ℕ) (h : ∀ i < n, Odd (shortcutStep^[i] y)) :
    3^n - 1 ≤ shortcutStep^[n] y := by
  obtain ⟨hd, he⟩ := ones_run y n h
  have hq : 1 ≤ (y + 1) / 2^n := by
    obtain ⟨q, hq⟩ := hd
    rw [hq, Nat.mul_div_cancel_left q (by positivity)]
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · simp [h0] at hq
    · exact h0
  have h5 : 3^n ≤ 3^n * ((y + 1) / 2^n) := Nat.le_mul_of_pos_right _ hq
  rw [← he] at h5
  generalize 3^n = A at *
  omega

theorem ones_run_ne_two (y n : ℕ) (hn : 3 ≤ n) (h : ∀ i < n, Odd (shortcutStep^[i] y)) :
    shortcutStep^[n] y ≠ 2 := by
  have h1 := ones_run_ge y n h
  have h2 : 3^3 ≤ 3^n := Nat.pow_le_pow_right (by norm_num) hn
  generalize 3^n = A at *
  norm_num at h2
  omega

end CollatzConjecture.OnesRun
