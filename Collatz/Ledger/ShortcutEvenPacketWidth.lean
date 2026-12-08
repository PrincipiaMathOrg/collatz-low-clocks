import Collatz.Ledger.ShortcutDirichletTriples

/-! # Width of a balanced shortcut fibre in terms of its even steps -/

namespace CollatzConjecture

open Function

private noncomputable def shortcutEvenOffset (t n : ℕ) : ℝ :=
  (2 : ℝ) ^ t / (3 : ℝ) ^ shortcutOddCount t n * ((shortcutStep^[t] n : ℝ) + 1) -
    ((n : ℝ) + 1)

private theorem shortcutEvenOffset_succ_even (t : ℕ) {n : ℕ} (he : Even n) :
    shortcutEvenOffset (t + 1) n = 2 * shortcutEvenOffset t (shortcutStep n) + 1 := by
  have ht : (n : ℝ) = 2 * (shortcutStep n : ℝ) := by
    exact_mod_cast (show n = 2 * shortcutStep n from by
      rw [shortcutStep, ite_eq_left he]
      have hmod := Nat.even_iff.mp he
      omega)
  simp only [shortcutEvenOffset, iterate_succ_apply, shortcutOddCount, he, ite_eq_left,
    add_zero, pow_succ (2 : ℝ)]
  rw [ht]
  ring

private theorem shortcutEvenOffset_succ_odd (t : ℕ) {n : ℕ} (ho : ¬ Even n) :
    shortcutEvenOffset (t + 1) n = (2 / 3 : ℝ) * shortcutEvenOffset t (shortcutStep n) := by
  have ht : 2 * ((shortcutStep n : ℝ) + 1) = 3 * ((n : ℝ) + 1) := by
    exact_mod_cast (show 2 * (shortcutStep n + 1) = 3 * (n + 1) from by
      rw [shortcutStep, ite_eq_right ho]
      have hmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp ho)
      omega)
  simp only [shortcutEvenOffset, iterate_succ_apply, shortcutOddCount, ho, ite_false,
    pow_succ (2 : ℝ), pow_succ (3 : ℝ)]
  have hmul : (2 : ℝ) ^ t * 2 / ((3 : ℝ) ^ shortcutOddCount t (shortcutStep n) * 3) =
      (2 / 3 : ℝ) * ((2 : ℝ) ^ t / (3 : ℝ) ^ shortcutOddCount t (shortcutStep n)) := by ring
  rw [hmul]
  linarith only [ht]

private theorem shortcutEvenOffset_bounds (t n : ℕ) :
    0 ≤ shortcutEvenOffset t n ∧ shortcutEvenOffset t n ≤ 2 ^ (t - shortcutOddCount t n) - 1 ∧
      (shortcutOddCount t n < t → 0 < shortcutEvenOffset t n) := by
  induction t generalizing n with
  | zero => simp [shortcutEvenOffset, shortcutOddCount]
  | succ t ih =>
    obtain ⟨hl, hu, hp⟩ := ih (shortcutStep n)
    have hk : shortcutOddCount t (shortcutStep n) ≤ t := shortcutOddCount_le t _
    by_cases he : Even n
    · simp only [shortcutEvenOffset_succ_even t he, shortcutOddCount, he, ite_eq_left, add_zero]
      rw [show t + 1 - shortcutOddCount t (shortcutStep n) =
        (t - shortcutOddCount t (shortcutStep n)) + 1 by omega, pow_succ (2 : ℝ)]
      exact ⟨by linarith, by linarith, fun _ => by linarith⟩
    · simp only [shortcutEvenOffset_succ_odd t he, shortcutOddCount, he, ite_false]
      rw [show t + 1 - (shortcutOddCount t (shortcutStep n) + 1) =
        t - shortcutOddCount t (shortcutStep n) by omega]
      exact ⟨by linarith, by linarith, fun hh => by linarith [hp (by omega)]⟩

/-- Any two starts in a balanced fibre with at least one even input are
strictly less than `2^h - 1` apart, where `h` is the number of even inputs. -/
theorem shortcut_balanced_gap_lt_two_pow_even {t u v : ℕ}
    (hhit : shortcutStep^[t] u = shortcutStep^[t] v)
    (hcount : shortcutOddCount t u = shortcutOddCount t v)
    (heven : shortcutOddCount t u < t) :
    |(v : ℝ) - (u : ℝ)| < 2 ^ (t - shortcutOddCount t u) - 1 := by
  have heven' : shortcutOddCount t v < t := hcount ▸ heven
  obtain ⟨_, hu, hup⟩ := shortcutEvenOffset_bounds t u
  obtain ⟨_, hv, hvp⟩ := shortcutEvenOffset_bounds t v
  have hgap : (v : ℝ) - (u : ℝ) = shortcutEvenOffset t u - shortcutEvenOffset t v := by
    unfold shortcutEvenOffset
    rw [hhit, hcount]
    ring
  rw [hcount] at hu ⊢
  rw [hgap, abs_lt]
  constructor <;> linarith only [hu, hv, hup heven, hvp heven']

/-- A balanced fibre with exactly one even input contains a single start. -/
theorem shortcut_eq_of_balanced_hit_one_even {t u v : ℕ}
    (hhit : shortcutStep^[t] u = shortcutStep^[t] v)
    (hcount : shortcutOddCount t u = shortcutOddCount t v)
    (heven : shortcutOddCount t u + 1 = t) : u = v := by
  have hwidth := shortcut_balanced_gap_lt_two_pow_even hhit hcount (by omega)
  rw [show t - shortcutOddCount t u = 1 by omega] at hwidth
  norm_num at hwidth
  rcases lt_trichotomy u v with h | h | h
  · have h' : (u : ℝ) + 1 ≤ v := by exact_mod_cast h
    linarith [(abs_lt.mp hwidth).2]
  · exact h
  · have h' : (v : ℝ) + 1 ≤ u := by exact_mod_cast h
    linarith [(abs_lt.mp hwidth).1]

#print axioms shortcut_balanced_gap_lt_two_pow_even
#print axioms shortcut_eq_of_balanced_hit_one_even

end CollatzConjecture
