import Collatz.Community.Ledger.NonConvergentOddDensity

/-!
A non-convergent orbit is `≡ 3 (mod 4)` infinitely often: the first two steps of every
`odd_density` window are odd (`5·2 ≤ 8e` forces `e = 2`).
-/

namespace CollatzConjecture.NonConvergentModFour


open CollatzConjecture

theorem mod_four {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ shortcutStep^[i] n % 4 = 3 := by
  obtain ⟨i, hi, h⟩ := NonConvergentOddDensity.odd_density hn hbad N
  refine ⟨i, hi, ?_⟩
  have h2 := h 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero, id_eq,
    Function.iterate_one, zero_add] at h2
  generalize shortcutStep^[i] n = a at h2 ⊢
  have ha : ¬Even a := by rw [Nat.not_even_iff]; omega
  unfold shortcutStep at h2
  rw [if_neg ha] at h2
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ a = 4 * q + r := ⟨a / 4, a % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 4).symm⟩
  interval_cases r <;> omega

end CollatzConjecture.NonConvergentModFour
