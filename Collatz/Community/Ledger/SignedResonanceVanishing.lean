import Collatz.Community.Ledger.SignedResonanceNumerator

/-!
# Only the zero sign vector resonates modulo `3^N`

With `A` from `SignedResonanceNumerator`: `|A_ε| ≤ 4^t - 3^t` on `{-1,0,1}^t`, so if
`4^t < 3^N` and `3^N ∣ A_ε` then `ε = 0` on `[0, t)`. This is the arithmetic core of the
mean identity `mean_{m mod 3^N} φ(m)^2 = 2^{-t}` (item (2) of lean-113800ec664b): after
expanding `cos^2 = (1 + cos 2x)/2`, only the frequency `ε = 0` survives the average.
-/

namespace CollatzConjecture.SignedResonanceNumerator


theorem abs_A_le : ∀ (t : ℕ) (ε : ℕ → ℤ), (∀ j < t, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) →
    |A t ε| ≤ 4 ^ t - 3 ^ t := by
  intro t
  induction t with
  | zero => intro ε _; simp [A]
  | succ t ih =>
    intro ε hε
    have h := ih (fun j => ε (j + 1)) (fun j hj => hε (j + 1) (by omega))
    rw [A_succ, pow_succ, pow_succ]
    rw [abs_le] at h ⊢
    rcases hε 0 (by omega) with a | a | a <;> rw [a] <;> constructor <;> linarith [h.1, h.2, pow_pos (show (0 : ℤ) < 4 by norm_num) t]

theorem eq_zero_of_dvd {t N : ℕ} {ε : ℕ → ℤ} (hε : ∀ j < t, ε j = -1 ∨ ε j = 0 ∨ ε j = 1)
    (h4 : 4 ^ t < 3 ^ N) (hd : (3 : ℤ) ^ N ∣ A t ε) : ∀ j < t, ε j = 0 := by
  have h4' : (4 : ℤ) ^ t < 3 ^ N := by exact_mod_cast h4
  have hA : A t ε = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
    linarith [abs_A_le t ε hε, pow_pos (show (0 : ℤ) < 3 by norm_num) t])
  have h0 : A t (fun _ => 0) = 0 := by simp [A]
  exact A_injective t ε (fun _ => 0) hε (fun _ _ => Or.inr (Or.inl rfl)) (hA.trans h0.symm)

end CollatzConjecture.SignedResonanceNumerator
