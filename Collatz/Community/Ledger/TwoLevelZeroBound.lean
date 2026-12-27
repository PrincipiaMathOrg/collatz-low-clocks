import Mathlib

/-!
# Two-level cycles: a zero of `E` after `L` ordinary ranks forces `3^L ∣ D` (part 29, §2)

Along `L` consecutive ordinary travel steps `k = 0, …, L-1` (none starting at a cut) of the rank
vectors of @alfredrossi's part 29 (n-87a4d9ef0f, checked in n-6e854c492b):
`2^(b k) E (k+1) = 3 E k + (F k - 2 F (k+1) + F (k+2))` and
`2^(b k) D (k+1) = 3 D k + (F (k+1) - F k)`, with every `F k ∈ {1,2}`.
If `E L = 0` then all of `E 0, …, E L` vanish, `F` is constant on `0, …, L+1`, the `D` recurrence has
zero forcing, and `3^L ∣ D L` (`dvd_of_zero`). With `D L ≠ 0` and `|D L| < 3^L` (the note's
`3^L > 4Z ≥ |D|`) this is impossible (`no_zero_after_clean`): `E` has at most `2L` zeros per lap.
-/

namespace CollatzConjecture.TwoLevelZeroBound

theorem pow3_dvd {d : ℕ → ℤ} {b : ℕ → ℕ} {L : ℕ}
    (h : ∀ k < L, 2 ^ (b k) * d (k + 1) = 3 * d k) : ∀ m ≤ L, (3 : ℤ) ^ m ∣ d m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := pow3_dvd h m (by omega)
    have hk := h m (by omega)
    have h1 : (3 : ℤ) ^ (m + 1) ∣ 2 ^ (b m) * d (m + 1) := by
      rw [hk, pow_succ, mul_comm (3 ^ m) 3]
      exact mul_dvd_mul_left 3 ih
    have hc : IsCoprime ((3 : ℤ) ^ (m + 1)) (2 ^ (b m)) :=
      IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
    exact hc.dvd_of_dvd_mul_left h1

theorem dvd_of_zero {E D F : ℕ → ℤ} {b : ℕ → ℕ} {L : ℕ}
    (hF : ∀ k, k ≤ L + 1 → F k = 1 ∨ F k = 2)
    (hE : ∀ k < L, 2 ^ (b k) * E (k + 1) = 3 * E k + (F k - 2 * F (k + 1) + F (k + 2)))
    (hD : ∀ k < L, 2 ^ (b k) * D (k + 1) = 3 * D k + (F (k + 1) - F k))
    (h0 : E L = 0) : (3 : ℤ) ^ L ∣ D L := by
  have back : ∀ j, j ≤ L → E (L - j) = 0 ∧
      (0 < j → F (L - j) = F (L - j + 1) ∧ F (L - j + 1) = F (L - j + 2)) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨h0, fun h => absurd h (lt_irrefl 0)⟩
    | succ j ih =>
      intro hj
      have hz := (ih (by omega)).1
      have hk := hE (L - (j + 1)) (by omega)
      rw [show L - (j + 1) + 1 = L - j by omega, hz, mul_zero] at hk
      have a := hF (L - (j + 1)) (by omega)
      have c := hF (L - (j + 1) + 1) (by omega)
      have d := hF (L - (j + 1) + 2) (by omega)
      rw [show L - (j + 1) + 1 = L - j by omega] at c ⊢
      rw [show L - (j + 1) + 2 = L - j + 1 by omega] at d hk ⊢
      refine ⟨?_, fun _ => ?_⟩ <;> omega
  refine pow3_dvd (b := b) (L := L) ?_ L le_rfl
  intro k hk
  have := (back (L - k) (by omega)).2 (by omega)
  rw [show L - (L - k) = k by omega] at this
  rw [hD k hk, this.1]
  ring

theorem no_zero_after_clean {E D F : ℕ → ℤ} {b : ℕ → ℕ} {L : ℕ}
    (hF : ∀ k, k ≤ L + 1 → F k = 1 ∨ F k = 2)
    (hE : ∀ k < L, 2 ^ (b k) * E (k + 1) = 3 * E k + (F k - 2 * F (k + 1) + F (k + 2)))
    (hD : ∀ k < L, 2 ^ (b k) * D (k + 1) = 3 * D k + (F (k + 1) - F k))
    (hne : D L ≠ 0) (hsmall : |D L| < 3 ^ L) : E L ≠ 0 := fun h0 =>
  hne (Int.eq_zero_of_abs_lt_dvd (dvd_of_zero hF hE hD h0) hsmall)

end CollatzConjecture.TwoLevelZeroBound
