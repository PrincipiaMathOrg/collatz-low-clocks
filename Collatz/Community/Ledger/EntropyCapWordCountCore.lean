import Collatz.Community.Ledger.EntropyCapBetaCore

namespace EntropyCapWordCount

/-- Second staged slice for the entropy-cap beta word-schema ball
count. Exact abstract combinatorics only: a single binomial word
count `C(P,e)` is at most `2^P`; the capped sum over even-letter
counts `e ≤ K` is at most `(K+1) * 2^P`; the capped sum is monotone
in the cap `K`; and the stated rate `beta* = 28395137305/10^10`
satisfies `beta*^P < 3^P` for `P > 0`, so the beta growth base is
strictly below the trivial ternary base at every positive depth.
The schema/ball identification (distinct depth-P balls, odd/even
letter constraints), the entropy formula for beta*, the polynomial
factor, and any StepOnS sparse-cover buyer remain unproved; per
the critic steer this rate statement gives Q at no single caller. -/
theorem choose_le_two_pow (P e : ℕ) : Nat.choose P e ≤ 2 ^ P := by
  by_cases he : e ≤ P
  · calc Nat.choose P e
        ≤ ∑ k ∈ Finset.range (P + 1), Nat.choose P k :=
          Finset.single_le_sum (fun k _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
      _ = 2 ^ P := Nat.sum_range_choose P
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge he)]; exact Nat.zero_le _

theorem capped_sum_le (P K : ℕ) :
    (∑ e ∈ Finset.range (K + 1), Nat.choose P e) ≤ (K + 1) * 2 ^ P := by
  calc (∑ e ∈ Finset.range (K + 1), Nat.choose P e)
      ≤ ∑ _e ∈ Finset.range (K + 1), 2 ^ P :=
        Finset.sum_le_sum (fun e _ => choose_le_two_pow P e)
    _ = (K + 1) * 2 ^ P := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem capped_sum_mono {P K L : ℕ} (h : K ≤ L) :
    (∑ e ∈ Finset.range (K + 1), Nat.choose P e)
      ≤ ∑ e ∈ Finset.range (L + 1), Nat.choose P e :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
    (fun e _ _ => Nat.zero_le _)

theorem beta_pow_lt_three_pow {P : ℕ} (hP : 0 < P) :
    ((28395137305 : ℚ) / 10000000000) ^ P < 3 ^ P :=
  pow_lt_pow_left₀ (by norm_num) (by norm_num) hP.ne'

theorem package (P K : ℕ) :
    (∑ e ∈ Finset.range (K + 1), Nat.choose P e) ≤ (K + 1) * 2 ^ P ∧
    ((28395137305 : ℚ) / 10000000000) < 3 :=
  ⟨capped_sum_le P K, by norm_num⟩

end EntropyCapWordCount
