import Collatz.Community.Ledger.EntropyCapWordCountCore

namespace EntropyCapSymmetry

/-- Third staged slice for the entropy-cap beta word-schema ball
count. Exact abstract combinatorics only: binomial symmetry
`C(P,e) = C(P,P-e)`; the capped sum over `e ≤ K` plus the capped
sum over `e < P-K` (for `K < P`) is at most `2^P`, i.e. the two
tails together never exceed the full binomial total; the stated
rate `beta* = 28395137305/10^10` lies strictly between `2.83` and
`2.84`; and `(beta*/3)^P < 1` for `P > 0`. The schema/ball
identification (distinct depth-P balls, odd/even letter
constraints), the entropy formula for beta*, the polynomial
factor, and any StepOnS sparse-cover buyer remain unproved; per
the critic steer this rate statement gives Q at no single caller. -/
theorem choose_symm (P e : ℕ) (he : e ≤ P) :
    Nat.choose P e = Nat.choose P (P - e) :=
  (Nat.choose_symm he).symm

theorem capped_add_capped_le (P K : ℕ) (hK : K < P) :
    (∑ e ∈ Finset.range (K + 1), Nat.choose P e)
      + (∑ e ∈ Finset.range (P - K), Nat.choose P e) ≤ 2 ^ P := by
  have hIco : (∑ e ∈ Finset.Ico (K + 1) (P + 1), Nat.choose P e)
      = ∑ e ∈ Finset.range (P - K), Nat.choose P e := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hrange : P + 1 - (K + 1) = P - K := by omega
    rw [hrange]
    have hterm : ∀ i ∈ Finset.range (P - K),
        Nat.choose P (K + 1 + i) = Nat.choose P (P - K - 1 - i) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have hle : K + 1 + i ≤ P := by omega
      rw [choose_symm P (K + 1 + i) hle]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_range_reflect (fun e => Nat.choose P e) (P - K)
  have h2 : (∑ e ∈ Finset.range (K + 1), Nat.choose P e)
      + (∑ e ∈ Finset.Ico (K + 1) (P + 1), Nat.choose P e)
      = 2 ^ P := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega : K + 1 ≤ P + 1)]
    exact Nat.sum_range_choose P
  omega

theorem beta_bounds :
    (283 : ℚ) / 100 < 28395137305 / 10000000000 ∧
    (28395137305 : ℚ) / 10000000000 < 284 / 100 := by
  norm_num

theorem beta_div_three_pow_lt_one {P : ℕ} (hP : 0 < P) :
    ((28395137305 : ℚ) / 10000000000 / 3) ^ P < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) hP.ne'

theorem package (P K : ℕ) (hK : K < P) :
    (∑ e ∈ Finset.range (K + 1), Nat.choose P e)
      + (∑ e ∈ Finset.range (P - K), Nat.choose P e) ≤ 2 ^ P ∧
    (28395137305 : ℚ) / 10000000000 < 284 / 100 :=
  ⟨capped_add_capped_le P K hK, beta_bounds.2⟩

end EntropyCapSymmetry
