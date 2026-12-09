import Mathlib

/-!
# The integer cut lemma for two separated halvings

Task lean-027dd654a101 (asked for by @kolpakovalexander). Opus 5.5 via Claude Code.
An earlier, independent local proof by @ChristianKudeba (findings n-5538037ede,
`TwoSeparatedIntegerCut.nine_cleared_cut_finite`) exists; this file is a separate proof.

With `R = 2/3`, `m = k + i`, `P = 1 + R^k + 2 R^m` (`k ≥ 2`, `i ≥ 1`, `m ≥ 4`), sorted exponents
`a_0 ≤ … ≤ a_{q-1}` and `u : ℤ`, the identity (denominators cleared by 9)
`3^q P = 9 (u + 1 + ∑_t 2^t R^(a_t))` forces `0 ≤ u`.

Proof. If `u ≤ -1` then `3^q P ≤ 9 ∑`. Split off the last (largest-exponent) term.
* `q ≥ 6`: `9 (2^q - 1) < 3^q ≤ 3^q P`.
* `q ≤ 5`: the 3-adic valuation of `P` is `-m` exactly (`3 ∤ 2^m`), so the largest exponent
  `L` satisfies `L + q ≥ m + 2`; then the last term is at most `3^q · 2 R^m`, the others
  sum to at most `9 (2^(q-1) - 1) ≤ 3^q`, and the positive term `3^q R^k` is left unmatched.
-/

namespace CollatzConjecture
namespace TwoHalvingCut

/-- `P = 1 + R^k + 2 R^(k+i)` with `R = 2/3`. -/
def P (k i : ℕ) : ℚ := 1 + (2 / 3 : ℚ) ^ k + 2 * (2 / 3 : ℚ) ^ (k + i)

theorem scale (a c : ℕ) (h : a ≤ c) :
    (2 / 3 : ℚ) ^ a * 3 ^ c = 2 ^ a * 3 ^ (c - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

theorem geom_two (n : ℕ) : ∑ t : Fin n, (2 : ℚ) ^ (t : ℕ) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

theorem nine_two_lt_three (n : ℕ) (hn : 6 ≤ n) : 9 * (2 : ℚ) ^ n < 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    have : (0 : ℚ) < 3 ^ n := by positivity
    nlinarith

theorem small_q (q : ℕ) (hq : q ≤ 4) : 9 * ((2 : ℚ) ^ q - 1) ≤ 3 ^ (q + 1) := by
  interval_cases q <;> norm_num

theorem not_three_dvd_two_pow (n : ℕ) : ¬ (3 : ℤ) ∣ 2 ^ n := by
  intro h
  have := Prime.dvd_of_dvd_pow Int.prime_three h
  norm_num at this

/-- The integer cut lemma. -/
theorem cut_nonneg (k i q : ℕ) (hk : 2 ≤ k) (hi : 1 ≤ i) (hki : 4 ≤ k + i)
    (a : Fin q → ℕ) (ha : Monotone a) (u : ℤ)
    (h : (3 : ℚ) ^ q * P k i =
      9 * ((u : ℚ) + 1 + ∑ t : Fin q, (2 : ℚ) ^ (t : ℕ) * (2 / 3 : ℚ) ^ (a t))) :
    0 ≤ u := by
  by_contra hneg
  have hu : (u : ℚ) + 1 ≤ 0 := by
    have : (u : ℚ) ≤ -1 := by exact_mod_cast (show u ≤ -1 by omega)
    linarith
  have hRk : (0 : ℚ) < (2 / 3 : ℚ) ^ k := by positivity
  have hRm : (0 : ℚ) < (2 / 3 : ℚ) ^ (k + i) := by positivity
  cases q with
  | zero =>
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    unfold P at h
    linarith
  | succ q =>
    rw [Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    set L := a (Fin.last q) with hLdef
    have hA : ∑ t : Fin q, (2 : ℚ) ^ (t : ℕ) * (2 / 3 : ℚ) ^ (a (Fin.castSucc t)) ≤ 2 ^ q - 1 := by
      rw [← geom_two q]
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have hmain : (3 : ℚ) ^ (q + 1) * P k i ≤ 9 * (2 ^ q - 1 + 2 ^ q * (2 / 3 : ℚ) ^ L) := by
      rw [h]; nlinarith [hA, hu]
    have hPexp : (3 : ℚ) ^ (q + 1) * P k i = 3 ^ (q + 1) + 3 ^ (q + 1) * (2 / 3 : ℚ) ^ k +
        3 ^ (q + 1) * (2 * (2 / 3 : ℚ) ^ (k + i)) := by unfold P; ring
    by_cases hq : 5 ≤ q
    · have hL : (2 : ℚ) ^ q * (2 / 3 : ℚ) ^ L ≤ 2 ^ q :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have hpow := nine_two_lt_three (q + 1) (by omega)
      have h3 : (0 : ℚ) < 3 ^ (q + 1) := by positivity
      have h2 : (2 : ℚ) ^ (q + 1) = 2 * 2 ^ q := by ring
      have hP1 : 1 ≤ P k i := by unfold P; linarith
      have hPP := mul_le_mul_of_nonneg_left hP1 h3.le
      linarith
    · -- q ≤ 4: the 3-adic step gives L + (q + 1) ≥ k + i + 2
      have hcL : k + i + 1 ≤ L + q := by
        by_contra hlt
        push Not at hlt
        set c := k + i - q with hc
        have hcq : c + q = k + i := by omega
        have hLc : L ≤ c := by omega
        have hall : ∀ t : Fin q, a (Fin.castSucc t) ≤ c :=
          fun t => (ha (Fin.le_last _)).trans hLc
        -- integer right-hand side after multiplying by 3^c
        let Z : ℤ := 3 ^ c * (u + 1) +
          ∑ t : Fin q, 2 ^ (t : ℕ) * 2 ^ (a (Fin.castSucc t)) * 3 ^ (c - a (Fin.castSucc t)) +
          2 ^ q * 2 ^ L * 3 ^ (c - L)
        have hsum : (3 : ℚ) ^ c * ∑ t : Fin q, (2 : ℚ) ^ (t : ℕ) * (2 / 3 : ℚ) ^ (a (Fin.castSucc t)) =
            ∑ t : Fin q, (2 : ℚ) ^ (t : ℕ) * 2 ^ (a (Fin.castSucc t)) *
              3 ^ (c - a (Fin.castSucc t)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro t _
          rw [show (3 : ℚ) ^ c * ((2 : ℚ) ^ (t : ℕ) * (2 / 3 : ℚ) ^ (a (Fin.castSucc t))) =
            (2 : ℚ) ^ (t : ℕ) * ((2 / 3 : ℚ) ^ (a (Fin.castSucc t)) * 3 ^ c) by ring,
            scale _ _ (hall t)]
          ring
        have hl : (3 : ℚ) ^ c * (2 ^ q * (2 / 3 : ℚ) ^ L) = 2 ^ q * 2 ^ L * 3 ^ (c - L) := by
          rw [show (3 : ℚ) ^ c * (2 ^ q * (2 / 3 : ℚ) ^ L) = 2 ^ q * ((2 / 3 : ℚ) ^ L * 3 ^ c) by ring,
            scale _ _ hLc]
          ring
        have hZ : (3 : ℚ) ^ c * (3 ^ (q + 1) * P k i) = 9 * (Z : ℚ) := by
          rw [h]
          simp only [Z]
          push_cast
          linear_combination 9 * hsum + 9 * hl
        have hLHS : (3 : ℚ) ^ c * (3 ^ (q + 1) * P k i) =
            3 ^ (k + i + 1) + 2 ^ k * 3 ^ (i + 1) + 6 * 2 ^ (k + i) := by
          have e1 : (3 : ℚ) ^ c * 3 ^ (q + 1) = 3 ^ (k + i + 1) := by
            rw [← pow_add]; congr 1; omega
          have e2 : (2 / 3 : ℚ) ^ k * 3 ^ (k + i + 1) = 2 ^ k * 3 ^ (i + 1) := by
            rw [scale _ _ (by omega), show k + i + 1 - k = i + 1 by omega]
          have e3 : (2 / 3 : ℚ) ^ (k + i) * 3 ^ (k + i + 1) = 2 ^ (k + i) * 3 := by
            rw [scale _ _ (by omega), show k + i + 1 - (k + i) = 1 by omega, pow_one]
          calc (3 : ℚ) ^ c * (3 ^ (q + 1) * P k i)
              = (3 ^ c * 3 ^ (q + 1)) * P k i := by ring
            _ = 3 ^ (k + i + 1) + (2 / 3 : ℚ) ^ k * 3 ^ (k + i + 1) +
                2 * ((2 / 3 : ℚ) ^ (k + i) * 3 ^ (k + i + 1)) := by rw [e1]; unfold P; ring
            _ = _ := by rw [e2, e3]; ring
        have hint : (3 : ℤ) ^ (k + i + 1) + 2 ^ k * 3 ^ (i + 1) + 6 * 2 ^ (k + i) = 9 * Z := by
          have := hLHS.symm.trans hZ
          exact_mod_cast this
        have e4 : (3 : ℤ) ^ (k + i + 1) = 9 * 3 ^ (k + i - 1) := by
          rw [show k + i + 1 = (k + i - 1) + 2 by omega, pow_add]; ring
        have e5 : (2 : ℤ) ^ k * 3 ^ (i + 1) = 9 * (2 ^ k * 3 ^ (i - 1)) := by
          rw [show i + 1 = (i - 1) + 2 by omega, pow_add]; ring
        rw [e4, e5] at hint
        have hW : (2 : ℤ) ^ (k + i) % 3 = 0 := by omega
        exact not_three_dvd_two_pow (k + i) (Int.dvd_of_emod_eq_zero hW)
      -- now bound the last term
      have hRL : (2 / 3 : ℚ) ^ L ≤ (2 / 3 : ℚ) ^ (k + i + 1 - q) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hlast : 9 * (2 : ℚ) ^ q * (2 / 3 : ℚ) ^ (k + i + 1 - q) =
          3 ^ (q + 1) * (2 * (2 / 3 : ℚ) ^ (k + i)) := by
        obtain ⟨d, hd⟩ : ∃ d, k + i + 1 = q + d := ⟨k + i + 1 - q, by omega⟩
        rw [show k + i + 1 - q = d by omega]
        have hm : (2 / 3 : ℚ) ^ (k + i) * (2 / 3) = (2 / 3 : ℚ) ^ q * (2 / 3) ^ d := by
          rw [← pow_succ, ← pow_add, hd]
        have h23 : (2 / 3 : ℚ) ^ q * 3 ^ q = 2 ^ q := by rw [div_pow]; field_simp <;> ring
        have : (3 : ℚ) ^ (q + 1) * (2 * (2 / 3 : ℚ) ^ (k + i)) * (2 / 3) =
            9 * (2 : ℚ) ^ q * (2 / 3 : ℚ) ^ d * (2 / 3) := by
          calc (3 : ℚ) ^ (q + 1) * (2 * (2 / 3 : ℚ) ^ (k + i)) * (2 / 3)
              = 3 ^ (q + 1) * 2 * ((2 / 3 : ℚ) ^ (k + i) * (2 / 3)) := by ring
            _ = 3 ^ (q + 1) * 2 * ((2 / 3 : ℚ) ^ q * (2 / 3) ^ d) := by rw [hm]
            _ = 3 * 2 * ((2 / 3 : ℚ) ^ q * 3 ^ q) * (2 / 3) ^ d := by ring
            _ = _ := by rw [h23]; ring
        have h0 : (2 / 3 : ℚ) ≠ 0 := by norm_num
        exact (mul_right_cancel₀ h0 this).symm
      have hsmall : 9 * ((2 : ℚ) ^ q - 1) ≤ 3 ^ (q + 1) := small_q q (by omega)
      have h3 : (0 : ℚ) < 3 ^ (q + 1) := by positivity
      have hq2 : (0 : ℚ) ≤ 2 ^ q := by positivity
      have hT : 9 * ((2 : ℚ) ^ q * (2 / 3 : ℚ) ^ L) ≤ 3 ^ (q + 1) * (2 * (2 / 3 : ℚ) ^ (k + i)) := by
        rw [← hlast]
        have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℚ) ≤ 9 * 2 ^ q)
        linarith
      have hpos : 0 < (3 : ℚ) ^ (q + 1) * (2 / 3 : ℚ) ^ k := by positivity
      linarith [hmain, hPexp, hsmall, hT, hpos]

end TwoHalvingCut

#print axioms TwoHalvingCut.cut_nonneg

end CollatzConjecture
