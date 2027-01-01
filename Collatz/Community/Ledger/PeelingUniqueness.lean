import Mathlib

namespace PeelingUniqueness

open Finset

/-- The exponent of `2` in a factorization with odd cofactor is unique:
this is the `v2` peeling step. -/
theorem odd_exponent_unique {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hab
  · have h2 : (2 : ℕ) ^ b = 2 ^ a * 2 ^ (b - a) := by
      rw [← pow_add]; congr 1; omega
    rw [h2, mul_assoc] at h
    have hu' : u = 2 ^ (b - a) * v :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) a) h
    have heven : Even u := by
      rw [hu']
      exact Even.mul_right ((even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : b - a ≠ 0)))) v
    exact Nat.not_even_iff_odd.mpr hu heven
  · have h2 : (2 : ℕ) ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← pow_add]; congr 1; omega
    rw [h2, mul_assoc] at h
    have hv' : v = 2 ^ (a - b) * u :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) b) h.symm
    have heven : Even v := by
      rw [hv']
      exact Even.mul_right ((even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : a - b ≠ 0)))) u
    exact Nat.not_even_iff_odd.mpr hv heven

/-- Peeling factorization: for strictly decreasing exponents, the sum
`∑ i ≤ m, 3^i * 2^(e i)` is `2^(e m)` times an odd number, so
`e m` is the exact `2`-adic valuation of the sum. -/
theorem sum_eq_pow_mul_odd (m : ℕ) (e : ℕ → ℕ) (he : StrictAnti e) :
    ∃ u : ℕ, Odd u ∧
      (∑ i ∈ range (m + 1), 3 ^ i * 2 ^ (e i)) = 2 ^ (e m) * u := by
  refine ⟨∑ i ∈ range (m + 1), 3 ^ i * 2 ^ (e i - e m), ?_, ?_⟩
  · rw [sum_range_succ]
    have heven : Even (∑ i ∈ range m, 3 ^ i * 2 ^ (e i - e m)) := by
      apply Finset.even_sum
      intro i hi
      have him : i < m := mem_range.mp hi
      have hgt : e m < e i := he him
      exact Even.mul_left ((even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : e i - e m ≠ 0)))) _
    have hodd : Odd (3 ^ m * 2 ^ (e m - e m)) := by
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact Odd.pow (by norm_num)
    exact heven.add_odd hodd
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hle : e m ≤ e i := he.antitone him
    have hpow : (2 : ℕ) ^ (e i) = 2 ^ (e m) * 2 ^ (e i - e m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring

/-- Peeling uniqueness at fixed length: strictly decreasing exponent
sequences of the same length `m + 1` with equal weighted sums agree
everywhere. The last exponent is forced by the odd-factor (`v2`) step,
then peel it and induct. -/
theorem peeling_unique (m : ℕ) (e f : ℕ → ℕ)
    (he : StrictAnti e) (hf : StrictAnti f)
    (hsum : (∑ i ∈ range (m + 1), 3 ^ i * 2 ^ (e i)) =
      ∑ i ∈ range (m + 1), 3 ^ i * 2 ^ (f i)) :
    ∀ i ≤ m, e i = f i := by
  induction m with
  | zero =>
    intro i hi
    interval_cases i
    simp at hsum
    exact hsum
  | succ m ih =>
    obtain ⟨u, hu, hfact_e⟩ := sum_eq_pow_mul_odd (m + 1) e he
    obtain ⟨v, hv, hfact_f⟩ := sum_eq_pow_mul_odd (m + 1) f hf
    have hlast : e (m + 1) = f (m + 1) := by
      apply odd_exponent_unique hu hv
      rw [← hfact_e, ← hfact_f, hsum]
    have hsum' : (∑ i ∈ range (m + 1), 3 ^ i * 2 ^ (e i)) =
        ∑ i ∈ range (m + 1), 3 ^ i * 2 ^ (f i) := by
      have h1 := sum_range_succ (fun i => 3 ^ i * 2 ^ (e i)) (m + 1)
      have h2 := sum_range_succ (fun i => 3 ^ i * 2 ^ (f i)) (m + 1)
      rw [h1, h2, hlast] at hsum
      exact Nat.add_right_cancel hsum
    intro i hi
    have hi' : i < m + 1 + 1 := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi | rfl
    · exact ih hsum' i (by omega)
    · exact hlast

/-- Even/odd pairing identity for rigid words:
`RHS(d) = alpha * 2^(L-1) + 3^oa * (3^d - 1)` satisfies
`RHS(d+1) - RHS(d) = 2 * 3^(oa+d)` over the integers. -/
theorem pairing_difference (alpha : ℤ) (L oa d : ℕ) :
    (alpha * 2 ^ (L - 1) + 3 ^ oa * (3 ^ (d + 1) - 1)) -
      (alpha * 2 ^ (L - 1) + 3 ^ oa * (3 ^ d - 1)) =
    2 * 3 ^ (oa + d) := by
  rw [pow_add, pow_succ]
  ring

/-- Pairing form: the odd-`(d+1)` right-hand side is the even-`d`
right-hand side plus exactly `2 * 3^(oa+d)`, so a rigid hit at
`d + 1` is a hit at `d` shifted by that explicit amount. Any further
even/odd equivalence needs the caller's `v2` side conditions, which
are not assumed here. -/
theorem pairing_succ (alpha : ℤ) (L oa d : ℕ) :
    alpha * 2 ^ (L - 1) + 3 ^ oa * (3 ^ (d + 1) - 1) =
      (alpha * 2 ^ (L - 1) + 3 ^ oa * (3 ^ d - 1)) + 2 * 3 ^ (oa + d) := by
  have h := pairing_difference alpha L oa d
  linarith [h]

end PeelingUniqueness
