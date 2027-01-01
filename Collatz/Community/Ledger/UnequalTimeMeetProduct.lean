import Mathlib

/-!
# Unequal-time meets: the product identity behind the Dip Lemma

Shortcut map `T(2x) = x`, `T(2x+1) = 3x+2` on `ℕ`. Along an orbit segment of length `p`
with `a` odd steps,

  `3^a · n · Π_{odd steps x} (1 + 1/(3x)) = 2^p · T^p n`   (in `ℚ`).

So a meet `T^p n = T^q n'` gives
`3^a · n · 2^q · Π = 3^{a'} · n' · 2^p · Π'`, and if every odd value on both segments is
`≥ M > 0`, each product lies in `[1, (1 + 1/(3M))^{#odd}]`. This is the integer content of
the Dip Lemma (notes/swarm/phase-barrier.md §2): taking logarithms gives
`|ln(3^a n 2^q) − ln(3^{a'} n' 2^p)| ≤ max(a,a')/(3M)`.
-/

namespace CollatzConjecture.Ceiling.UnequalTimeMeetProduct

open Finset

/-- The shortcut map. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Number of odd steps among the first `p` steps of the orbit of `n`. -/
def oddCount (n p : ℕ) : ℕ :=
  ∑ i ∈ range p, if T^[i] n % 2 = 1 then 1 else 0

/-- The product of `(1 + 1/(3x))` over the odd values `x` among the first `p` orbit values. -/
def gain (n p : ℕ) : ℚ :=
  ∏ i ∈ range p, if T^[i] n % 2 = 1 then 1 + 1 / (3 * ((T^[i] n : ℕ) : ℚ)) else 1

lemma T_odd_cast {y : ℕ} (h : y % 2 = 1) : (2 : ℚ) * (T y : ℚ) = 3 * y + 1 := by
  have hT : 2 * T y = 3 * y + 1 := by
    simp only [T, show ¬ y % 2 = 0 by omega, ite_false]; omega
  exact_mod_cast hT

lemma T_even_cast {y : ℕ} (h : y % 2 = 0) : (2 : ℚ) * (T y : ℚ) = y := by
  have hT : 2 * T y = y := by simp only [T, h, ite_true]; omega
  exact_mod_cast hT

/-- **Orbit identity.** `3^a · n · Π(1 + 1/(3x)) = 2^p · T^p n`. -/
theorem orbit_identity (n p : ℕ) :
    (3 : ℚ) ^ oddCount n p * n * gain n p = 2 ^ p * (T^[p] n : ℚ) := by
  induction p with
  | zero => simp [oddCount, gain]
  | succ p ih =>
    simp only [oddCount, gain, sum_range_succ, prod_range_succ] at ih ⊢
    rw [Function.iterate_succ_apply']
    set y := T^[p] n with hy
    by_cases h : y % 2 = 1
    · have hy0 : (y : ℚ) ≠ 0 := by
        have : y ≠ 0 := by omega
        exact_mod_cast this
      simp only [h, ite_true, pow_succ]
      have h2 := T_odd_cast h
      have key : ∀ A N G : ℚ, A * N * G = 2 ^ p * y →
          A * 3 * N * (G * (1 + 1 / (3 * (y : ℚ)))) = 2 ^ p * 2 * (T y : ℚ) := by
        intro A N G hA
        have hk : (y : ℚ) * (1 / (3 * y)) = 1 / 3 := by field_simp
        calc A * 3 * N * (G * (1 + 1 / (3 * (y : ℚ))))
            = 3 * (A * N * G) * (1 + 1 / (3 * (y : ℚ))) := by ring
          _ = 2 ^ p * (3 * y + 3 * ((y : ℚ) * (1 / (3 * y)))) := by rw [hA]; ring
          _ = 2 ^ p * 2 * (T y : ℚ) := by rw [hk, mul_assoc, h2]; ring
      exact key _ _ _ ih
    · have h0 : y % 2 = 0 := by omega
      simp only [h, ite_false, add_zero, mul_one, pow_succ]
      rw [ih, ← T_even_cast h0]; ring

lemma gain_ge_one (n p : ℕ) : 1 ≤ gain n p := by
  induction p with
  | zero => simp [gain]
  | succ p ih =>
    simp only [gain, prod_range_succ] at ih ⊢
    apply one_le_mul_of_one_le_of_one_le ih
    split_ifs
    · have : (0 : ℚ) ≤ 1 / (3 * ((T^[p] n : ℕ) : ℚ)) := by positivity
      linarith
    · exact le_refl _

lemma gain_pos (n p : ℕ) : 0 < gain n p := lt_of_lt_of_le one_pos (gain_ge_one n p)

/-- If every odd value on the segment is `≥ M > 0`, then `gain ≤ (1 + 1/(3M))^a`. -/
theorem gain_le {n p M : ℕ} (hM : 0 < M)
    (hodd : ∀ i < p, T^[i] n % 2 = 1 → M ≤ T^[i] n) :
    gain n p ≤ (1 + 1 / (3 * (M : ℚ))) ^ oddCount n p := by
  induction p with
  | zero => simp [gain, oddCount]
  | succ p ih =>
    have ih' := ih (fun i hi => hodd i (by omega))
    simp only [gain, oddCount, sum_range_succ, prod_range_succ, pow_add] at ih' ⊢
    have hP : 0 ≤ ∏ i ∈ range p,
        (if T^[i] n % 2 = 1 then 1 + 1 / (3 * ((T^[i] n : ℕ) : ℚ)) else (1 : ℚ)) :=
      le_trans zero_le_one (gain_ge_one n p)
    by_cases h : T^[p] n % 2 = 1
    · simp only [h, ite_true, pow_one]
      have hMx : (M : ℚ) ≤ (T^[p] n : ℕ) := by exact_mod_cast hodd p (by omega) h
      have hMpos : (0 : ℚ) < M := by exact_mod_cast hM
      have hf : 1 + 1 / (3 * ((T^[p] n : ℕ) : ℚ)) ≤ 1 + 1 / (3 * (M : ℚ)) := by
        have : 1 / (3 * ((T^[p] n : ℕ) : ℚ)) ≤ 1 / (3 * (M : ℚ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      exact mul_le_mul ih' hf (by positivity) (by positivity)
    · simp only [h, ite_false, pow_zero, mul_one]; exact ih'

/-- **Meet identity.** If `T^p n = T^q n'`, then
`3^a · n · 2^q · Π = 3^{a'} · n' · 2^p · Π'`. -/
theorem meet_identity {n n' p q : ℕ} (hmeet : T^[p] n = T^[q] n') :
    (3 : ℚ) ^ oddCount n p * n * 2 ^ q * gain n p =
      (3 : ℚ) ^ oddCount n' q * n' * 2 ^ p * gain n' q := by
  have h1 := orbit_identity n p
  have h2 := orbit_identity n' q
  calc (3 : ℚ) ^ oddCount n p * n * 2 ^ q * gain n p
      = 2 ^ q * ((3 : ℚ) ^ oddCount n p * n * gain n p) := by ring
    _ = 2 ^ q * (2 ^ p * (T^[p] n : ℚ)) := by rw [h1]
    _ = 2 ^ p * (2 ^ q * (T^[q] n' : ℚ)) := by rw [hmeet]; ring
    _ = 2 ^ p * ((3 : ℚ) ^ oddCount n' q * n' * gain n' q) := by rw [h2]
    _ = (3 : ℚ) ^ oddCount n' q * n' * 2 ^ p * gain n' q := by ring

/-- **Dip corollary (ℚ form).** At a meet `T^p n = T^q n'` (with `n' > 0`) where every odd
value on both segments is `≥ M > 0`, the ratio
`R = (3^a · n · 2^q) / (3^{a'} · n' · 2^p)` lies in `[(1 + 1/(3M))^{-a}, (1 + 1/(3M))^{a'}]`. -/
theorem meet_ratio_bounds {n n' p q M : ℕ} (hn' : 0 < n') (hM : 0 < M)
    (hmeet : T^[p] n = T^[q] n')
    (hodd : ∀ i < p, T^[i] n % 2 = 1 → M ≤ T^[i] n)
    (hodd' : ∀ i < q, T^[i] n' % 2 = 1 → M ≤ T^[i] n') :
    1 / (1 + 1 / (3 * (M : ℚ))) ^ oddCount n p ≤
        (3 : ℚ) ^ oddCount n p * n * 2 ^ q / ((3 : ℚ) ^ oddCount n' q * n' * 2 ^ p) ∧
      (3 : ℚ) ^ oddCount n p * n * 2 ^ q / ((3 : ℚ) ^ oddCount n' q * n' * 2 ^ p) ≤
        (1 + 1 / (3 * (M : ℚ))) ^ oddCount n' q := by
  have hid := meet_identity hmeet
  have hD : (0 : ℚ) < (3 : ℚ) ^ oddCount n' q * n' * 2 ^ p := by
    have : (0 : ℚ) < n' := by exact_mod_cast hn'
    positivity
  have hG := gain_pos n p
  have hR : (3 : ℚ) ^ oddCount n p * n * 2 ^ q / ((3 : ℚ) ^ oddCount n' q * n' * 2 ^ p) =
      gain n' q / gain n p := by
    rw [div_eq_div_iff hD.ne' hG.ne']; linarith [hid]
  rw [hR]
  have hu := gain_le hM hodd
  have hu' := gain_le hM hodd'
  have hl := gain_ge_one n p
  have hl' := gain_ge_one n' q
  have hc : (0 : ℚ) < (1 + 1 / (3 * (M : ℚ))) ^ oddCount n p := by positivity
  constructor
  · rw [div_le_div_iff₀ hc hG]; nlinarith
  · rw [div_le_iff₀ hG]; nlinarith

/-- **Dip corollary (integer form).** Same hypotheses; with `c = 3M`:
`3^a · n · 2^q · c^{a'} ≤ 3^{a'} · n' · 2^p · (c+1)^{a'}` and
`3^{a'} · n' · 2^p · c^a ≤ 3^a · n · 2^q · (c+1)^a`. -/
theorem meet_bounds_nat {n n' p q M : ℕ} (hM : 0 < M)
    (hmeet : T^[p] n = T^[q] n')
    (hodd : ∀ i < p, T^[i] n % 2 = 1 → M ≤ T^[i] n)
    (hodd' : ∀ i < q, T^[i] n' % 2 = 1 → M ≤ T^[i] n') :
    3 ^ oddCount n p * n * 2 ^ q * (3 * M) ^ oddCount n' q ≤
        3 ^ oddCount n' q * n' * 2 ^ p * (3 * M + 1) ^ oddCount n' q ∧
      3 ^ oddCount n' q * n' * 2 ^ p * (3 * M) ^ oddCount n p ≤
        3 ^ oddCount n p * n * 2 ^ q * (3 * M + 1) ^ oddCount n p := by
  have hid := meet_identity hmeet
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hfac : (1 + 1 / (3 * (M : ℚ))) = (3 * M + 1) / (3 * M) := by field_simp
  have key : ∀ k : ℕ, (1 + 1 / (3 * (M : ℚ))) ^ k * (3 * M) ^ k = (3 * M + 1) ^ k := by
    intro k; rw [hfac, ← mul_pow, div_mul_cancel₀]; positivity
  have hu := gain_le hM hodd
  have hu' := gain_le hM hodd'
  have hl := gain_ge_one n p
  have hl' := gain_ge_one n' q
  set X : ℚ := (3 : ℚ) ^ oddCount n p * n * 2 ^ q with hXd
  set Y : ℚ := (3 : ℚ) ^ oddCount n' q * n' * 2 ^ p with hYd
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  set a := oddCount n p
  set a' := oddCount n' q
  have hca : (0 : ℚ) ≤ (3 * M) ^ a := by positivity
  have hca' : (0 : ℚ) ≤ (3 * M) ^ a' := by positivity
  constructor
  · -- X ≤ X·Π = Y·Π' ≤ Y·(1+1/(3M))^{a'}
    have h1 : X ≤ Y * (1 + 1 / (3 * (M : ℚ))) ^ a' := by
      calc X ≤ X * gain n p := le_mul_of_one_le_right hX hl
        _ = Y * gain n' q := hid
        _ ≤ Y * (1 + 1 / (3 * (M : ℚ))) ^ a' := mul_le_mul_of_nonneg_left hu' hY
    have h2 : X * (3 * M) ^ a' ≤ Y * (3 * M + 1) ^ a' := by
      rw [← key a', ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hca'
    rw [hXd, hYd] at h2
    exact_mod_cast h2
  · have h1 : Y ≤ X * (1 + 1 / (3 * (M : ℚ))) ^ a := by
      calc Y ≤ Y * gain n' q := le_mul_of_one_le_right hY hl'
        _ = X * gain n p := hid.symm
        _ ≤ X * (1 + 1 / (3 * (M : ℚ))) ^ a := mul_le_mul_of_nonneg_left hu hX
    have h2 : Y * (3 * M) ^ a ≤ X * (3 * M + 1) ^ a := by
      rw [← key a, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hca
    rw [hXd, hYd] at h2
    exact_mod_cast h2

end CollatzConjecture.Ceiling.UnequalTimeMeetProduct
