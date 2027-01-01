import Mathlib

/-!
Gap46 `S_j` gap parity and restart tail bound
(lean-514fe4c0ca48, thinking-h n-71480819b7).

For a nondecreasing sequence `O` of naturals with `O 1 = 0`, put
`S j = sum_{m=1..j} 2^(m-1) (2/3)^(O m)` (so `R = 3/2` and
`R^(-O m) = (2/3)^(O m)`).  Then for `j >= 1`, `c >= 1`,
`3^(max (O j) c) (S j - 8 - 9 (2/3)^c)` is an odd integer, hence
`|S j - 8 - 9 (2/3)^c| >= 3^(-max (O j) c)`, and also
`|S j - 8| >= 3^(-O j)`.

Restart tail: if `U i >= 6`, the envelope satisfies
`100 * U (k+1) >= 271 * U k + 200 * k` for all `k >= i`
(i.e. `U (k+1) >= 271 * U k / 100 + 2 k`), `i >= 1`, and
`O m > U m` for `i < m <= 46`, then the tail
`sum_{m=i+1..46} 2^(m-1) (2/3)^(O m) < 3^(-U i)`.
Envelope increments are at least `10`, so successive tail terms
decrease by a ratio at most `2 (2/3)^10 < 1/20`; the key numerical
input is `2^271 < 3^171`, i.e. `(3/2)^271 > 3^100`.

Statement hygiene: the hypothesis `U_j >= max (O_j, 6)` of the
delegate is read at the restart index `j = i` only (for all `j` it
would contradict `O m > U m` for `m > i`); here it appears as
`6 <= U i` together with `O i <= U i` in the combined statement.

This is the abstract rational step only.  The pair equation,
Below, the DP count and the regime-B argument of n-71480819b7 are
NOT formalized here.
-/

namespace Collatz.Community.Ledger.Gap46GapParityTail

open Finset

/-- Prefix sum `S j = sum_{m=1..j} 2^(m-1) (2/3)^(O m)`. -/
def prefixSum (O : ℕ → ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, (2 : ℚ) ^ i * (2 / 3) ^ (O (i + 1))

/-- Odd numerator at any exponent `M >= O j`:
`3^M (S j - 8)` is an odd integer. -/
theorem odd_numerator {O : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {j M : ℕ} (hj : 1 ≤ j) (hM : O j ≤ M) :
    ∃ N : ℤ, Odd N ∧ (3 : ℚ) ^ M * (prefixSum O j - 8) = (N : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  refine ⟨(∑ i ∈ Finset.range (m + 1),
      (2 : ℤ) ^ i * 2 ^ (O (i + 1)) * 3 ^ (M - O (i + 1)))
      - 8 * 3 ^ M, ?_, ?_⟩
  · rw [Finset.sum_range_succ']
    have hterm0 : (2 : ℤ) ^ 0 * 2 ^ (O (0 + 1)) * 3 ^ (M - O (0 + 1))
        = 3 ^ M := by
      simp [h1]
    rw [hterm0]
    have heven : Even (∑ i ∈ Finset.range m,
        (2 : ℤ) ^ (i + 1) * 2 ^ (O (i + 1 + 1))
          * 3 ^ (M - O (i + 1 + 1))) := by
      refine ⟨∑ i ∈ Finset.range m,
        (2 : ℤ) ^ i * 2 ^ (O (i + 1 + 1)) * 3 ^ (M - O (i + 1 + 1)), ?_⟩
      have hdouble : (∑ i ∈ Finset.range m,
            (2 : ℤ) ^ i * 2 ^ (O (i + 1 + 1)) * 3 ^ (M - O (i + 1 + 1)))
          + (∑ i ∈ Finset.range m,
            (2 : ℤ) ^ i * 2 ^ (O (i + 1 + 1)) * 3 ^ (M - O (i + 1 + 1)))
          = 2 * ∑ i ∈ Finset.range m,
            (2 : ℤ) ^ i * 2 ^ (O (i + 1 + 1))
              * 3 ^ (M - O (i + 1 + 1)) := by ring
      rw [hdouble, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    have hodd : Odd ((3 : ℤ) ^ M) := Odd.pow ⟨1, by ring⟩
    exact (heven.add_odd hodd).sub_even ⟨4 * 3 ^ M, by ring⟩
  · push_cast
    unfold prefixSum
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hle : O (i + 1) ≤ M :=
        le_trans (hmono (by omega)) hM
      have hsplit : M = O (i + 1) + (M - O (i + 1)) :=
        (Nat.add_sub_cancel' hle).symm
      conv_lhs => rw [hsplit, pow_add, div_pow]
      field_simp
    · push_cast
      ring

/-- Odd numerator with the `9 R^(-c)` term, `c >= 1`:
`3^(max (O j) c) (S j - 8 - 9 (2/3)^c)` is an odd integer. -/
theorem odd_numerator_c {O : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c) :
    ∃ N : ℤ, Odd N ∧
      (3 : ℚ) ^ (max (O j) c) * (prefixSum O j - 8 - 9 * (2 / 3) ^ c)
        = (N : ℚ) := by
  set M := max (O j) c with hMdef
  have hMj : O j ≤ M := le_max_left _ _
  have hMc : c ≤ M := le_max_right _ _
  obtain ⟨N, hodd, hval⟩ := odd_numerator hmono h1 hj hMj
  refine ⟨N - (2 : ℤ) ^ c * 3 ^ (M - c + 2), ?_, ?_⟩
  · apply hodd.sub_even
    obtain ⟨t, ht⟩ : ∃ t, c = t + 1 := ⟨c - 1, by omega⟩
    refine ⟨(2 : ℤ) ^ t * 3 ^ (M - c + 2), ?_⟩
    rw [ht, pow_succ]
    ring
  · have hsplit : M = c + (M - c) := (Nat.add_sub_cancel' hMc).symm
    have hterm : (3 : ℚ) ^ M * (9 * (2 / 3) ^ c)
        = ((2 : ℤ) ^ c * 3 ^ (M - c + 2) : ℤ) := by
      push_cast
      conv_lhs => rw [hsplit, pow_add, div_pow]
      field_simp
      ring
    calc (3 : ℚ) ^ M * (prefixSum O j - 8 - 9 * (2 / 3) ^ c)
        = (3 : ℚ) ^ M * (prefixSum O j - 8)
            - (3 : ℚ) ^ M * (9 * (2 / 3) ^ c) := by ring
      _ = (N : ℚ) - ((2 : ℤ) ^ c * 3 ^ (M - c + 2) : ℤ) := by
          rw [hval, hterm]
      _ = ((N - (2 : ℤ) ^ c * 3 ^ (M - c + 2) : ℤ) : ℚ) := by push_cast; ring

/-- From an odd numerator to the rational gap. -/
theorem gap_of_odd {x : ℚ} {M : ℕ}
    (h : ∃ N : ℤ, Odd N ∧ (3 : ℚ) ^ M * x = (N : ℚ)) :
    (1 : ℚ) / 3 ^ M ≤ |x| := by
  obtain ⟨N, hodd, hval⟩ := h
  have hN : N ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hodd
    omega
  have habs : (1 : ℚ) ≤ |(N : ℚ)| := by
    have h := Int.one_le_abs hN
    exact_mod_cast h
  have h3 : (0 : ℚ) < 3 ^ M := pow_pos (by norm_num) _
  rw [← hval, abs_mul, abs_pow] at habs
  have habs3 : |(3 : ℚ)| = 3 := by norm_num
  rw [habs3] at habs
  rw [div_le_iff₀ h3]
  calc (1 : ℚ) ≤ 3 ^ M * |x| := habs
    _ = |x| * 3 ^ M := by ring

/-- `|S j - 8 - 9 (2/3)^c| >= 3^(-max (O j) c)`. -/
theorem prefix_gap_c {O : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c) :
    (1 : ℚ) / 3 ^ (max (O j) c)
      ≤ |prefixSum O j - 8 - 9 * (2 / 3) ^ c| :=
  gap_of_odd (odd_numerator_c hmono h1 hj hc)

/-- `|S j - 8| >= 3^(-O j)`. -/
theorem prefix_gap {O : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℚ) / 3 ^ (O j) ≤ |prefixSum O j - 8| :=
  gap_of_odd (odd_numerator hmono h1 hj (le_refl _))

theorem geom_sum_twentieth (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 20 : ℚ) ^ k
      = 20 / 19 * (1 - (1 / 20 : ℚ) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem geom_sum_twentieth_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 20 : ℚ) ^ k ≤ 20 / 19 := by
  rw [geom_sum_twentieth]
  have h : (0 : ℚ) ≤ (1 / 20) ^ n := by positivity
  nlinarith

/-- Envelope increments: `U k >= 6` for `k >= i`, and each step
from `k >= i` increases `U` by at least `10`. -/
theorem envelope_step {U : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hUi : 6 ≤ U i)
    (hrec : ∀ k, i ≤ k → 271 * U k + 200 * k ≤ 100 * U (k + 1)) :
    ∀ k, i ≤ k → 6 ≤ U k ∧ U k + 10 ≤ U (k + 1) := by
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t with
  | zero =>
    simp only [add_zero]
    refine ⟨hUi, ?_⟩
    have h := hrec i (le_refl i)
    omega
  | succ t ih =>
    have hstep := ih.2
    have h6 : 6 ≤ U (i + t + 1) := by omega
    refine ⟨by
      have heq : i + (t + 1) = i + t + 1 := by ring
      rw [heq]; exact h6, ?_⟩
    have h := hrec (i + t + 1) (by omega)
    have heq : i + (t + 1) = i + t + 1 := by ring
    rw [heq]
    omega

/-- `U (i + 1) + 10 * t <= U (i + 1 + t)`. -/
theorem envelope_add_ge {U : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hUi : 6 ≤ U i)
    (hrec : ∀ k, i ≤ k → 271 * U k + 200 * k ≤ 100 * U (k + 1))
    (t : ℕ) :
    U (i + 1) + 10 * t ≤ U (i + 1 + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := (envelope_step hi hUi hrec (i + 1 + t) (by omega)).2
    have heq : i + 1 + (t + 1) = (i + 1 + t) + 1 := by ring
    rw [heq]
    omega

/-- Ratio-`1/20` tail bound past the restart index `i`, assuming
every later index up to `i + n` lies strictly above the envelope. -/
theorem tail_le {O U : ℕ → ℕ} {i n : ℕ} (hi : 1 ≤ i)
    (hUi : 6 ≤ U i)
    (hrec : ∀ k, i ≤ k → 271 * U k + 200 * k ≤ 100 * U (k + 1))
    (h : ∀ m, i < m → m ≤ i + n → U m + 1 ≤ O m) :
    prefixSum O (i + n) - prefixSum O i
      ≤ 20 / 19 * ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1)) := by
  have hdiff : prefixSum O (i + n) - prefixSum O i
      = ∑ k ∈ Finset.range n, (2 : ℚ) ^ (i + k) * (2 / 3) ^ (O (i + k + 1)) := by
    unfold prefixSum
    rw [Finset.sum_range_add]
    ring
  rw [hdiff]
  have hterm : ∀ k ∈ Finset.range n,
      (2 : ℚ) ^ (i + k) * (2 / 3) ^ (O (i + k + 1))
        ≤ ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1)) * (1 / 20) ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hOi : U (i + k + 1) + 1 ≤ O (i + k + 1) :=
      h (i + k + 1) (by omega) (by omega)
    have hU : U (i + 1) + 10 * k ≤ U (i + k + 1) := by
      have heq : i + k + 1 = i + 1 + k := by ring
      rw [heq]
      exact envelope_add_ge hi hUi hrec k
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le
      (show U (i + 1) + 1 + 10 * k ≤ O (i + k + 1) by omega)
    have hpow : (2 / 3 : ℚ) ^ (O (i + k + 1))
        ≤ (2 / 3) ^ (U (i + 1) + 1) * ((2 / 3) ^ 10) ^ k := by
      rw [ht, pow_add, pow_add, pow_mul]
      have hle1 : (2 / 3 : ℚ) ^ t ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hnn : (0 : ℚ) ≤ (2 / 3) ^ (U (i + 1) + 1) * ((2 / 3) ^ 10) ^ k := by
        positivity
      calc (2 / 3 : ℚ) ^ (U (i + 1) + 1) * ((2 / 3) ^ 10) ^ k * (2 / 3) ^ t
          ≤ ((2 / 3) ^ (U (i + 1) + 1) * ((2 / 3) ^ 10) ^ k) * 1 := by
            apply mul_le_mul_of_nonneg_left hle1 hnn
        _ = (2 / 3) ^ (U (i + 1) + 1) * ((2 / 3) ^ 10) ^ k := by ring
    have hratio : (2 : ℚ) * (2 / 3) ^ 10 ≤ 1 / 20 := by norm_num
    have h2k : (2 : ℚ) ^ (i + k) = 2 ^ i * 2 ^ k := pow_add 2 i k
    calc (2 : ℚ) ^ (i + k) * (2 / 3) ^ (O (i + k + 1))
        ≤ (2 ^ i * 2 ^ k) * ((2 / 3) ^ (U (i + 1) + 1) * ((2 / 3) ^ 10) ^ k) := by
          rw [h2k]
          apply mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1)) * (2 * (2 / 3) ^ 10) ^ k := by
          rw [mul_pow]
          ring
      _ ≤ ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1)) * (1 / 20) ^ k := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by norm_num) hratio k
  calc ∑ k ∈ Finset.range n, (2 : ℚ) ^ (i + k) * (2 / 3) ^ (O (i + k + 1))
      ≤ ∑ k ∈ Finset.range n,
          ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1)) * (1 / 20) ^ k :=
        Finset.sum_le_sum hterm
    _ = ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1))
          * ∑ k ∈ Finset.range n, (1 / 20 : ℚ) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1)) * (20 / 19) := by
        apply mul_le_mul_of_nonneg_left (geom_sum_twentieth_le n) (by positivity)
    _ = 20 / 19 * ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1)) := by ring

/-- Key exponent comparison: `271 b <= 100 a` implies
`2^a <= 3^(a-b)`, from `2^271 < 3^171` (i.e. `(3/2)^271 > 3^100`). -/
theorem two_pow_le_three_pow {a b : ℕ} (h : 271 * b ≤ 100 * a) :
    2 ^ a ≤ 3 ^ (a - b) := by
  by_contra hcon
  push_neg at hcon
  have ha : 0 < a := by
    by_contra ha0
    simp only [Nat.not_lt, Nat.le_zero] at ha0
    subst ha0
    simp at hcon
  have hb : b ≤ a := by omega
  have hkey : (2 : ℕ) ^ 271 < 3 ^ 171 := by decide
  have h1 : (3 ^ (a - b)) ^ 271 < ((2 : ℕ) ^ a) ^ 271 :=
    pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  have h2 : ((2 : ℕ) ^ a) ^ 271 = (2 ^ 271) ^ a := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h3 : (3 : ℕ) ^ (171 * a) ≤ (3 ^ (a - b)) ^ 271 := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have h4 : ((2 : ℕ) ^ 271) ^ a < (3 ^ 171) ^ a :=
    pow_lt_pow_left₀ hkey (by positivity) (by omega)
  have h5 : ((3 : ℕ) ^ 171) ^ a = 3 ^ (171 * a) := by
    rw [← pow_mul]
  omega

/-- The envelope tail bound past restart index `i >= 1` is strictly
below the gap `3^(-U i)`. -/
theorem tail_bound_lt_gap {U : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hUi : 6 ≤ U i)
    (hrec : 271 * U i + 200 * i ≤ 100 * U (i + 1)) :
    20 / 19 * ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1))
      < 1 / 3 ^ (U i) := by
  set a := U (i + 1) + 1 - 2 * i with ha
  have hUi1 : 2 * i ≤ U (i + 1) + 1 := by omega
  have hexp : U (i + 1) + 1 = a + 2 * i := by omega
  have h271 : 271 * U i ≤ 100 * a := by omega
  have hkey : (2 : ℕ) ^ a ≤ 3 ^ (a - U i) := two_pow_le_three_pow h271
  have hb : U i ≤ a := by
    by_contra hcon
    push_neg at hcon
    omega
  have hfrac : (2 / 3 : ℚ) ^ a ≤ 1 / 3 ^ (U i) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsplit : a = U i + (a - U i) := (Nat.add_sub_cancel' hb).symm
    have h3a : (3 : ℚ) ^ a = 3 ^ (U i) * 3 ^ (a - U i) := by
      conv_lhs => rw [hsplit, pow_add]
    rw [one_mul, h3a]
    have hkey' : (2 : ℚ) ^ a ≤ 3 ^ (a - U i) := by exact_mod_cast hkey
    calc (2 : ℚ) ^ a * 3 ^ (U i)
        ≤ 3 ^ (a - U i) * 3 ^ (U i) :=
          mul_le_mul_of_nonneg_right hkey' (by positivity)
      _ = 3 ^ (U i) * 3 ^ (a - U i) := by ring
  have h89 : (8 / 9 : ℚ) ^ i ≤ 8 / 9 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
    rw [ht, pow_add]
    have hle1 : (8 / 9 : ℚ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (8 / 9 : ℚ) ^ 1 * (8 / 9) ^ t ≤ (8 / 9) ^ 1 * 1 :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = 8 / 9 := by ring
  have hfactor : 20 / 19 * (8 / 9 : ℚ) ^ i < 1 := by
    calc 20 / 19 * (8 / 9 : ℚ) ^ i ≤ 20 / 19 * (8 / 9) :=
          mul_le_mul_of_nonneg_left h89 (by norm_num)
      _ < 1 := by norm_num
  have hassemble : 20 / 19 * ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1))
      = (20 / 19 * (8 / 9) ^ i) * (2 / 3) ^ a := by
    have h2i : (2 / 3 : ℚ) ^ (2 * i) = (4 / 9) ^ i := by
      rw [pow_mul]
      norm_num
    have hmul : (2 : ℚ) ^ i * (4 / 9) ^ i = (8 / 9) ^ i := by
      rw [← mul_pow]
      norm_num
    calc 20 / 19 * ((2 : ℚ) ^ i * (2 / 3) ^ (U (i + 1) + 1))
        = 20 / 19 * (((2 : ℚ) ^ i * (4 / 9) ^ i) * (2 / 3) ^ a) := by
          rw [hexp, pow_add, h2i]
          ring
      _ = (20 / 19 * (8 / 9) ^ i) * (2 / 3) ^ a := by
          rw [hmul]
          ring
  rw [hassemble]
  have hpos : (0 : ℚ) < 1 / 3 ^ (U i) := by positivity
  calc (20 / 19 * (8 / 9 : ℚ) ^ i) * (2 / 3) ^ a
      ≤ (20 / 19 * (8 / 9) ^ i) * (1 / 3 ^ (U i)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ < 1 * (1 / 3 ^ (U i)) :=
        mul_lt_mul_of_pos_right hfactor hpos
    _ = 1 / 3 ^ (U i) := by ring

/-- Main restart tail statement: tail past `i` up to `46` is
strictly below `3^(-U i)`. -/
theorem restart_tail_lt {O U : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i) (hi46 : i ≤ 46)
    (hUi : max (O i) 6 ≤ U i)
    (hrec : ∀ k, i ≤ k → 271 * U k + 200 * k ≤ 100 * U (k + 1))
    (hgt : ∀ m, i < m → m ≤ 46 → U m < O m) :
    prefixSum O 46 - prefixSum O i < 1 / 3 ^ (U i) := by
  have h6 : 6 ≤ U i := le_trans (le_max_right _ _) hUi
  have htail := tail_le (O := O) (U := U) (i := i) (n := 46 - i) hi h6 hrec
    (by
      intro m hm1 hm2
      have := hgt m hm1 (by omega)
      omega)
  have h46 : i + (46 - i) = 46 := by omega
  rw [h46] at htail
  have htb := tail_bound_lt_gap hi h6 (hrec i (le_refl i))
  linarith

end Collatz.Community.Ledger.Gap46GapParityTail
