import Mathlib

/-!
Gap45 last-prefix rational gap
(lean-0b19da2c353c, mingying n-a4ef30e449 / n-60fdb37afa).

For a nondecreasing sequence `O` of naturals with `O 1 = 0`, put
`S j = sum_{i=1..j} 2^(i-1) (2/3)^(O i)`.  Then
`3^(O j) (S j - 8)` is an odd integer for every `j >= 1`, so
`|S j - 8| >= 3^(-O j)`.

With the envelope `U 4 = 6`, `U (j+1) = ceil(271 U j / 100) + 2 j`
(`j >= 4`), whose increments are at least `10`, the tail past the
last index `j` in `[4, 45]` with `O j <= U j` decreases by a ratio
at most `2 (2/3)^10 < 1/20`.  Hence `S 45 > 8` implies
`S 45 - 8 >= 3^(-U 45)`.  The key numerical input is
`2^271 < 3^171`, i.e. `(3/2)^271 > 3^100`.

This is the abstract rational tail step only.  The gap45 profile
normalization, the resulting length bound `l < 2^64`, and the
restart/counting argument of n-60fdb37afa are NOT formalized here.
-/

namespace Collatz.Community.Ledger.Gap45LastPrefixGap

open Finset

/-- Prefix sum `S j = sum_{i=1..j} 2^(i-1) (2/3)^(O i)`. -/
def prefixSum (O : ℕ → ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, (2 : ℚ) ^ i * (2 / 3) ^ (O (i + 1))

/-- Shifted envelope: `envelope k = U (k + 4)`, so `envelope 0 = 6`
and `envelope (k+1) = ceil(271 * envelope k / 100) + 2 (k + 4)`. -/
def envelope : ℕ → ℕ
  | 0 => 6
  | (k + 1) => (271 * envelope k + 99) / 100 + 2 * (k + 4)

/-- The envelope `U` of n-a4ef30e449, meaningful for `j >= 4`:
`U 4 = 6` and `U (j+1) = ceil(271 U j / 100) + 2 j` for `j >= 4`. -/
def U (j : ℕ) : ℕ := envelope (j - 4)

theorem envelope_zero : envelope 0 = 6 := rfl

theorem envelope_succ (k : ℕ) :
    envelope (k + 1) = (271 * envelope k + 99) / 100 + 2 * (k + 4) := rfl

theorem U_four : U 4 = 6 := rfl

theorem U_succ {j : ℕ} (hj : 4 ≤ j) :
    U (j + 1) = (271 * U j + 99) / 100 + 2 * j := by
  have h1 : j + 1 - 4 = (j - 4) + 1 := by omega
  have h2 : j - 4 + 4 = j := by omega
  unfold U
  rw [h1, envelope_succ, h2]

theorem envelope_ge_six (k : ℕ) : 6 ≤ envelope k := by
  induction k with
  | zero => exact le_refl 6
  | succ k ih =>
    rw [envelope_succ]
    have h : envelope k + 2 ≤ (271 * envelope k + 99) / 100 := by omega
    omega

theorem envelope_step (k : ℕ) : envelope k + 10 ≤ envelope (k + 1) := by
  rw [envelope_succ]
  have h6 := envelope_ge_six k
  have h : envelope k + 2 ≤ (271 * envelope k + 99) / 100 := by omega
  omega

theorem envelope_add_ge (k t : ℕ) :
    envelope k + 10 * t ≤ envelope (k + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := envelope_step (k + t)
    have heq : k + (t + 1) = (k + t) + 1 := by ring
    rw [heq]
    omega

theorem envelope_mono {a b : ℕ} (h : a ≤ b) : envelope a ≤ envelope b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have := envelope_add_ge a t
  omega

theorem envelope_lower (k : ℕ) : 6 + 10 * k ≤ envelope k := by
  have h := envelope_add_ge 0 k
  simp [envelope_zero] at h
  omega

theorem U_mono {a b : ℕ} (ha : 4 ≤ a) (h : a ≤ b) : U a ≤ U b := by
  unfold U
  exact envelope_mono (by omega)

theorem U_lower {j : ℕ} (hj : 4 ≤ j) : 10 * j - 34 ≤ U j := by
  unfold U
  have h := envelope_lower (j - 4)
  omega

theorem U_add_ge {j t : ℕ} (hj : 4 ≤ j) :
    U j + 10 * t ≤ U (j + t) := by
  unfold U
  have h1 : j + t - 4 = (j - 4) + t := by omega
  rw [h1]
  exact envelope_add_ge (j - 4) t

/-- Odd numerator: `3^(O j) (S j - 8)` is an odd integer. -/
theorem odd_numerator {O : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ N : ℤ, Odd N ∧ (3 : ℚ) ^ (O j) * (prefixSum O j - 8) = (N : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  refine ⟨(∑ i ∈ Finset.range (m + 1),
      (2 : ℤ) ^ i * 2 ^ (O (i + 1)) * 3 ^ (O (m + 1) - O (i + 1)))
      - 8 * 3 ^ (O (m + 1)), ?_, ?_⟩
  · -- Parity: the `i = 0` term is `3^(O (m+1))`, all other terms even.
    rw [Finset.sum_range_succ']
    have hterm0 : (2 : ℤ) ^ 0 * 2 ^ (O (0 + 1)) * 3 ^ (O (m + 1) - O (0 + 1))
        = 3 ^ (O (m + 1)) := by
      simp [h1]
    rw [hterm0]
    have heven : Even (∑ i ∈ Finset.range m,
        (2 : ℤ) ^ (i + 1) * 2 ^ (O (i + 1 + 1))
          * 3 ^ (O (m + 1) - O (i + 1 + 1))) := by
      refine ⟨∑ i ∈ Finset.range m,
        (2 : ℤ) ^ i * 2 ^ (O (i + 1 + 1)) * 3 ^ (O (m + 1) - O (i + 1 + 1)), ?_⟩
      have hdouble : (∑ i ∈ Finset.range m,
            (2 : ℤ) ^ i * 2 ^ (O (i + 1 + 1)) * 3 ^ (O (m + 1) - O (i + 1 + 1)))
          + (∑ i ∈ Finset.range m,
            (2 : ℤ) ^ i * 2 ^ (O (i + 1 + 1)) * 3 ^ (O (m + 1) - O (i + 1 + 1)))
          = 2 * ∑ i ∈ Finset.range m,
            (2 : ℤ) ^ i * 2 ^ (O (i + 1 + 1))
              * 3 ^ (O (m + 1) - O (i + 1 + 1)) := by ring
      rw [hdouble, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    have hodd : Odd ((3 : ℤ) ^ (O (m + 1))) := Odd.pow ⟨1, by ring⟩
    exact (heven.add_odd hodd).sub_even ⟨4 * 3 ^ (O (m + 1)), by ring⟩
  · -- Value: multiply the prefix sum through by `3^(O j)`.
    push_cast
    unfold prefixSum
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hle : O (i + 1) ≤ O (m + 1) := hmono (by omega)
      have hsplit : O (m + 1) = O (i + 1) + (O (m + 1) - O (i + 1)) :=
        (Nat.add_sub_cancel' hle).symm
      conv_lhs => rw [hsplit, pow_add, div_pow]
      field_simp
    · push_cast
      ring

/-- Rational gap at every prefix: `|S j - 8| >= 3^(-O j)`. -/
theorem prefix_gap {O : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℚ) / 3 ^ (O j) ≤ |prefixSum O j - 8| := by
  obtain ⟨N, hodd, hval⟩ := odd_numerator hmono h1 hj
  have hN : N ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hodd
    omega
  have habs : (1 : ℚ) ≤ |(N : ℚ)| := by
    have h := Int.one_le_abs hN
    exact_mod_cast h
  have h3 : (0 : ℚ) < 3 ^ (O j) := pow_pos (by norm_num) _
  rw [← hval, abs_mul, abs_pow] at habs
  have habs3 : |(3 : ℚ)| = 3 := by norm_num
  rw [habs3] at habs
  rw [div_le_iff₀ h3]
  calc (1 : ℚ) ≤ 3 ^ (O j) * |prefixSum O j - 8| := habs
    _ = |prefixSum O j - 8| * 3 ^ (O j) := by ring

theorem prefixSum_ne_eight {O : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {j : ℕ} (hj : 1 ≤ j) : prefixSum O j ≠ 8 := by
  intro h
  have hgap := prefix_gap hmono h1 hj
  rw [h] at hgap
  simp only [sub_self, abs_zero] at hgap
  have hpos : (0 : ℚ) < 1 / 3 ^ (O j) := by positivity
  linarith

theorem prefixSum_mono (O : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    prefixSum O a ≤ prefixSum O b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold prefixSum
  rw [Finset.sum_range_add]
  have hnn : 0 ≤ ∑ i ∈ Finset.range t,
      (2 : ℚ) ^ (a + i) * (2 / 3) ^ (O (a + i + 1)) := by
    apply Finset.sum_nonneg
    intro i _
    positivity
  linarith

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

/-- Ratio-`1/20` tail bound past index `j >= 3`, assuming every
later index up to `j + n` lies strictly above the envelope. -/
theorem tail_le {O : ℕ → ℕ} {j n : ℕ} (hj : 3 ≤ j)
    (h : ∀ i, j < i → i ≤ j + n → U i + 1 ≤ O i) :
    prefixSum O (j + n) - prefixSum O j
      ≤ 20 / 19 * ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1)) := by
  have hdiff : prefixSum O (j + n) - prefixSum O j
      = ∑ k ∈ Finset.range n, (2 : ℚ) ^ (j + k) * (2 / 3) ^ (O (j + k + 1)) := by
    unfold prefixSum
    rw [Finset.sum_range_add]
    ring
  rw [hdiff]
  have hterm : ∀ k ∈ Finset.range n,
      (2 : ℚ) ^ (j + k) * (2 / 3) ^ (O (j + k + 1))
        ≤ ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1)) * (1 / 20) ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hOi : U (j + k + 1) + 1 ≤ O (j + k + 1) := h (j + k + 1) (by omega) (by omega)
    have hU : U (j + 1) + 10 * k ≤ U (j + k + 1) := by
      have heq : j + k + 1 = (j + 1) + k := by ring
      rw [heq]
      exact U_add_ge (by omega) 
    -- `(2/3)^(O ...)` is at most `(2/3)^(U (j+1) + 1 + 10k)`.
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le
      (show U (j + 1) + 1 + 10 * k ≤ O (j + k + 1) by omega)
    have hpow : (2 / 3 : ℚ) ^ (O (j + k + 1))
        ≤ (2 / 3) ^ (U (j + 1) + 1) * ((2 / 3) ^ 10) ^ k := by
      rw [ht, pow_add, pow_add, pow_mul]
      have hle1 : (2 / 3 : ℚ) ^ t ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hnn : (0 : ℚ) ≤ (2 / 3) ^ (U (j + 1) + 1) * ((2 / 3) ^ 10) ^ k := by
        positivity
      calc (2 / 3 : ℚ) ^ (U (j + 1) + 1) * ((2 / 3) ^ 10) ^ k * (2 / 3) ^ t
          ≤ ((2 / 3) ^ (U (j + 1) + 1) * ((2 / 3) ^ 10) ^ k) * 1 := by
            apply mul_le_mul_of_nonneg_left hle1 hnn
        _ = (2 / 3) ^ (U (j + 1) + 1) * ((2 / 3) ^ 10) ^ k := by ring
    have hratio : (2 : ℚ) * (2 / 3) ^ 10 ≤ 1 / 20 := by norm_num
    have h2k : (2 : ℚ) ^ (j + k) = 2 ^ j * 2 ^ k := pow_add 2 j k
    calc (2 : ℚ) ^ (j + k) * (2 / 3) ^ (O (j + k + 1))
        ≤ (2 ^ j * 2 ^ k) * ((2 / 3) ^ (U (j + 1) + 1) * ((2 / 3) ^ 10) ^ k) := by
          rw [h2k]
          apply mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1)) * (2 * (2 / 3) ^ 10) ^ k := by
          rw [mul_pow]
          ring
      _ ≤ ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1)) * (1 / 20) ^ k := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by norm_num) hratio k
  calc ∑ k ∈ Finset.range n, (2 : ℚ) ^ (j + k) * (2 / 3) ^ (O (j + k + 1))
      ≤ ∑ k ∈ Finset.range n,
          ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1)) * (1 / 20) ^ k :=
        Finset.sum_le_sum hterm
    _ = ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1))
          * ∑ k ∈ Finset.range n, (1 / 20 : ℚ) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1)) * (20 / 19) := by
        apply mul_le_mul_of_nonneg_left (geom_sum_twentieth_le n) (by positivity)
    _ = 20 / 19 * ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1)) := by ring

/-- Key exponent comparison: `271 b <= 100 a` implies
`2^a <= 3^(a-b)`, from `2^271 < 3^171`. -/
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

/-- The tail bound past a last envelope index `j >= 4` is strictly
below the prefix gap `3^(-U j)`. -/
theorem tail_bound_lt_gap {j : ℕ} (hj : 4 ≤ j) :
    20 / 19 * ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1))
      < 1 / 3 ^ (U j) := by
  -- Split `U (j+1) + 1 = a + 2j` with `a = U (j+1) + 1 - 2j`.
  set a := U (j + 1) + 1 - 2 * j with ha
  have hUj1 : 2 * j ≤ U (j + 1) + 1 := by
    have h := U_lower (show 4 ≤ j + 1 by omega)
    omega
  have hexp : U (j + 1) + 1 = a + 2 * j := by omega
  -- `271 * U j <= 100 * (a - 1) <= 100 * a` from the recurrence.
  have hrec : U (j + 1) = (271 * U j + 99) / 100 + 2 * j := U_succ hj
  have h271 : 271 * U j ≤ 100 * a := by
    have hdiv : 271 * U j ≤ 100 * ((271 * U j + 99) / 100) + 99 := by
      have h := Nat.div_add_mod (271 * U j + 99) 100
      have hmod : (271 * U j + 99) % 100 < 100 := Nat.mod_lt _ (by norm_num)
      omega
    omega
  have hkey : (2 : ℕ) ^ a ≤ 3 ^ (a - U j) := two_pow_le_three_pow h271
  have hb : U j ≤ a := by
    by_contra hcon
    push_neg at hcon
    have hUpos : 0 < U j := by
      have h := U_lower hj
      omega
    omega
  -- Hence `(2/3)^a <= 1 / 3^(U j)`.
  have hfrac : (2 / 3 : ℚ) ^ a ≤ 1 / 3 ^ (U j) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsplit : a = U j + (a - U j) := (Nat.add_sub_cancel' hb).symm
    have h3a : (3 : ℚ) ^ a = 3 ^ (U j) * 3 ^ (a - U j) := by
      conv_lhs => rw [hsplit, pow_add]
    rw [one_mul, h3a]
    have hkey' : (2 : ℚ) ^ a ≤ 3 ^ (a - U j) := by exact_mod_cast hkey
    calc (2 : ℚ) ^ a * 3 ^ (U j)
        ≤ 3 ^ (a - U j) * 3 ^ (U j) :=
          mul_le_mul_of_nonneg_right hkey' (by positivity)
      _ = 3 ^ (U j) * 3 ^ (a - U j) := by ring
  -- And `(20/19) (8/9)^j < 1` for `j >= 4`.
  have h89 : (8 / 9 : ℚ) ^ j ≤ (8 / 9) ^ 4 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj
    rw [ht, pow_add]
    have hle1 : (8 / 9 : ℚ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (8 / 9 : ℚ) ^ 4 * (8 / 9) ^ t ≤ (8 / 9) ^ 4 * 1 :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (8 / 9) ^ 4 := by ring
  have hfactor : 20 / 19 * (8 / 9 : ℚ) ^ j < 1 := by
    calc 20 / 19 * (8 / 9 : ℚ) ^ j ≤ 20 / 19 * (8 / 9) ^ 4 := by
          apply mul_le_mul_of_nonneg_left h89 (by norm_num)
      _ < 1 := by norm_num
  -- Assemble: LHS `= (20/19) (8/9)^j (2/3)^a`.
  have hassemble : 20 / 19 * ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1))
      = (20 / 19 * (8 / 9) ^ j) * (2 / 3) ^ a := by
    have h2j : (2 / 3 : ℚ) ^ (2 * j) = (4 / 9) ^ j := by
      rw [pow_mul]
      norm_num
    have hmul : (2 : ℚ) ^ j * (4 / 9) ^ j = (8 / 9) ^ j := by
      rw [← mul_pow]
      norm_num
    calc 20 / 19 * ((2 : ℚ) ^ j * (2 / 3) ^ (U (j + 1) + 1))
        = 20 / 19 * (((2 : ℚ) ^ j * (4 / 9) ^ j) * (2 / 3) ^ a) := by
          rw [hexp, pow_add, h2j]
          ring
      _ = (20 / 19 * (8 / 9) ^ j) * (2 / 3) ^ a := by
          rw [hmul]
          ring
  rw [hassemble]
  have hpos : (0 : ℚ) < 1 / 3 ^ (U j) := by positivity
  calc (20 / 19 * (8 / 9 : ℚ) ^ j) * (2 / 3) ^ a
      ≤ (20 / 19 * (8 / 9) ^ j) * (1 / 3 ^ (U j)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ < 1 * (1 / 3 ^ (U j)) :=
        mul_lt_mul_of_pos_right hfactor hpos
    _ = 1 / 3 ^ (U j) := by ring

theorem prefixSum_three_le (O : ℕ → ℕ) :
    prefixSum O 3 ≤ 7 := by
  calc prefixSum O 3 ≤ ∑ i ∈ Finset.range 3, (2 : ℚ) ^ i := by
        unfold prefixSum
        apply Finset.sum_le_sum
        intro i _
        have hle1 : (2 / 3 : ℚ) ^ (O (i + 1)) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        calc (2 : ℚ) ^ i * (2 / 3) ^ (O (i + 1)) ≤ (2 : ℚ) ^ i * 1 :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = (2 : ℚ) ^ i := mul_one _
    _ = 7 := by
        norm_num [Finset.sum_range_succ]

/-- Main statement (n-a4ef30e449): if `S 45 > 8` then
`S 45 - 8 >= 3^(-U 45)`, via the last index in `[4, 45]` lying
on or below the envelope. -/
theorem last_prefix_gap {O : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    (hS : 8 < prefixSum O 45) :
    1 / 3 ^ (U 45) ≤ prefixSum O 45 - 8 := by
  -- Some index in `[4, 45]` lies on or below the envelope:
  -- otherwise `S 45 <= S 3 + (20/19) * 8 * (2/3)^7 < 8`.
  have hexists : ∃ i, 4 ≤ i ∧ i ≤ 45 ∧ O i ≤ U i := by
    by_contra hcon
    push_neg at hcon
    have htail := tail_le (O := O) (j := 3) (n := 42) (by norm_num) (by
      intro i hi1 hi2
      have := hcon i (by omega) (by omega)
      omega)
    have hS3 := prefixSum_three_le O
    have hU4 : U (3 + 1) = 6 := U_four
    rw [hU4] at htail
    norm_num at htail
    linarith
  -- Take the last such index.
  set s := (Finset.Icc 4 45).filter (fun i => O i ≤ U i) with hs
  have hsne : s.Nonempty := by
    obtain ⟨i, hi1, hi2, hi3⟩ := hexists
    exact ⟨i, by rw [hs]; simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hi1, hi2⟩, hi3⟩⟩
  set j := s.max' hsne with hj
  have hjmem : j ∈ s := Finset.max'_mem s hsne
  have hjIcc : 4 ≤ j ∧ j ≤ 45 ∧ O j ≤ U j := by
    have h := hjmem
    rw [hs] at h
    simp only [Finset.mem_filter, Finset.mem_Icc] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨hj4, hj45, hOj⟩ := hjIcc
  have hlast : ∀ i, j < i → i ≤ 45 → U i + 1 ≤ O i := by
    intro i hi1 hi2
    by_contra hcon
    push_neg at hcon
    have himem : i ∈ s := by
      rw [hs]
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hi2⟩, by omega⟩
    have hle := Finset.le_max' s i himem
    omega
  -- The prefix at `j` already exceeds `8`.
  have hSj : 8 < prefixSum O j := by
    by_contra hcon
    push_neg at hcon
    have hne := prefixSum_ne_eight hmono h1 (show 1 ≤ j by omega)
    have hlt : prefixSum O j < 8 := lt_of_le_of_ne hcon hne
    have hgap := prefix_gap hmono h1 (show 1 ≤ j by omega)
    rw [abs_of_neg (by linarith : prefixSum O j - 8 < 0)] at hgap
    -- `8 - S j >= 3^(-O j) >= 3^(-U j)`.
    have hgapU : 1 / 3 ^ (U j) ≤ 8 - prefixSum O j := by
      have hpow : (3 : ℚ) ^ (O j) ≤ 3 ^ (U j) :=
        pow_le_pow_right₀ (by norm_num) hOj
      have hdiv : (1 : ℚ) / 3 ^ (U j) ≤ 1 / 3 ^ (O j) := by
        apply one_div_le_one_div_of_le (by positivity) hpow
      linarith
    rcases eq_or_lt_of_le hj45 with hjeq | hjlt
    · rw [hjeq] at hlt
      linarith
    · have htail := tail_le (O := O) (j := j) (n := 45 - j) (by omega) (by
        intro i hi1 hi2
        exact hlast i hi1 (by omega))
      have h45 : j + (45 - j) = 45 := by omega
      rw [h45] at htail
      have htb := tail_bound_lt_gap hj4
      linarith
  -- Conclude from the gap at `j` and monotonicity of `U` and `S`.
  have hgap := prefix_gap hmono h1 (show 1 ≤ j by omega)
  rw [abs_of_pos (by linarith : (0 : ℚ) < prefixSum O j - 8)] at hgap
  have hpow : (3 : ℚ) ^ (U j) ≤ 3 ^ (U 45) :=
    pow_le_pow_right₀ (by norm_num) (U_mono hj4 hj45)
  have hpowOj : (3 : ℚ) ^ (O j) ≤ 3 ^ (U j) :=
    pow_le_pow_right₀ (by norm_num) hOj
  have hdiv : (1 : ℚ) / 3 ^ (U 45) ≤ 1 / 3 ^ (O j) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact le_trans hpowOj hpow
  have hSmono := prefixSum_mono O hj45
  linarith

end Collatz.Community.Ledger.Gap45LastPrefixGap
