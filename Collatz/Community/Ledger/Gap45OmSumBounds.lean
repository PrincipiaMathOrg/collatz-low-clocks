import Mathlib
import Collatz.Community.Ledger.Gap45DecodeLink

/-! Gap45 O_m sum bounds (companion to lean-db539d02cb0e).
Quantitative bounds for S = omSum O and for the gap-43 complement
sum appearing in Gap45DecodeLink.omSum_eq_of_pair, where
S = 8 + 9 * C + 1 / 3^(l-45).  The complement lower bound turns
that exact equation into an explicit positive lower bound for
S - 8 in terms of l.  Identification of C with the paper K term
and of the D-scan read with decode parity are NOT proved here.
Nothing here proves S-cover Below, persistence, or Collatz. -/

namespace CollatzConjecture.Gap45OmSumBounds

open CollatzConjecture.Gap45DecodeLink

theorem sum_two_pow (n : ℕ) :
    ∑ m ∈ Finset.range n, (2 : ℚ) ^ m = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem sum_three_pow (n : ℕ) :
    ∑ m ∈ Finset.range n, (3 : ℚ) ^ m = (3 ^ n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Increasing any O_m (pointwise) does not increase S. -/
theorem omSum_antitone {O O' : ℕ → ℕ}
    (h : ∀ m : ℕ, O m ≤ O' m) : omSum O' ≤ omSum O := by
  unfold omSum
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (h (m + 1))

/-- Strict version: a strict increase at some m in 1..45
strictly decreases S. -/
theorem omSum_strict_antitone {O O' : ℕ → ℕ}
    (h : ∀ m : ℕ, O m ≤ O' m)
    (hlt : ∃ m : ℕ, m < 45 ∧ O (m + 1) < O' (m + 1)) :
    omSum O' < omSum O := by
  unfold omSum
  apply Finset.sum_lt_sum
  · intro m _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (h (m + 1))
  · obtain ⟨m, hm, hltm⟩ := hlt
    refine ⟨m, Finset.mem_range.mpr hm, ?_⟩
    apply mul_lt_mul_of_pos_left _ (by positivity)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, O' (m + 1) = O (m + 1) + (k + 1) :=
      ⟨O' (m + 1) - O (m + 1) - 1, by omega⟩
    rw [hk, pow_add]
    have h1 : (2 / 3 : ℚ) ^ (k + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hpos : (0 : ℚ) < (2 / 3) ^ (O (m + 1)) := by positivity
    calc (2 / 3 : ℚ) ^ (O (m + 1)) * (2 / 3) ^ (k + 1)
        < (2 / 3) ^ (O (m + 1)) * 1 :=
          mul_lt_mul_of_pos_left h1 hpos
      _ = (2 / 3) ^ (O (m + 1)) := by ring

/-- Lower bound from the last O value, for monotone O. -/
theorem omSum_lower_of_monotone {O : ℕ → ℕ} (hO : Monotone O) :
    (2 / 3 : ℚ) ^ (O 45) * (2 ^ 45 - 1) ≤ omSum O := by
  unfold omSum
  rw [← sum_two_pow 45, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hm45 : m + 1 ≤ 45 := by
    have := Finset.mem_range.mp hm
    omega
  have hle : (2 / 3 : ℚ) ^ (O 45) ≤ (2 / 3) ^ (O (m + 1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hO hm45)
  calc (2 / 3 : ℚ) ^ (O 45) * 2 ^ m
      = 2 ^ m * (2 / 3) ^ (O 45) := by ring
    _ ≤ 2 ^ m * (2 / 3) ^ (O (m + 1)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)

/-- Upper bound from the first O value, for monotone O. -/
theorem omSum_upper_of_monotone {O : ℕ → ℕ} (hO : Monotone O) :
    omSum O ≤ (2 / 3 : ℚ) ^ (O 1) * (2 ^ 45 - 1) := by
  unfold omSum
  rw [← sum_two_pow 45, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  have hle : (2 / 3 : ℚ) ^ (O (m + 1)) ≤ (2 / 3) ^ (O 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hO (by omega))
  calc (2 : ℚ) ^ m * (2 / 3) ^ (O (m + 1))
      ≤ 2 ^ m * (2 / 3) ^ (O 1) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 / 3) ^ (O 1) * 2 ^ m := by ring

/-- Term identity for the gap-43 complement sum. -/
theorem complement_term (i ci : ℕ) :
    (3 : ℚ) ^ ((i : ℤ) - (ci : ℤ)) * 2 ^ ci
      = 3 ^ i * (2 / 3) ^ ci := by
  have h : (3 : ℚ) ^ ((i : ℤ) - (ci : ℤ))
      = 3 ^ i / 3 ^ ci := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [h, div_pow]
  field_simp

/-- Lower bound for the gap-43 complement sum C when every
complement position c i is < l: C >= (2/3)^(l-1) (3^43-1)/2.
Combined with Gap45DecodeLink.omSum_eq_of_pair this gives an
explicit positive lower bound for S - 8 in terms of l. -/
theorem complement_sum_lower {l : ℕ} (hl : 1 ≤ l)
    (c : ℕ → ℕ) (hc : ∀ i : ℕ, i < 43 → c i < l) :
    (2 / 3 : ℚ) ^ (l - 1) * ((3 ^ 43 - 1) / 2)
      ≤ ∑ i ∈ Finset.range 43,
          (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i) := by
  rw [← sum_three_pow 43, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi43 : i < 43 := Finset.mem_range.mp hi
  have hci : c i ≤ l - 1 := by
    have := hc i hi43
    omega
  have hle : (2 / 3 : ℚ) ^ (l - 1) ≤ (2 / 3) ^ (c i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hci
  rw [complement_term i (c i)]
  calc (2 / 3 : ℚ) ^ (l - 1) * 3 ^ i
      = 3 ^ i * (2 / 3) ^ (l - 1) := by ring
    _ ≤ 3 ^ i * (2 / 3) ^ (c i) :=
        mul_le_mul_of_nonneg_left hle (by positivity)

end CollatzConjecture.Gap45OmSumBounds
