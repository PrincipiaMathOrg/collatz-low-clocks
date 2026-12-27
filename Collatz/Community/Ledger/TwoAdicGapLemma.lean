import Mathlib

/-!
# 2-adic gap lemma

A sparse integer sum `∑ i, c i * 2 ^ β i` divisible by a huge power of two,
with no exponent in the open interval `(L, H)` and a size bound
`N * C * 2 ^ (L + 1) ≤ 2 ^ H`, has vanishing low part `∑ i : β i ≤ L, c i * 2 ^ β i = 0`.

Proof: the high part (exponents `≥ H`) and the total are both divisible by
`2 ^ H`, so the low part is divisible by `2 ^ H`; but its absolute value is
at most `N * C * 2 ^ L < 2 ^ H`, so it is zero. The size bound is essential:
`8 * 2 ^ 0 - 1 * 2 ^ 3 = 0` has low part `8 ≠ 0` at `L = 0, H = 3`.
-/

namespace TwoAdicGapLemma

open Finset

/-- The low part of a sparse sum with an exponent gap `(L, H)` vanishes,
provided the total is divisible by `2 ^ M` with `H ≤ M` and the size bound
`N * C * 2 ^ (L + 1) ≤ 2 ^ H` holds. -/
theorem low_sum_eq_zero {N C L H M : ℕ} (terms : Fin N → ℤ × ℕ)
    (hC : ∀ i, |(terms i).1| ≤ (C : ℤ))
    (hdvd : (2 : ℤ) ^ M ∣ ∑ i, (terms i).1 * (2 : ℤ) ^ (terms i).2)
    (hLH : L < H) (hHM : H ≤ M)
    (hgap : ∀ i, ¬ (L < (terms i).2 ∧ (terms i).2 < H))
    (hsize : N * C * 2 ^ (L + 1) ≤ 2 ^ H) :
    ∑ i ∈ Finset.univ.filter (fun i => (terms i).2 ≤ L),
        (terms i).1 * (2 : ℤ) ^ (terms i).2 = 0 := by
  classical
  set A := Finset.univ.filter (fun i => (terms i).2 ≤ L) with hA
  set low := ∑ i ∈ A, (terms i).1 * (2 : ℤ) ^ (terms i).2 with hlow
  set high := ∑ i ∈ Finset.univ.filter (fun i => ¬ (terms i).2 ≤ L),
      (terms i).1 * (2 : ℤ) ^ (terms i).2 with hhigh
  have hsplit : low + high = ∑ i, (terms i).1 * (2 : ℤ) ^ (terms i).2 := by
    rw [hlow, hhigh, hA]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  -- The high part is divisible by `2 ^ H`: every high exponent is `≥ H`.
  have hhigh_dvd : (2 : ℤ) ^ H ∣ high := by
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hβ : H ≤ (terms i).2 := by
      by_contra hlt
      push Not at hlt
      exact hgap i ⟨Nat.lt_of_not_ge hi, hlt⟩
    obtain ⟨k, hk⟩ : ∃ k, (terms i).2 = H + k := ⟨(terms i).2 - H, by omega⟩
    rw [hk, pow_add]
    exact ⟨(terms i).1 * (2 : ℤ) ^ k, by ring⟩
  -- The total is divisible by `2 ^ H`, since `H ≤ M`.
  have htot_dvd : (2 : ℤ) ^ H ∣ ∑ i, (terms i).1 * (2 : ℤ) ^ (terms i).2 :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hHM) hdvd
  -- Hence the low part is divisible by `2 ^ H`.
  have hlow_dvd : (2 : ℤ) ^ H ∣ low := by
    have h := dvd_sub htot_dvd hhigh_dvd
    rw [← hsplit] at h
    simpa using h
  -- Bound: `|low| ≤ N * C * 2 ^ L`.
  have hbound : |low| ≤ (N : ℤ) * (C : ℤ) * (2 : ℤ) ^ L := by
    calc |low| ≤ ∑ i ∈ A, |(terms i).1 * (2 : ℤ) ^ (terms i).2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ A, (C : ℤ) * (2 : ℤ) ^ L := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [abs_mul, abs_pow]
          have h2 : |(2 : ℤ)| = 2 := by norm_num
          rw [h2]
          exact mul_le_mul (hC i) (pow_le_pow_right₀ (by norm_num) hi)
            (by positivity) (by exact_mod_cast Nat.zero_le C)
      _ = (A.card : ℤ) * ((C : ℤ) * (2 : ℤ) ^ L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℤ) * ((C : ℤ) * (2 : ℤ) ^ L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : A.card ≤ N := by
            calc A.card ≤ Finset.univ.card := Finset.card_filter_le _ _
              _ = N := by simp
          exact_mod_cast hcard
      _ = (N : ℤ) * (C : ℤ) * (2 : ℤ) ^ L := by ring
  -- So `|low| < 2 ^ H`.
  have hsizeZ : (N : ℤ) * (C : ℤ) * (2 : ℤ) ^ (L + 1) ≤ (2 : ℤ) ^ H := by
    have h := hsize
    have h' : ((N * C * 2 ^ (L + 1) : ℕ) : ℤ) ≤ ((2 ^ H : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    convert h' using 1 <;> ring
  have hlt : |low| < (2 : ℤ) ^ H := by
    have hpos : (0 : ℤ) < (2 : ℤ) ^ H := by positivity
    have h2low : 2 * |low| ≤ (2 : ℤ) ^ H := by
      calc 2 * |low| ≤ 2 * ((N : ℤ) * (C : ℤ) * (2 : ℤ) ^ L) :=
            by linarith [hbound]
        _ = (N : ℤ) * (C : ℤ) * (2 : ℤ) ^ (L + 1) := by
            rw [pow_succ]; ring
        _ ≤ (2 : ℤ) ^ H := hsizeZ
    linarith [abs_nonneg low]
  -- A multiple of `2 ^ H` with absolute value `< 2 ^ H` is zero.
  obtain ⟨k, hk⟩ := hlow_dvd
  by_contra hne
  have hkne : k ≠ 0 := by
    rintro rfl
    simp at hk
    exact hne hk
  have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
  have : (2 : ℤ) ^ H ≤ |low| := by
    rw [hk, abs_mul, abs_pow]
    have h2 : |(2 : ℤ)| = 2 := by norm_num
    rw [h2]
    calc (2 : ℤ) ^ H = (2 : ℤ) ^ H * 1 := by ring
      _ ≤ (2 : ℤ) ^ H * |k| :=
          mul_le_mul_of_nonneg_left hk1 (by positivity)
  linarith

/-- The size bound is essential: without it the low part need not vanish.
Here `8 * 2 ^ 0 + (-1) * 2 ^ 3 = 0` is divisible by every `2 ^ M`, there is
no exponent in `(0, 3)`, yet the low part at `L = 0` is `8 ≠ 0`; the size
bound `2 * 8 * 2 ^ 1 ≤ 2 ^ 3` indeed fails. -/
theorem size_bound_essential :
    ¬ (2 * 8 * 2 ^ (0 + 1) ≤ 2 ^ 3) ∧ (8 : ℤ) * 2 ^ 0 + (-1) * 2 ^ 3 = 0 ∧
      (8 : ℤ) * 2 ^ 0 ≠ 0 := by
  norm_num

end TwoAdicGapLemma
