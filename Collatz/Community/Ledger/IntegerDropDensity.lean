import Collatz.Community.Ledger.NonContractingDensity

/-!
# Most integers drop below themselves within `m` shortcut steps, with an explicit rate

With `j = odd m n` odd steps and `e = m - j` even steps among the first `m` shortcut steps,
`affine_upper` proves the sharp affine bound
`2^m * (T^[m] n + 1) ≤ 3^j * (n + 2^e)`.
Hence, if `2^m ≤ n` and `n ≤ T^[m] n`, then `2^(m-1) ≤ 3^j` (`rise_forces_odd`), and by
`243 < 256`, `8 j ≥ 5 (m - 1)`.
`card_rise`: among `n < 2^m N`, at most `2^m + N * 3^m / 2^⌈5(m-1)/8⌉` starts satisfy
`n ≤ T^[m] n`; that is a share below `2^m/(2^m N) + 1.95 * 0.973^m`.
-/

namespace CollatzConjecture.IntegerDropDensity

open Finset CollatzConjecture.ParityWordCount CollatzConjecture.NonContractingDensity

/-- Odd steps among the first `m` shortcut steps, counted recursively. -/
def oc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => oc m n + if T^[m] n % 2 = 1 then 1 else 0

theorem oc_eq_odd (m n : ℕ) : oc m n = odd m n := by
  induction m with
  | zero => simp [oc, odd, ones]
  | succ m ih =>
    simp only [oc, ih, odd, ones, card_filter]
    rw [Fin.sum_univ_castSucc]
    simp [word]

theorem oc_le (m n : ℕ) : oc m n ≤ m := by
  induction m with
  | zero => simp [oc]
  | succ m ih => simp only [oc]; split <;> omega

/-- Sharp affine bound: `2^m (T^m n + 1) ≤ 3^j (n + 2^(m-j))`. -/
theorem affine_upper (n : ℕ) : ∀ m,
    2 ^ m * (T^[m] n + 1) ≤ 3 ^ oc m n * (n + 2 ^ (m - oc m n)) := by
  intro m
  induction m with
  | zero => simp [oc]
  | succ m ih =>
    have hle := oc_le m n
    rw [Function.iterate_succ_apply']
    set x := T^[m] n
    set j := oc m n
    simp only [oc]
    by_cases hx : x % 2 = 1
    · have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
      rw [hT, if_pos hx]
      have e1 : m + 1 - (j + 1) = m - j := by omega
      rw [e1, pow_succ, pow_succ]
      have h3 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      calc 2 ^ m * 2 * ((3 * x + 1) / 2 + 1) = 2 ^ m * (2 * ((3 * x + 1) / 2) + 2) := by ring
        _ = 3 * (2 ^ m * (x + 1)) := by rw [h3]; ring
        _ ≤ 3 * (3 ^ j * (n + 2 ^ (m - j))) := Nat.mul_le_mul_left 3 ih
        _ = _ := by ring
    · have hT : T x = x / 2 := by unfold T; rw [if_pos (by omega)]
      rw [hT, if_neg hx, add_zero]
      have e1 : m + 1 - j = (m - j) + 1 := by omega
      rw [e1, pow_succ, pow_succ]
      have h2 : 2 * (x / 2) = x := by omega
      calc 2 ^ m * 2 * (x / 2 + 1) = 2 ^ m * (x + 2) := by rw [mul_assoc, mul_add, h2]; ring
        _ ≤ 2 ^ m * (x + 1) + 2 ^ m := by ring_nf; omega
        _ ≤ 3 ^ j * (n + 2 ^ (m - j)) + 3 ^ j * 2 ^ (m - j) := by
            apply Nat.add_le_add ih
            calc 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add]; congr 1; omega
              _ ≤ 3 ^ j * 2 ^ (m - j) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
        _ = 3 ^ j * (n + 2 ^ (m - j) * 2) := by ring

/-- A start `n ≥ 2^m` that has not dropped after `m` steps has `2^(m-1) ≤ 3^(odd m n)`. -/
theorem rise_forces_odd {m n : ℕ} (hn : 2 ^ m ≤ n) (hr : n ≤ T^[m] n) :
    2 ^ (m - 1) ≤ 3 ^ odd m n := by
  rw [← oc_eq_odd]
  have h := affine_upper n m
  have hle := oc_le m n
  have hpow : 2 ^ (m - oc m n) ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn
  have h1 : 2 ^ m * (n + 1) ≤ 3 ^ oc m n * (2 * n) := by
    calc 2 ^ m * (n + 1) ≤ 2 ^ m * (T^[m] n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := h
      _ ≤ 3 ^ oc m n * (2 * n) := Nat.mul_le_mul_left _ (by omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.one_le_pow _ _ (by norm_num)
  · have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    by_contra hc
    push_neg at hc
    have : 3 ^ oc m n * (2 * n) < 2 ^ m * (n + 1) := by
      rw [h2]
      calc 3 ^ oc m n * (2 * n) = 2 * (3 ^ oc m n * n) := by ring
        _ < 2 * (2 ^ (m - 1) * n) + 2 * 2 ^ (m - 1) := by
            have := Nat.mul_le_mul_right n (le_of_lt hc)
            have hp : 0 < 2 ^ (m - 1) := by positivity
            omega
        _ = 2 * 2 ^ (m - 1) * (n + 1) := by ring
    omega

/-- Same `243 < 256` estimate with `m - 1`. -/
theorem card_rise_words (m : ℕ) :
    (univ.filter (fun w : Fin m → Bool => 2 ^ (m - 1) ≤ 3 ^ ones w)).card
      * 2 ^ ((5 * (m - 1) + 7) / 8) ≤ 3 ^ m := by
  rw [← sum_two_pow_ones m, card_eq_sum_ones, sum_mul]
  calc ∑ w ∈ univ.filter (fun w : Fin m → Bool => 2 ^ (m - 1) ≤ 3 ^ ones w),
        1 * 2 ^ ((5 * (m - 1) + 7) / 8)
      ≤ ∑ w ∈ univ.filter (fun w : Fin m → Bool => 2 ^ (m - 1) ≤ 3 ^ ones w), 2 ^ ones w := by
        apply sum_le_sum
        intro w hw
        simp only [mem_filter] at hw
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (five_eighths hw.2)
    _ ≤ ∑ w : Fin m → Bool, 2 ^ ones w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- Explicit-rate integer drop: among `n < 2^m N`, the starts with `n ≤ T^[m] n` number at
most `2^m + N * 3^m / 2^⌈5(m-1)/8⌉` (stated multiplicatively). -/
theorem card_rise (m N : ℕ) :
    ((range (2 ^ m * N)).filter (fun n => n ≤ T^[m] n)).card * 2 ^ ((5 * (m - 1) + 7) / 8)
      ≤ (2 ^ m + N * 3 ^ m / 2 ^ ((5 * (m - 1) + 7) / 8) + 1) * 2 ^ ((5 * (m - 1) + 7) / 8) := by
  set c := 2 ^ ((5 * (m - 1) + 7) / 8)
  have hc : 0 < c := by positivity
  have hsplit : (range (2 ^ m * N)).filter (fun n => n ≤ T^[m] n) ⊆
      range (2 ^ m) ∪ (range (2 ^ m * N)).filter (fun n => 2 ^ (m - 1) ≤ 3 ^ odd m n) := by
    intro n hn
    simp only [mem_filter, mem_range, mem_union] at hn ⊢
    by_cases h : n < 2 ^ m
    · exact Or.inl h
    · exact Or.inr ⟨hn.1, rise_forces_odd (by omega) hn.2⟩
  have hB : ((range (2 ^ m * N)).filter (fun n => 2 ^ (m - 1) ≤ 3 ^ odd m n)).card * c
      ≤ N * 3 ^ m := by
    have := card_filter_range_mul m N (fun w => 2 ^ (m - 1) ≤ 3 ^ ones w)
    have h2 := Nat.mul_le_mul_left N (card_rise_words m)
    rw [← mul_assoc, ← this] at h2
    exact h2
  have hB' : ((range (2 ^ m * N)).filter (fun n => 2 ^ (m - 1) ≤ 3 ^ odd m n)).card
      ≤ N * 3 ^ m / c := (Nat.le_div_iff_mul_le hc).mpr hB
  apply Nat.mul_le_mul_right
  calc _ ≤ (range (2 ^ m) ∪ (range (2 ^ m * N)).filter
          (fun n => 2 ^ (m - 1) ≤ 3 ^ odd m n)).card := card_le_card hsplit
    _ ≤ (range (2 ^ m)).card + _ := card_union_le _ _
    _ ≤ 2 ^ m + N * 3 ^ m / c + 1 := by rw [card_range]; omega

/-- Non-vacuity: `T^[10] 27 = 182`, so `27` has not dropped after 10 steps, while `T^[2] 4 = 1`. -/
example : 27 ≤ T^[10] 27 ∧ T^[2] 4 < 4 := by decide

end CollatzConjecture.IntegerDropDensity
