import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.ExitLandingCount

/-! # Smaller-start mergers on a set of natural density one

The classical density-one descent statement (Terras, Everett) in the vocabulary of
the ledger. If the first `5m` shortcut steps of `n` contain at most `3m` odd inputs
and `n ≥ 7·27^m`, then `shortcutStep^[5m] n < n`, so `n` meets the orbit of a smaller
start. The exact binary moment of the odd-input count bounds the remaining starts.
Nothing here concerns an individual start of the remaining residue family.
-/

namespace CollatzConjecture
namespace DescentDensity

open Function Finset

/-- An affine upper bound for every shortcut iterate. -/
theorem two_pow_mul_shortcutIterate_le (h n : ℕ) :
    2 ^ h * shortcutStep^[h] n ≤ shortcutSlope h n * (n + 2 ^ h) := by
  induction h generalizing n with
  | zero => simp [shortcutSlope]
  | succ h ih =>
    rw [iterate_succ_apply, shortcutSlope]
    have hi := ih (shortcutStep n)
    by_cases he : Even n
    · have hs : 2 * shortcutStep n = n := by
        unfold shortcutStep
        rw [ite_eq_left he]
        have he' := he
        rw [Nat.even_iff] at he'
        omega
      rw [ite_eq_left he, one_mul]
      calc 2 ^ (h + 1) * shortcutStep^[h] (shortcutStep n)
          = 2 * (2 ^ h * shortcutStep^[h] (shortcutStep n)) := by ring
        _ ≤ 2 * (shortcutSlope h (shortcutStep n) * (shortcutStep n + 2 ^ h)) :=
            Nat.mul_le_mul_left 2 hi
        _ = shortcutSlope h (shortcutStep n) * (2 * shortcutStep n + 2 ^ (h + 1)) := by ring
        _ = shortcutSlope h (shortcutStep n) * (n + 2 ^ (h + 1)) := by rw [hs]
    · have hs : 2 * shortcutStep n = 3 * n + 1 := by
        unfold shortcutStep
        rw [ite_eq_right he]
        have he' := he
        rw [Nat.even_iff] at he'
        omega
      rw [ite_eq_right he]
      have hp : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
      calc 2 ^ (h + 1) * shortcutStep^[h] (shortcutStep n)
          = 2 * (2 ^ h * shortcutStep^[h] (shortcutStep n)) := by ring
        _ ≤ 2 * (shortcutSlope h (shortcutStep n) * (shortcutStep n + 2 ^ h)) :=
            Nat.mul_le_mul_left 2 hi
        _ = shortcutSlope h (shortcutStep n) * (2 * shortcutStep n + 2 ^ (h + 1)) := by ring
        _ = shortcutSlope h (shortcutStep n) * (3 * n + 1 + 2 ^ (h + 1)) := by rw [hs]
        _ ≤ shortcutSlope h (shortcutStep n) * (3 * (n + 2 ^ (h + 1))) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 3 * shortcutSlope h (shortcutStep n) * (n + 2 ^ (h + 1)) := by ring

theorem seven_mul_pow_lt (m : ℕ) (hm : 1 ≤ m) : 7 * 27 ^ m < 6 * 32 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    omega

/-- At most `3m` odd inputs among the first `5m` shortcut steps force a strict descent
at clock `5m` for every start `n ≥ 7·27^m`. -/
theorem shortcutIterate_lt_of_oddCount_le {m n : ℕ} (hm : 1 ≤ m)
    (hc : shortcutOddCount (5 * m) n ≤ 3 * m) (hn : 7 * 27 ^ m ≤ n) :
    shortcutStep^[5 * m] n < n := by
  have hb := two_pow_mul_shortcutIterate_le (5 * m) n
  rw [shortcutSlope_eq_three_pow] at hb
  have h3 : 3 ^ shortcutOddCount (5 * m) n ≤ 27 ^ m := by
    calc 3 ^ shortcutOddCount (5 * m) n ≤ 3 ^ (3 * m) := Nat.pow_le_pow_right (by norm_num) hc
      _ = 27 ^ m := by rw [pow_mul]; norm_num
  have h2 : 2 ^ (5 * m) = 32 ^ m := by rw [pow_mul]; norm_num
  rw [h2] at hb
  have hb' : 32 ^ m * shortcutStep^[5 * m] n ≤ 27 ^ m * (n + 32 ^ m) :=
    hb.trans (Nat.mul_le_mul_right _ h3)
  have h6 := seven_mul_pow_lt m hm
  have ha : 0 < 27 ^ m := by positivity
  obtain ⟨d, hd⟩ : ∃ d, 32 ^ m = 27 ^ m + d := ⟨32 ^ m - 27 ^ m, by omega⟩
  have hkey : 27 ^ m * (n + 32 ^ m) < 32 ^ m * n := by
    rw [hd]
    have hlt : 27 ^ m + 1 ≤ 6 * d := by omega
    have e1 : d * (7 * 27 ^ m) ≤ d * n := Nat.mul_le_mul_left d hn
    have e2 : 27 ^ m * (27 ^ m + 1) ≤ 27 ^ m * (6 * d) := Nat.mul_le_mul_left _ hlt
    have r1 : 27 ^ m * (n + (27 ^ m + d)) = 27 ^ m * n + 27 ^ m * 27 ^ m + 27 ^ m * d := by ring
    have r2 : (27 ^ m + d) * n = 27 ^ m * n + d * n := by ring
    have r3 : d * (7 * 27 ^ m) = 7 * (27 ^ m * d) := by ring
    have r4 : 27 ^ m * (27 ^ m + 1) = 27 ^ m * 27 ^ m + 27 ^ m := by ring
    have r5 : 27 ^ m * (6 * d) = 6 * (27 ^ m * d) := by ring
    rw [r1, r2]
    omega
  exact Nat.lt_of_mul_lt_mul_left (hb'.trans_lt hkey)

/-- The same hypothesis gives a smaller-start merger, with smaller start
`shortcutStep^[5m] n`. -/
theorem meetsSmaller_of_oddCount_le {m n : ℕ} (hm : 1 ≤ m)
    (hc : shortcutOddCount (5 * m) n ≤ 3 * m) (hn : 7 * 27 ^ m ≤ n) : MeetsSmaller n := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (5 * m) n
  refine ⟨shortcutStep^[5 * m] n, i, 0, ?_, shortcutIterate_lt_of_oddCount_le hm hc hn, hi⟩
  rw [← hi]
  exact iterate_collatzStep_pos hpos i

/-- Starts below an arbitrary cutoff with more than `3m` odd inputs among the first
`5m` shortcut steps. -/
theorem card_high_oddCount_le (m N : ℕ) :
    (((range N).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card : ℝ)
      ≤ ((N : ℝ) + 2 ^ (5 * m)) * (3125 / 3456 : ℝ) ^ m := by
  obtain ⟨B, hB⟩ : ∃ B, B = N / 2 ^ (5 * m) + 1 := ⟨_, rfl⟩
  have hp : 0 < 2 ^ (5 * m) := by positivity
  have hN : N ≤ 2 ^ (5 * m) * B := by
    rw [hB, Nat.mul_succ]
    have := Nat.div_add_mod N (2 ^ (5 * m))
    have := Nat.mod_lt N hp
    omega
  have hB' : 2 ^ (5 * m) * B ≤ N + 2 ^ (5 * m) := by
    rw [hB, Nat.mul_succ]
    have := Nat.mul_div_le N (2 ^ (5 * m))
    omega
  let a : ℝ := 3 / 2
  have ha : 1 ≤ a := by norm_num [a]
  have hpa : 0 < a ^ (3 * m) := by dsimp [a]; positivity
  have hkey : (1 + a) ^ (5 * m) = (2 : ℝ) ^ (5 * m) * (3125 / 3456 : ℝ) ^ m * a ^ (3 * m) := by
    simp only [a, pow_mul, ← mul_pow]
    norm_num
  have hcard : (((range N).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card : ℝ)
      ≤ (B : ℝ) * ((2 : ℝ) ^ (5 * m) * (3125 / 3456 : ℝ) ^ m) := by
    apply le_of_mul_le_mul_right _ hpa
    calc (((range N).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card : ℝ) * a ^ (3 * m)
        = ∑ n ∈ (range N).filter (fun n => 3 * m < shortcutOddCount (5 * m) n), a ^ (3 * m) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (range N).filter (fun n => 3 * m < shortcutOddCount (5 * m) n),
            a ^ shortcutOddCount (5 * m) n := by
          apply sum_le_sum
          intro n hn
          exact pow_le_pow_right₀ ha (mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ range (2 ^ (5 * m) * B), a ^ shortcutOddCount (5 * m) n :=
          sum_le_sum_of_subset_of_nonneg
            (fun n hn => mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hn).1) hN))
            (fun _ _ _ => by positivity)
      _ = (B : ℝ) * (1 + a) ^ (5 * m) := by
          rw [sum_shortcutOddCount_pow_dyadic, nsmul_eq_mul]
      _ = (B : ℝ) * ((2 : ℝ) ^ (5 * m) * (3125 / 3456 : ℝ) ^ m) * a ^ (3 * m) := by
          rw [hkey]; ring
  have hcast : ((B : ℝ)) * (2 : ℝ) ^ (5 * m) ≤ (N : ℝ) + 2 ^ (5 * m) := by
    have : ((2 ^ (5 * m) * B : ℕ) : ℝ) ≤ ((N + 2 ^ (5 * m) : ℕ) : ℝ) := by exact_mod_cast hB'
    push_cast at this
    linarith
  calc (((range N).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card : ℝ)
      ≤ (B : ℝ) * ((2 : ℝ) ^ (5 * m) * (3125 / 3456 : ℝ) ^ m) := hcard
    _ = ((B : ℝ) * (2 : ℝ) ^ (5 * m)) * (3125 / 3456 : ℝ) ^ m := by ring
    _ ≤ ((N : ℝ) + 2 ^ (5 * m)) * (3125 / 3456 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hcast (by positivity)

theorem card_filter_not_meetsSmaller_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ)
    (inst : DecidablePred fun j : ℕ => ¬MeetsSmaller (j + 1)) :
    ((@Finset.filter ℕ (fun j => ¬MeetsSmaller (j + 1)) inst (range N)).card : ℝ)
      ≤ 7 * 27 ^ m + ((N : ℝ) + 1 + 2 ^ (5 * m)) * (3125 / 3456 : ℝ) ^ m := by
  have hsub : @Finset.filter ℕ (fun j => ¬MeetsSmaller (j + 1)) inst (range N) ⊆
      range (7 * 27 ^ m) ∪
        (range N).filter (fun j => 3 * m < shortcutOddCount (5 * m) (j + 1)) := by
    intro j hj
    rw [mem_filter] at hj
    rw [mem_union, mem_range, mem_filter]
    by_cases h1 : j + 1 < 7 * 27 ^ m
    · left; omega
    · right
      refine ⟨hj.1, ?_⟩
      by_contra hc
      exact hj.2 (meetsSmaller_of_oddCount_le hm (by omega) (by omega))
  have hshift : ((range N).filter (fun j => 3 * m < shortcutOddCount (5 * m) (j + 1))).card ≤
      ((range (N + 1)).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card := by
    apply card_le_card_of_injOn (fun j => j + 1)
    · intro j hj
      have h1 := mem_filter.mp hj
      have h2 : j < N := mem_range.mp h1.1
      have h3 : j + 1 < N + 1 := by omega
      exact mem_filter.mpr ⟨mem_range.mpr h3, h1.2⟩
    · intro x _ y _ hxy
      have : x + 1 = y + 1 := hxy
      omega
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at h1
  have h2 := card_high_oddCount_le m (N + 1)
  have h1' : ((@Finset.filter ℕ (fun j => ¬MeetsSmaller (j + 1)) inst (range N)).card : ℝ) ≤
      7 * 27 ^ m +
        (((range (N + 1)).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card : ℝ) := by
    have : (@Finset.filter ℕ (fun j => ¬MeetsSmaller (j + 1)) inst (range N)).card ≤
        7 * 27 ^ m + ((range (N + 1)).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card := by
      omega
    exact_mod_cast this
  push_cast at h2
  linarith

/-- For every `m ≥ 1`, the number of starts `1 ≤ n ≤ N` without a smaller-start merger
is at most `7·27^m + (N + 1 + 2^(5m))·(3125/3456)^m`. -/
theorem notMeetsSmaller_fraction_mul_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    positiveStartsFraction (fun n => ¬MeetsSmaller n) N * N
      ≤ 7 * 27 ^ m + ((N : ℝ) + 1 + 2 ^ (5 * m)) * (3125 / 3456 : ℝ) ^ m := by
  unfold positiveStartsFraction
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, mul_zero]
    positivity
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [div_mul_cancel₀ _ hN0]
    exact card_filter_not_meetsSmaller_le hm N _

theorem eventually_notMeetsSmaller_fraction_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, positiveStartsFraction (fun n => ¬MeetsSmaller n) N ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (3125 / 3456 : ℝ) < 1)
  have hρ : (3125 / 3456 : ℝ) ^ (k + 1) ≤ ε / 2 := by
    have : (3125 / 3456 : ℝ) ^ (k + 1) ≤ (3125 / 3456 : ℝ) ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 7 * 27 ^ (k + 1) +
      (1 + 2 ^ (5 * (k + 1))) * (3125 / 3456 : ℝ) ^ (k + 1) := ⟨_, rfl⟩
  refine ⟨⌈2 * C / ε⌉₊ + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 := notMeetsSmaller_fraction_mul_le (m := k + 1) (by omega) N
  have hceil : 2 * C / ε ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * C / ε⌉₊ ≤ N))
  have hC2 : 2 * C ≤ N * ε := (div_le_iff₀ hε).mp hceil
  have hNρ : (N : ℝ) * (3125 / 3456 : ℝ) ^ (k + 1) ≤ N * (ε / 2) :=
    mul_le_mul_of_nonneg_left hρ hNpos.le
  have h2 : positiveStartsFraction (fun n => ¬MeetsSmaller n) N * N ≤ ε * N := by
    calc positiveStartsFraction (fun n => ¬MeetsSmaller n) N * N
        ≤ 7 * 27 ^ (k + 1) + ((N : ℝ) + 1 + 2 ^ (5 * (k + 1))) *
            (3125 / 3456 : ℝ) ^ (k + 1) := h1
      _ = C + N * (3125 / 3456 : ℝ) ^ (k + 1) := by rw [hC]; ring
      _ ≤ ε * N := by linarith
  exact le_of_mul_le_mul_right h2 hNpos

/-- The starts without a smaller-start merger have natural density zero. -/
theorem tendsto_notMeetsSmaller_fraction :
    Filter.Tendsto (positiveStartsFraction (fun n => ¬MeetsSmaller n)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, h⟩ := eventually_notMeetsSmaller_fraction_le (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hnn : 0 ≤ positiveStartsFraction (fun n => ¬MeetsSmaller n) N := by
    unfold positiveStartsFraction
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [h N hN]

/-- The starts with a smaller-start merger have natural density one. -/
theorem tendsto_meetsSmaller_fraction :
    Filter.Tendsto (positiveStartsFraction MeetsSmaller) Filter.atTop (nhds 1) := by
  have h := (tendsto_const_nhds :
    Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1)).sub
      tendsto_notMeetsSmaller_fraction
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have := positiveStartsFraction_not_add MeetsSmaller (N := N) (by omega)
  linarith

end DescentDensity
end CollatzConjecture
