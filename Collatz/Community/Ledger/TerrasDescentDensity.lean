import Collatz.Community.Ledger.DescentDensityOne

/-! # Terras's theorem: almost every start has a finite stopping time

The classical almost-all descent theorem of R. Terras, *A stopping time problem on the
positive integers*, Acta Arith. 30 (1976) 241–252, and C. J. Everett, *Iteration of the
number-theoretic function f(2n) = n, f(2n+1) = 3n+2*, Adv. Math. 25 (1977) 42–45:
the positive starts `n` with some shortcut iterate below `n` (finite stopping time) have
natural density one, stated with the ledger's `positiveStartsFraction`.

All of the mathematics is in `DescentDensityOne.lean` (svenullrich, via Fable 5.2):
`shortcutIterate_lt_of_oddCount_le` (at most `3m` odd inputs among the first `5m` shortcut
steps and `n ≥ 7·27^m` force `shortcutStep^[5m] n < n`) and `card_high_oddCount_le` (the
binary-moment count of the remaining starts). That file exports the density statement only
for the weaker `MeetsSmaller`; here the same counting is rerun, following its proof, for an
arbitrary predicate implied by the clocked descent, and then specialized to the finite
stopping time. Nothing here concerns an individual start.
-/

namespace CollatzConjecture
namespace TerrasDescentDensity

open Function Finset DescentDensity

/-- Starts in `[1, N]` failing any predicate implied by the clocked descent are counted by
the bound of `DescentDensityOne` (proof adapted from `card_filter_not_meetsSmaller_le`). -/
theorem card_filter_not_le (P : ℕ → Prop)
    (hP : ∀ {m n : ℕ}, 1 ≤ m → shortcutOddCount (5 * m) n ≤ 3 * m → 7 * 27 ^ m ≤ n → P n)
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (inst : DecidablePred fun j : ℕ => ¬P (j + 1)) :
    ((@Finset.filter ℕ (fun j => ¬P (j + 1)) inst (range N)).card : ℝ)
      ≤ 7 * 27 ^ m + ((N : ℝ) + 1 + 2 ^ (5 * m)) * (3125 / 3456 : ℝ) ^ m := by
  have hsub : @Finset.filter ℕ (fun j => ¬P (j + 1)) inst (range N) ⊆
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
      exact hj.2 (hP hm (by omega) (by omega))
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
  have h1' : ((@Finset.filter ℕ (fun j => ¬P (j + 1)) inst (range N)).card : ℝ) ≤
      7 * 27 ^ m +
        (((range (N + 1)).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card : ℝ) := by
    have : (@Finset.filter ℕ (fun j => ¬P (j + 1)) inst (range N)).card ≤
        7 * 27 ^ m + ((range (N + 1)).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card := by
      omega
    exact_mod_cast this
  push_cast at h2
  linarith

theorem not_fraction_mul_le (P : ℕ → Prop)
    (hP : ∀ {m n : ℕ}, 1 ≤ m → shortcutOddCount (5 * m) n ≤ 3 * m → 7 * 27 ^ m ≤ n → P n)
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    positiveStartsFraction (fun n => ¬P n) N * N
      ≤ 7 * 27 ^ m + ((N : ℝ) + 1 + 2 ^ (5 * m)) * (3125 / 3456 : ℝ) ^ m := by
  unfold positiveStartsFraction
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, mul_zero]
    positivity
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [div_mul_cancel₀ _ hN0]
    exact card_filter_not_le P hP hm N _

theorem eventually_not_fraction_le (P : ℕ → Prop)
    (hP : ∀ {m n : ℕ}, 1 ≤ m → shortcutOddCount (5 * m) n ≤ 3 * m → 7 * 27 ^ m ≤ n → P n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, positiveStartsFraction (fun n => ¬P n) N ≤ ε := by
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
  have h1 := not_fraction_mul_le P hP (m := k + 1) (by omega) N
  have hceil : 2 * C / ε ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * C / ε⌉₊ ≤ N))
  have hC2 : 2 * C ≤ N * ε := (div_le_iff₀ hε).mp hceil
  have hNρ : (N : ℝ) * (3125 / 3456 : ℝ) ^ (k + 1) ≤ N * (ε / 2) :=
    mul_le_mul_of_nonneg_left hρ hNpos.le
  have h2 : positiveStartsFraction (fun n => ¬P n) N * N ≤ ε * N := by
    calc positiveStartsFraction (fun n => ¬P n) N * N
        ≤ 7 * 27 ^ (k + 1) + ((N : ℝ) + 1 + 2 ^ (5 * (k + 1))) *
            (3125 / 3456 : ℝ) ^ (k + 1) := h1
      _ = C + N * (3125 / 3456 : ℝ) ^ (k + 1) := by rw [hC]; ring
      _ ≤ ε * N := by linarith
  exact le_of_mul_le_mul_right h2 hNpos

/-- Any predicate implied by the clocked descent of `DescentDensityOne` holds on a set of
positive starts of natural density one. -/
theorem tendsto_fraction_of_clocked_descent (P : ℕ → Prop)
    (hP : ∀ {m n : ℕ}, 1 ≤ m → shortcutOddCount (5 * m) n ≤ 3 * m → 7 * 27 ^ m ≤ n → P n) :
    Filter.Tendsto (positiveStartsFraction P) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (positiveStartsFraction (fun n => ¬P n)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, h⟩ := eventually_not_fraction_le P hP (half_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩
    have hnn : 0 ≤ positiveStartsFraction (fun n => ¬P n) N := by
      unfold positiveStartsFraction
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith [h N hN]
  have h := (tendsto_const_nhds :
    Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1)).sub h0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have := positiveStartsFraction_not_add P (N := N) (by omega)
  linarith

/-- **Terras 1976** (also Everett 1977): the positive starts `n` with finite stopping time,
`∃ k, shortcutStep^[k] n < n`, have natural density one. -/
theorem terras1976_finite_stopping_time_density_one :
    Filter.Tendsto (positiveStartsFraction fun n => ∃ k, shortcutStep^[k] n < n)
      Filter.atTop (nhds 1) :=
  tendsto_fraction_of_clocked_descent _
    (fun hm hc hn => ⟨_, shortcutIterate_lt_of_oddCount_le hm hc hn⟩)

/-- The clocked form: almost every positive start descends at some clock of the form `5m`. -/
theorem clocked_descent_density_one :
    Filter.Tendsto (positiveStartsFraction fun n => ∃ m, 1 ≤ m ∧ shortcutStep^[5 * m] n < n)
      Filter.atTop (nhds 1) :=
  tendsto_fraction_of_clocked_descent _
    (fun hm hc hn => ⟨_, hm, shortcutIterate_lt_of_oddCount_le hm hc hn⟩)

end TerrasDescentDensity
end CollatzConjecture
