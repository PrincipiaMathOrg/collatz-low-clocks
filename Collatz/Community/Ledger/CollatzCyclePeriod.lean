import Mathlib
import Collatz.Community.Ledger.OpenStepsAboveTenMillion
import Collatz.Community.Ledger.CycleOddStepsTenMillion
import Collatz.Community.Ledger.CycleShortPeriod1538

/-! # No nontrivial `collatzStep` cycle of period at most 28294

The product bound run directly on `collatzStep`: along a lap `x_i = collatzStep^i n` (`i < p`) with
`o` odd points and `p - o` even points, `2^(1-b) · c(x) · m^b ≤ (3m+1)^b · x` (`b = x mod 2`), so a
cycle with every point `≥ m` has `2^(p-o) m^o ≤ (3m+1)^o` (`cycle_pow_le`), and with every point
`≤ M` it has `(3M+1)^o ≤ 2^(p-o) M^o` (`pow_le_cycle`), hence `3^o < 2^(p-o)`.

A nontrivial cycle lies above `10^7` (`OpenStepsAboveTenMillion.collatz_gt`). With `k = p - o`:
`k ≤ 17348` is excluded by the period certificates (`numeric_all`, which transfers the
certificates of `CycleShortPeriodThousand`, `…1538`, `…Million`, `…TenMillion` to `m = 10^7 + 1`),
and `k ≥ 17349` forces `o ≤ 10945`, excluded by `CycleOddStepsTenMillion.numeric`. So every
positive periodic point of period `0 < p ≤ 28294` is `1`, `2` or `4` (`periodic_point`). The test
first allows `p = 28295` (`k = 17349`, `o = 10946`). -/

namespace CollatzConjecture.CollatzCyclePeriod


open CollatzConjecture Finset

theorem step_le (x m : ℕ) (hm : m ≤ x) :
    2 ^ (1 - x % 2) * collatzStep x * m ^ (x % 2) ≤ (3 * m + 1) ^ (x % 2) * x := by
  rcases Nat.even_or_odd x with h | h
  · have h2 : x % 2 = 0 := Nat.even_iff.mp h
    simp only [collatzStep, h, if_true, h2, pow_zero, mul_one, one_mul, Nat.sub_zero, pow_one]
    omega
  · have h2 : x % 2 = 1 := Nat.odd_iff.mp h
    have hne : ¬ Even x := Nat.not_even_iff_odd.mpr h
    simp only [collatzStep, hne, if_false, h2, pow_one, Nat.sub_self, pow_zero, one_mul]
    nlinarith

theorem step_ge (x M : ℕ) (hM : x ≤ M) :
    (3 * M + 1) ^ (x % 2) * x ≤ 2 ^ (1 - x % 2) * collatzStep x * M ^ (x % 2) := by
  rcases Nat.even_or_odd x with h | h
  · have h2 : x % 2 = 0 := Nat.even_iff.mp h
    simp only [collatzStep, h, if_true, h2, pow_zero, mul_one, one_mul, Nat.sub_zero, pow_one]
    omega
  · have h2 : x % 2 = 1 := Nat.odd_iff.mp h
    have hne : ¬ Even x := Nat.not_even_iff_odd.mpr h
    simp only [collatzStep, hne, if_false, h2, pow_one, Nat.sub_self, pow_zero, one_mul]
    nlinarith

/-- Number of even points in the first `j` steps. -/
abbrev evens (n j : ℕ) : ℕ := ∑ i ∈ range j, (1 - collatzStep^[i] n % 2)

/-- Number of odd points in the first `j` steps. -/
abbrev odds (n j : ℕ) : ℕ := ∑ i ∈ range j, collatzStep^[i] n % 2

theorem evens_add_odds (n j : ℕ) : evens n j + odds n j = j := by
  have h : ∀ i, 1 - collatzStep^[i] n % 2 + collatzStep^[i] n % 2 = 1 := fun i => by omega
  rw [evens, odds, ← sum_add_distrib, sum_congr rfl (fun i _ => h i)]
  simp

theorem prod_le (n m : ℕ) (hm : ∀ i, m ≤ collatzStep^[i] n) : ∀ j,
    2 ^ evens n j * (∏ i ∈ range j, collatzStep^[i + 1] n) * m ^ odds n j ≤
      (3 * m + 1) ^ odds n j * ∏ i ∈ range j, collatzStep^[i] n
  | 0 => by simp [evens, odds]
  | j + 1 => by
    have ih := prod_le n m hm j
    have hs := step_le (collatzStep^[j] n) m (hm j)
    rw [← Function.iterate_succ_apply' collatzStep j n] at hs
    simp only [evens, odds, prod_range_succ, sum_range_succ, pow_add] at ih ⊢
    calc 2 ^ (∑ i ∈ range j, (1 - collatzStep^[i] n % 2)) * 2 ^ (1 - collatzStep^[j] n % 2) *
          ((∏ i ∈ range j, collatzStep^[i + 1] n) * collatzStep^[j + 1] n) *
          (m ^ (∑ i ∈ range j, collatzStep^[i] n % 2) * m ^ (collatzStep^[j] n % 2))
        = (2 ^ (∑ i ∈ range j, (1 - collatzStep^[i] n % 2)) *
            (∏ i ∈ range j, collatzStep^[i + 1] n) * m ^ (∑ i ∈ range j, collatzStep^[i] n % 2)) *
          (2 ^ (1 - collatzStep^[j] n % 2) * collatzStep^[j + 1] n *
            m ^ (collatzStep^[j] n % 2)) := by ring
      _ ≤ ((3 * m + 1) ^ (∑ i ∈ range j, collatzStep^[i] n % 2) *
            ∏ i ∈ range j, collatzStep^[i] n) *
          ((3 * m + 1) ^ (collatzStep^[j] n % 2) * collatzStep^[j] n) := Nat.mul_le_mul ih hs
      _ = _ := by ring

theorem prod_ge (n M : ℕ) (hM : ∀ i, collatzStep^[i] n ≤ M) : ∀ j,
    (3 * M + 1) ^ odds n j * ∏ i ∈ range j, collatzStep^[i] n ≤
      2 ^ evens n j * (∏ i ∈ range j, collatzStep^[i + 1] n) * M ^ odds n j
  | 0 => by simp [evens, odds]
  | j + 1 => by
    have ih := prod_ge n M hM j
    have hs := step_ge (collatzStep^[j] n) M (hM j)
    rw [← Function.iterate_succ_apply' collatzStep j n] at hs
    simp only [evens, odds, prod_range_succ, sum_range_succ, pow_add] at ih ⊢
    calc (3 * M + 1) ^ (∑ i ∈ range j, collatzStep^[i] n % 2) *
          (3 * M + 1) ^ (collatzStep^[j] n % 2) *
          ((∏ i ∈ range j, collatzStep^[i] n) * collatzStep^[j] n)
        = ((3 * M + 1) ^ (∑ i ∈ range j, collatzStep^[i] n % 2) *
            ∏ i ∈ range j, collatzStep^[i] n) *
          ((3 * M + 1) ^ (collatzStep^[j] n % 2) * collatzStep^[j] n) := by ring
      _ ≤ (2 ^ (∑ i ∈ range j, (1 - collatzStep^[i] n % 2)) *
            (∏ i ∈ range j, collatzStep^[i + 1] n) * M ^ (∑ i ∈ range j, collatzStep^[i] n % 2)) *
          (2 ^ (1 - collatzStep^[j] n % 2) * collatzStep^[j + 1] n *
            M ^ (collatzStep^[j] n % 2)) := Nat.mul_le_mul ih hs
      _ = _ := by ring

theorem shift {n p : ℕ} (hn : 0 < n) (hc : collatzStep^[p] n = n) :
    ∏ i ∈ range p, collatzStep^[i + 1] n = ∏ i ∈ range p, collatzStep^[i] n := by
  have h1 := prod_range_succ (fun i => collatzStep^[i] n) p
  have h2 := prod_range_succ' (fun i => collatzStep^[i] n) p
  rw [h1, hc] at h2
  simp only [Function.iterate_zero, id] at h2
  exact (Nat.eq_of_mul_eq_mul_right hn (by simpa using h2)).symm

theorem cycle_pow_le {n p m : ℕ} (hn : 0 < n) (hc : collatzStep^[p] n = n)
    (hm : ∀ i, m ≤ collatzStep^[i] n) :
    2 ^ evens n p * m ^ odds n p ≤ (3 * m + 1) ^ odds n p := by
  have hP : 0 < ∏ i ∈ range p, collatzStep^[i] n :=
    prod_pos fun i _ => iterate_collatzStep_pos hn i
  have h := prod_le n m hm p
  rw [shift hn hc] at h
  have e : 2 ^ evens n p * (∏ i ∈ range p, collatzStep^[i] n) * m ^ odds n p =
      (2 ^ evens n p * m ^ odds n p) * ∏ i ∈ range p, collatzStep^[i] n := by ring
  rw [e] at h
  exact Nat.le_of_mul_le_mul_right h hP

theorem pow_le_cycle {n p M : ℕ} (hn : 0 < n) (hc : collatzStep^[p] n = n)
    (hM : ∀ i, collatzStep^[i] n ≤ M) :
    (3 * M + 1) ^ odds n p ≤ 2 ^ evens n p * M ^ odds n p := by
  have hP : 0 < ∏ i ∈ range p, collatzStep^[i] n :=
    prod_pos fun i _ => iterate_collatzStep_pos hn i
  have h := prod_ge n M hM p
  rw [shift hn hc] at h
  have e : 2 ^ evens n p * (∏ i ∈ range p, collatzStep^[i] n) * M ^ odds n p =
      (2 ^ evens n p * M ^ odds n p) * ∏ i ∈ range p, collatzStep^[i] n := by ring
  rw [e] at h
  exact Nat.le_of_mul_le_mul_right h hP

/-- Transfer of a period certificate at `B + 1 ≤ 10^7 + 1` to `m = 10^7 + 1`. -/
theorem transfer {k e E B : ℕ} (hB : B ≤ 10000000) (hE : e ≤ E)
    (hnum : (3 * (B + 1) + 1) ^ E < 2 ^ k * (B + 1) ^ E) :
    (3 * 10000001 + 1) ^ e < 2 ^ k * 10000001 ^ e := by
  have h1 := CycleShortPeriodThousand.pow_mono hE hnum
  by_contra hc
  push_neg at hc
  have := CycleShortPeriod.bound_mono (x := 10000001) (y := B + 1) (by omega) (by norm_num) hc
  exact absurd h1 (not_lt.2 this)

theorem e_le {k e : ℕ} (h3 : 3 ^ e < 2 ^ k) (hup : 2 ^ k ≤ 3 ^ (CycleShortPeriodThousand.E k + 1)) :
    e ≤ CycleShortPeriodThousand.E k :=
  Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_lt_of_le h3 hup))

theorem numeric_all {k e : ℕ} (hk : 0 < k) (hkK : k ≤ 17348) (h3 : 3 ^ e < 2 ^ k) :
    (3 * 10000001 + 1) ^ e < 2 ^ k * 10000001 ^ e := by
  rcases Nat.lt_or_ge k 1001 with h | h
  · obtain ⟨-, hup, hnum⟩ := CycleShortPeriodThousand.numeric k h hk
    exact transfer (by norm_num) (e_le h3 hup) hnum
  rcases Nat.lt_or_ge k 1539 with h' | h'
  · obtain ⟨-, hup, hnum⟩ := CycleShortPeriod1538.numeric k (mem_Icc.2 ⟨h, by omega⟩)
    exact transfer (by norm_num) (e_le h3 hup) hnum
  rcases Nat.lt_or_ge k 4701 with h'' | h''
  · obtain ⟨-, hup, hnum⟩ := CycleShortPeriodMillion.numeric k h' (by omega)
    exact transfer (by norm_num) (e_le h3 hup) hnum
  · obtain ⟨-, hup, hnum⟩ := CycleShortPeriodTenMillion.numeric k h'' hkK
    exact transfer (by norm_num) (e_le h3 hup) hnum

/-- **Bounded `NoNontrivialCycle`** for periods up to `28294`. -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 28294)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 := by
  by_contra hne
  have hbad : ¬ReachesOne n := fun hr => by
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
    obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
    exact hne (CollatzCycleAboveMillion.of_reaches hp0 hc (hi ▸ hj))
  have hgt := OpenStepsAboveTenMillion.collatz_gt hn hbad
  have hper : Function.IsPeriodicPt collatzStep p n := hc
  set M := (range p).sup fun i => collatzStep^[i] n
  have hM : ∀ i, collatzStep^[i] n ≤ M := fun i => by
    rw [← hper.iterate_mod_apply i]
    exact le_sup (f := fun i => collatzStep^[i] n) (mem_range.mpr (Nat.mod_lt _ hp0))
  have hM0 : 0 < M := lt_of_lt_of_le hn (hM 0)
  have hlow := cycle_pow_le (m := 10000001) hn hc fun i => hgt i
  have hup := pow_le_cycle hn hc hM
  have hsum := evens_add_odds n p
  generalize evens n p = k at hlow hup hsum
  generalize odds n p = o at hlow hup hsum
  have h3 : 3 ^ o < 2 ^ k := by
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · simpa using Nat.one_lt_two_pow (by omega : k ≠ 0)
    have hlt : (3 * M) ^ o < (3 * M + 1) ^ o := Nat.pow_lt_pow_left (by omega) (by omega)
    rw [mul_pow] at hlt
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hup)
  rcases Nat.lt_or_ge k 17349 with hk | hk
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at h3
      · exact h
    exact absurd hlow (not_le.2 (numeric_all hk0 (by omega) h3))
  · have h1 := CycleShortPeriodThousand.pow_mono (by omega : o ≤ 10945)
      CycleOddStepsTenMillion.numeric
    have h2 : 2 ^ 17349 * 10000001 ^ o ≤ 2 ^ k * 10000001 ^ o :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
    exact absurd hlow (not_le.2 (lt_of_lt_of_le h1 h2))

end CollatzConjecture.CollatzCyclePeriod
