import Mathlib
import Collatz.Community.Ledger.OddStepCertificate
import Collatz.Community.Ledger.CollatzCyclePeriod

/-! # Cycle bounds from a verification bound and an odd-step certificate

Level-independent form of the `CycleOddSteps…`/`CollatzCyclePeriod…` files. Assume
* `hB`: every `0 < x ≤ B` reaches `1`;
* `hcert`: `OddStepCertificate.test (B + 1) e` for all `0 < e < N`;
* `hK`: `2 ^ K ≤ 3 ^ N`.

Then a positive shortcut cycle avoiding `1` has every point above `B` (`points_gt`), at least `N`
odd steps (`odd_steps_ge`) and period `> K` (`period_gt`). A positive `collatzStep` periodic point
other than `1, 2, 4` has orbit above `B` (`collatz_gt`), at least `N` odd and more than `K` even
points per lap (`collatz_counts`), so period `> K + N` (`collatz_period_gt`, `periodic_point`), and
`NoNontrivialCycle` reduces to such long, high cycles (`noNontrivialCycle_of_large`). -/

namespace CollatzConjecture.VerifiedCycleBounds

open CollatzConjecture Finset OddStepCertificate CollatzCyclePeriod

variable {B N K : ℕ}

theorem points_gt (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) (i : ℕ) :
    B < shortcutStep^[i] n := by
  by_contra hle
  have hr := hB _ (CycleOddFraction.iterate_pos hn i) (by omega)
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
  obtain ⟨a, ha, ha1⟩ := CycleNontrivialBounds.one_on_cycle hk hc hj
  exact h1 a ha ha1

theorem odd_steps_ge (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hcert : ∀ e, 0 < e → e < N → test (B + 1) e = true) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    N ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2 :=
  OddStepCertificate.odd_steps_ge hk (by omega) hc
    (fun i => Nat.succ_le_of_lt (points_gt hB hk hn hc h1 i)) hcert

theorem period_gt (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hcert : ∀ e, 0 < e → e < N → test (B + 1) e = true) (hK : 2 ^ K ≤ 3 ^ N) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : K < k := by
  have hN := odd_steps_ge hB hcert hk hn hc h1
  have h3 := SlopeGrowthBound.three_pow_lt_of_cycle hk hc
    (ParityVectorBijection.slope_eq_three_pow_sum k n)
  have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 3) hN
  by_contra h
  have h5 : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact absurd (lt_of_le_of_lt (hK.trans h4) h3) (not_lt.2 h5)

theorem collatz_gt (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x) {n : ℕ} (hn : 0 < n)
    (hbad : ¬ReachesOne n) (i : ℕ) : B < collatzStep^[i] n := by
  by_contra h
  exact hbad ((reachesOne_iff_iterate i n).1 (hB _ (iterate_collatzStep_pos hn i) (by omega)))

/-- A periodic point other than `1, 2, 4` does not reach `1`. -/
theorem not_reachesOne {n p : ℕ} (hp0 : 0 < p) (hc : collatzStep^[p] n = n)
    (hne : ¬(n = 1 ∨ n = 2 ∨ n = 4)) : ¬ReachesOne n := fun hr => by
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
  obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
  exact hne (CollatzCycleAboveMillion.of_reaches hp0 hc (hi ▸ hj))

/-- Odd and even points per lap of a nontrivial `collatzStep` cycle. -/
theorem collatz_counts (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hcert : ∀ e, 0 < e → e < N → test (B + 1) e = true) (hK : 2 ^ K ≤ 3 ^ N) {n p : ℕ}
    (hn : 0 < n) (hp0 : 0 < p) (hc : collatzStep^[p] n = n) (hne : ¬(n = 1 ∨ n = 2 ∨ n = 4)) :
    N ≤ odds n p ∧ K < evens n p := by
  have hgt := collatz_gt hB hn (not_reachesOne hp0 hc hne)
  have hper : Function.IsPeriodicPt collatzStep p n := hc
  set M := (range p).sup fun i => collatzStep^[i] n
  have hM : ∀ i, collatzStep^[i] n ≤ M := fun i => by
    rw [← hper.iterate_mod_apply i]
    exact le_sup (f := fun i => collatzStep^[i] n) (mem_range.mpr (Nat.mod_lt _ hp0))
  have hM0 : 0 < M := lt_of_lt_of_le hn (hM 0)
  have hlow := cycle_pow_le (m := B + 1) hn hc fun i => hgt i
  have hup := pow_le_cycle hn hc hM
  have hsum := evens_add_odds n p
  generalize evens n p = k at hlow hup hsum ⊢
  generalize odds n p = o at hlow hup hsum ⊢
  have h3 : 3 ^ o < 2 ^ k := by
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · simpa using Nat.one_lt_two_pow (by omega : k ≠ 0)
    have hlt : (3 * M) ^ o < (3 * M + 1) ^ o := Nat.pow_lt_pow_left (by omega) (by omega)
    rw [mul_pow] at hlt
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hup)
  have hN : N ≤ o := by
    by_contra hlt
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · have h1 : 2 ^ k ≤ 1 := by simpa using hlow
      have := Nat.one_lt_two_pow (n := k) (by omega)
      omega
    · exact absurd hlow (not_le.2 (test_spec (hcert o ho (by omega)) h3))
  refine ⟨hN, ?_⟩
  by_contra h
  have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 3) hN
  have h5 : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact absurd (lt_of_le_of_lt (hK.trans h4) h3) (not_lt.2 h5)

theorem collatz_period_gt (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hcert : ∀ e, 0 < e → e < N → test (B + 1) e = true) (hK : 2 ^ K ≤ 3 ^ N) {n p : ℕ}
    (hn : 0 < n) (hp0 : 0 < p) (hc : collatzStep^[p] n = n) (hne : ¬(n = 1 ∨ n = 2 ∨ n = 4)) :
    K + N < p := by
  have h := collatz_counts hB hcert hK hn hp0 hc hne
  have := evens_add_odds n p
  omega

/-- **Bounded `NoNontrivialCycle`** for periods up to `K + N`. -/
theorem periodic_point (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hcert : ∀ e, 0 < e → e < N → test (B + 1) e = true) (hK : 2 ^ K ≤ 3 ^ N) (n p : ℕ)
    (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ K + N) (hc : collatzStep^[p] n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  by_contra hne
  have := collatz_period_gt hB hcert hK hn hp0 hc hne
  omega

theorem noNontrivialCycle_of_large (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hcert : ∀ e, 0 < e → e < N → test (B + 1) e = true) (hK : 2 ^ K ≤ 3 ^ N)
    (H : ∀ n p, 0 < n → collatzStep^[p] n = n → (∀ i, B < collatzStep^[i] n) →
      N ≤ odds n p → K < evens n p → False) : NoNontrivialCycle := by
  intro n p hn hp hc
  by_contra hne
  obtain ⟨h1, h2⟩ := collatz_counts hB hcert hK hn hp hc hne
  exact H n p hn hc (collatz_gt hB hn (not_reachesOne hp hc hne)) h1 h2

end CollatzConjecture.VerifiedCycleBounds
