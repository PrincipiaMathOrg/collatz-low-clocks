import Mathlib
import Collatz.Community.Ledger.OddStepCertificate
import Collatz.Community.Ledger.FareyCycleCertificate
import Collatz.Community.Ledger.CollatzCyclePeriod

/-! # Cycle bounds from a verification bound and an arithmetic certificate

Level-independent form of the `CycleOddSteps…`/`CollatzCyclePeriod…` files, with the arithmetic
input abstracted (the first version, `VerifiedCycleBounds`, takes `OddStepCertificate` tests). A
`Certificate B N K` is the conjunction of
* `reaches`: every `0 < x ≤ B` reaches `1`;
* `excl`: no `(k, e)` with `0 < e < N`, `3^e < 2^k` passes the product bound at level `B + 1`;
* `period`: `N ≤ e` and `3^e < 2^k` force `K < k`.

It is built from a run of `OddStepCertificate.test`s (`Certificate.of_test`) or from one Farey pair
(`Certificate.of_farey`, see `FareyCycleCertificate`).

Given a certificate, a positive shortcut cycle avoiding `1` has every point above `B`
(`points_gt`), at least `N` odd steps (`odd_steps_ge`) and period `> K` (`period_gt`). A positive
`collatzStep` periodic point other than `1, 2, 4` has orbit above `B` (`collatz_gt`), at least `N`
odd and more than `K` even points per lap (`collatz_counts`), so period `> K + N`
(`collatz_period_gt`, `periodic_point`), and `NoNontrivialCycle` reduces to such long, high cycles
(`noNontrivialCycle_of_large`). -/

namespace CollatzConjecture.CycleCertificate

open CollatzConjecture Finset CollatzCyclePeriod

/-- A verification bound `B` with arithmetic excluding fewer than `N` odd steps and periods
`≤ K`: every `0 < x ≤ B` reaches `1`; no `(k, e)` with `0 < e < N`, `3^e < 2^k` passes the product
bound at level `B + 1`; and `N ≤ e`, `3^e < 2^k` force `K < k`. -/
def Certificate (B N K : ℕ) : Prop :=
  (∀ x, 0 < x → x ≤ B → ReachesOne x) ∧
  (∀ k e, 0 < e → e < N → 3 ^ e < 2 ^ k → (3 * (B + 1) + 1) ^ e < 2 ^ k * (B + 1) ^ e) ∧
  (∀ k e, N ≤ e → 3 ^ e < 2 ^ k → K < k)

variable {B N K : ℕ}

theorem Certificate.reaches (c : Certificate B N K) : ∀ x, 0 < x → x ≤ B → ReachesOne x :=
  And.left c

theorem Certificate.excl (c : Certificate B N K) : ∀ k e, 0 < e → e < N → 3 ^ e < 2 ^ k →
    (3 * (B + 1) + 1) ^ e < 2 ^ k * (B + 1) ^ e :=
  And.left (And.right c)

theorem Certificate.period (c : Certificate B N K) : ∀ k e, N ≤ e → 3 ^ e < 2 ^ k → K < k :=
  And.right (And.right c)

theorem Certificate.of_test (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hcert : ∀ e, 0 < e → e < N → OddStepCertificate.test (B + 1) e = true)
    (hK : 2 ^ K ≤ 3 ^ N) : Certificate B N K :=
  And.intro hB (And.intro (fun _ e he0 he h3 => OddStepCertificate.test_spec (hcert e he0 he) h3)
    fun k e he h3 => by
      by_contra h
      have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 3) he
      have h5 : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact absurd (lt_of_le_of_lt (hK.trans h4) h3) (not_lt.2 h5))

/-- A Farey pair `p'/q' < log₂ 3 < log₂ (3 + 1/m) < p/q` with `m ≤ B + 1` gives the certificate
with `N = q + q'` and `K + 1 = p + p'`. -/
theorem Certificate.of_farey {m p q p' q' : ℕ} (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hm : m ≤ B + 1) (hdet : p * q' = p' * q + 1) (hlow : 2 ^ p' < 3 ^ q')
    (hnum : (3 * m + 1) ^ q < 2 ^ p * m ^ q) (hN : q + q' = N) (hK : p + p' = K + 1) :
    Certificate B N K :=
  And.intro hB (And.intro (fun _ _ he0 he h3 => FareyCycleCertificate.mono hm
    (FareyCycleCertificate.excludes hdet hlow hnum he0 (by omega) h3))
    fun k e he h3 => by
      have := FareyCycleCertificate.period_ge hdet hlow (by omega) h3
      omega)

theorem points_gt (c : Certificate B N K) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) (i : ℕ) :
    B < shortcutStep^[i] n := by
  by_contra hle
  have hr := c.reaches _ (CycleOddFraction.iterate_pos hn i) (by omega)
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
  obtain ⟨a, ha, ha1⟩ := CycleNontrivialBounds.one_on_cycle hk hc hj
  exact h1 a ha ha1

theorem odd_steps_ge (c : Certificate B N K) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    N ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  have hprod := CycleProductBound.cycle_pow_le (m := B + 1) (by omega) hc
    fun i _ => Nat.succ_le_of_lt (points_gt c hk hn hc h1 i)
  have h3 := SlopeGrowthBound.three_pow_lt_of_cycle hk hc
    (ParityVectorBijection.slope_eq_three_pow_sum k n)
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hprod h3 ⊢
  by_contra hN
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h2 : 2 ^ k ≤ 1 := by simpa using hprod
    have := Nat.one_lt_two_pow (n := k) (by omega)
    omega
  · exact absurd hprod (not_le.2 (c.excl k e he (by omega) h3))

theorem period_gt (c : Certificate B N K) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : K < k :=
  c.period k _ (odd_steps_ge c hk hn hc h1) (SlopeGrowthBound.three_pow_lt_of_cycle hk hc
    (ParityVectorBijection.slope_eq_three_pow_sum k n))

theorem collatz_gt (c : Certificate B N K) {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    B < collatzStep^[i] n := by
  by_contra h
  exact hbad ((reachesOne_iff_iterate i n).1
    (c.reaches _ (iterate_collatzStep_pos hn i) (by omega)))

/-- A periodic point other than `1, 2, 4` does not reach `1`. -/
theorem not_reachesOne {n p : ℕ} (hp0 : 0 < p) (hc : collatzStep^[p] n = n)
    (hne : ¬(n = 1 ∨ n = 2 ∨ n = 4)) : ¬ReachesOne n := fun hr => by
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
  obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
  exact hne (CollatzCycleAboveMillion.of_reaches hp0 hc (hi ▸ hj))

/-- Odd and even points per lap of a nontrivial `collatzStep` cycle. -/
theorem collatz_counts (c : Certificate B N K) {n p : ℕ} (hn : 0 < n) (hp0 : 0 < p)
    (hc : collatzStep^[p] n = n) (hne : ¬(n = 1 ∨ n = 2 ∨ n = 4)) :
    N ≤ odds n p ∧ K < evens n p := by
  have hgt := collatz_gt c hn (not_reachesOne hp0 hc hne)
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
    · exact absurd hlow (not_le.2 (c.excl k o ho (by omega) h3))
  exact ⟨hN, c.period k o hN h3⟩

theorem collatz_period_gt (c : Certificate B N K) {n p : ℕ} (hn : 0 < n) (hp0 : 0 < p)
    (hc : collatzStep^[p] n = n) (hne : ¬(n = 1 ∨ n = 2 ∨ n = 4)) : K + N < p := by
  have h := collatz_counts c hn hp0 hc hne
  have := evens_add_odds n p
  omega

/-- **Bounded `NoNontrivialCycle`** for periods up to `K + N`. -/
theorem periodic_point (c : Certificate B N K) (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p)
    (hp : p ≤ K + N) (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 := by
  by_contra hne
  have := collatz_period_gt c hn hp0 hc hne
  omega

theorem noNontrivialCycle_of_large (c : Certificate B N K)
    (H : ∀ n p, 0 < n → collatzStep^[p] n = n → (∀ i, B < collatzStep^[i] n) →
      N ≤ odds n p → K < evens n p → False) : NoNontrivialCycle := by
  intro n p hn hp hc
  by_contra hne
  obtain ⟨h1, h2⟩ := collatz_counts c hn hp hc hne
  exact H n p hn hc (collatz_gt c hn (not_reachesOne hp hc hne)) h1 h2

end CollatzConjecture.CycleCertificate
