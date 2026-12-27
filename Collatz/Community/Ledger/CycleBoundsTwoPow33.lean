import Mathlib
import Collatz.Community.Ledger.DescentTwoPow33
import Collatz.Community.Ledger.CycleOddStepRatio
import Collatz.Community.Ledger.CounterexamplePrefix
import Collatz.Community.Ledger.CycleCertificateWords
import Collatz.Community.Ledger.TwentyNineValleyExclusion
import Collatz.Community.Ledger.CycleDescentCount

/-! # Cycle bounds from the kernel-verified range `2^33`, with no hypothesis

`DescentTwoPow33.reachesOne_le` (every `0 < n ≤ 2^33` reaches `1`, checked by the kernel through
`DescentTree`) discharges the hypothesis of the `2^33` row of `EliahouTable`:

* `certificate`: `CycleCertificate.Certificate (2^33) 190537 301993`;
* `odd_steps_ge`, `period_ge`: a nontrivial shortcut cycle has at least `190537` odd steps and
  period at least `301994`;
* `ratio`: its period `k` and odd-step count `e` satisfy
  `176251/111202 < k/e < 125743/79335`;
* `periodic_point`: a positive `collatzStep` periodic point of period `p ≤ 492530` is `1`, `2`
  or `4`;
* `collatz_gt`: an orbit that does not reach `1` stays above `2^33`;
* `noNontrivialCycle_of_large`: `NoNontrivialCycle` reduces to cycles above `2^33` with at least
  `190537` odd and `301994` even points per lap;
* `orbit_prefix`: a start that does not reach `1` has, beyond any time, orbit points above `2^33` that
  are minima of their forward orbits and none of whose parity prefixes shorter than `301994`
  contracts;
* `stopping_of_cross`: every `n ≥ 2` with a contracting parity prefix (`3^o < 2^h`, `o` odd steps
  among the first `h`) of length `h < 301994` has a finite stopping time;
* `word_length_ge_and_sum_gt`, `phase_above`: a nontrivial positive integral cycle word has at
  least `190537` entries, exponent sum above `301993` and every phase above `2^33`;
* `thirty_le_valleys`: such a word has at least thirty valleys (`TwentyNineValleyExclusion`);
* `thirty_le_descents`: a shortcut cycle that avoids `1` has at least thirty descents. There is
  no nontrivial `m`-cycle with `m ≤ 29`. -/

namespace CollatzConjecture.CycleBoundsTwoPow33

open CollatzConjecture Finset

theorem certificate : CycleCertificate.Certificate (2 ^ 33) 190537 301993 :=
  EliahouTable.level33 DescentTwoPow33.reachesOne_le

/-- A nontrivial shortcut cycle has at least `190537` odd steps. -/
theorem odd_steps_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    190537 ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2 :=
  CycleCertificate.odd_steps_ge certificate hk hn hc h1

/-- A nontrivial shortcut cycle has period at least `301994`. -/
theorem period_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : 301994 ≤ k :=
  CycleCertificate.period_gt certificate hk hn hc h1

/-- The period `k` and the odd-step count `e` of a nontrivial shortcut cycle satisfy
`176251/111202 < k/e < 125743/79335`. -/
theorem ratio {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    176251 * (∑ i ∈ range k, shortcutStep^[i] n % 2) < k * 111202 ∧
      k * 79335 < 125743 * ∑ i ∈ range k, shortcutStep^[i] n % 2 :=
  CycleOddStepRatio.verified_ratio certificate FareyPairTable.pair33 Nat.one_le_two_pow
    (Nat.le_succ _) hk hn hc h1

/-- **Bounded `NoNontrivialCycle`** for periods up to `492530`, with no hypothesis. -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 492530)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  CycleCertificate.periodic_point certificate n p hn hp0 (by omega) hc

/-- An orbit that does not reach `1` stays above `2^33`. -/
theorem collatz_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    2 ^ 33 < collatzStep^[i] n :=
  CycleCertificate.collatz_gt certificate hn hbad i

/-- `NoNontrivialCycle` reduces to excluding cycles above `2^33` with at least `190537` odd and
`301994` even points per lap. -/
theorem noNontrivialCycle_of_large
    (H : ∀ n p, 0 < n → collatzStep^[p] n = n → (∀ i, 2 ^ 33 < collatzStep^[i] n) →
      190537 ≤ CollatzCyclePeriod.odds n p → 301993 < CollatzCyclePeriod.evens n p → False) :
    NoNontrivialCycle :=
  CycleCertificate.noNontrivialCycle_of_large certificate H

/-- A start that does not reach `1` has, beyond any time, orbit points above `2^33` that are
minima of their forward orbits and none of whose parity prefixes shorter than `301994`
contracts. -/
theorem orbit_prefix {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ 2 ^ 33 < shortcutStep^[i] n ∧
      (∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] (shortcutStep^[i] n)) ∧
      ∀ h < 301994, 2 ^ h ≤ shortcutSlope h (shortcutStep^[i] n) := by
  obtain ⟨i, hi, hgt, hmin, hpre⟩ := CounterexamplePrefix.prefix_of_not_reachesOne
    DescentTwoPow33.reachesOne_le FareyPairTable.pair33 Nat.one_le_two_pow (Nat.le_succ _) hn
    hbad N
  exact ⟨i, hi, hgt, hmin, fun h hh => hpre h (by omega)⟩

/-- Every `n ≥ 2` with a contracting parity prefix of length `h < 301994` has a finite stopping
time. -/
theorem stopping_of_cross {n h : ℕ} (hn : 2 ≤ n) (hh : h < 301994)
    (cross : shortcutSlope h n < 2 ^ h) : ∃ i, shortcutStep^[i] n < n :=
  CounterexamplePrefix.stopping_of_cross DescentTwoPow33.reachesOne_le FareyPairTable.pair33
    Nat.one_le_two_pow (Nat.le_succ _) hn (by omega) cross

theorem lowConverges : CycleHeightGap.LowConverges (2 ^ 33) :=
  DescentTwoPow33.reachesOne_le

/-- A nontrivial positive integral cycle word has at least `190537` entries and exponent sum
above `301993`. -/
theorem word_length_ge_and_sum_gt {w : List ℕ} (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    190537 ≤ w.length ∧ 301993 < w.sum :=
  CycleCertificateWords.length_ge_and_sum_gt certificate ha hd hi hne

/-- Every phase of a nontrivial positive integral cycle word lies above `2^33`. -/
theorem phase_above (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) (i : Fin w.length) :
    2 ^ 33 < BinaryAlphabet.phaseHeight w i :=
  CyclePackingFrontier.nontrivial_phase_above lowConverges w ha hd hi hne i

/-- A nontrivial positive integral cycle word has at least thirty valleys. -/
theorem thirty_le_valleys (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) : 30 ≤ ValleyBlocks.valleyCount w :=
  TwentyNineValleys.thirty_le_valleys lowConverges w ha hd hi hne

/-- A shortcut cycle that avoids `1` has at least thirty descents: there is no nontrivial
`m`-cycle with `m ≤ 29`. -/
theorem thirty_le_descents {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ i < k, shortcutStep^[i] n ≠ 1) :
    30 ≤ CycleDescents.descents k n :=
  CycleDescents.descents_ge_of_valleys_of_cycle hn hk hc h1
    (fun w ha hd hi hne => thirty_le_valleys w ha hd hi hne)

end CollatzConjecture.CycleBoundsTwoPow33
