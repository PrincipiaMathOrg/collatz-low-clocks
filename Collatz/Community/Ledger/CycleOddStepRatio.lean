import Mathlib
import Collatz.Community.Ledger.FareyPairTable
import Collatz.Community.Ledger.EliahouTable

/-! # The odd-step ratio of a cycle lies between the Farey neighbours

Let `FareyPair m p q p' q'` hold and let a shortcut cycle of period `k` with `e` odd steps have
all points at least `m`. Then `p'/q' < k/e < p/q` (`cycle_ratio`): the lower bound is
`3^e < 2^k`, the upper bound is `2^k m^e ≤ (3m+1)^e` against `(3m+1)^q < 2^p m^q`
(`ratio_lt`). Unlike the odd-step count `e ≥ q + q'`, this holds for every `e`.

With verification up to `B ≥ m - 1` the hypothesis on the points holds for every nontrivial
cycle (`verified_ratio`). At `2^68` (`ratio_two_pow_68`):
`103768467013 e < 65470613321 k` and `6586818670 k < 10439860591 e`, so the fraction `e/k` of
odd steps agrees with `log 2 / log 3 = 0.63092975357145743709…` to 20 digits. -/

namespace CollatzConjecture.CycleOddStepRatio

open CollatzConjecture Finset FareyPairTable

variable {m p q p' q' : ℕ}

/-- `2^k m^e ≤ (3m+1)^e` with `e > 0` forces `k/e < p/q`. -/
theorem ratio_lt (h : FareyPair m p q p' q') {k e : ℕ} (he : 0 < e)
    (hprod : 2 ^ k * m ^ e ≤ (3 * m + 1) ^ e) : k * q < p * e := by
  by_contra hle
  push Not at hle
  have h1 : (2 ^ p * m ^ q) ^ e ≤ ((3 * m + 1) ^ q) ^ e :=
    calc (2 ^ p * m ^ q) ^ e = 2 ^ (p * e) * m ^ (q * e) := by ring
      _ ≤ 2 ^ (k * q) * m ^ (q * e) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hle)
      _ = (2 ^ k * m ^ e) ^ q := by ring
      _ ≤ ((3 * m + 1) ^ e) ^ q := Nat.pow_le_pow_left hprod q
      _ = ((3 * m + 1) ^ q) ^ e := by ring
  exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left h.num he.ne'))

/-- A shortcut cycle with all points at least `m` has `p'/q' < k/e < p/q`. -/
theorem cycle_ratio (h : FareyPair m p q p' q') (hm : 1 ≤ m) {k n : ℕ} (hk : 0 < k)
    (hc : shortcutStep^[k] n = n) (hge : ∀ i < k, m ≤ shortcutStep^[i] n) :
    p' * (∑ i ∈ range k, shortcutStep^[i] n % 2) < k * q' ∧
      k * q < p * ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  have hprod := CycleProductBound.cycle_pow_le hm hc fun i hi => hge i (by simpa using hi)
  have h3 := SlopeGrowthBound.three_pow_lt_of_cycle hk hc
    (ParityVectorBijection.slope_eq_three_pow_sum k n)
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hprod h3 ⊢
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · have h2 : 2 ^ k ≤ 1 := by simpa using hprod
      have := Nat.one_lt_two_pow (n := k) (by omega)
      omega
    · exact he
  exact ⟨FareyCycleCertificate.exponent_ratio h.low h3 he, ratio_lt h he hprod⟩

/-- With every start up to `B` reaching `1` and a Farey pair at `m ≤ B + 1`, a nontrivial
shortcut cycle has `p'/q' < k/e < p/q`. -/
theorem verified_ratio {B N K : ℕ} (c : CycleCertificate.Certificate B N K)
    (h : FareyPair m p q p' q') (hm : 1 ≤ m) (hmB : m ≤ B + 1) {k n : ℕ} (hk : 0 < k)
    (hn : 0 < n) (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    p' * (∑ i ∈ range k, shortcutStep^[i] n % 2) < k * q' ∧
      k * q < p * ∑ i ∈ range k, shortcutStep^[i] n % 2 :=
  cycle_ratio h hm hk hc fun i _ => by
    have := CycleCertificate.points_gt c hk hn hc h1 i
    omega

/-- With verification to `2^68`, the odd-step fraction `e/k` of a nontrivial shortcut cycle
lies strictly between `6586818670/10439860591` and `65470613321/103768467013`. -/
theorem ratio_two_pow_68 (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    103768467013 * (∑ i ∈ range k, shortcutStep^[i] n % 2) < k * 65470613321 ∧
      k * 6586818670 < 10439860591 * ∑ i ∈ range k, shortcutStep^[i] n % 2 :=
  verified_ratio (EliahouTable.level68 hB) pair68 Nat.one_le_two_pow (Nat.le_succ _) hk hn hc h1

end CollatzConjecture.CycleOddStepRatio
