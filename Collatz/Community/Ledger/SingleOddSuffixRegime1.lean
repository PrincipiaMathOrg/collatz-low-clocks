import Mathlib

/-!
Single-odd suffix + regime-1 impossibility, abstract core
(notes n-058aa0a2df, n-0c143cad11, n-15a8df44ec).

Coin-BFS state/step identification, the predecessor
characterization (A/B/flip predecessors need `2b = 1 mod 3`),
and the unique-predecessor invariant are explicit hypotheses /
packaging here, not claimed. What is proved unconditionally:
the mod-3 gate arithmetic (odd `q` emptiness), the count /
binomial-distribution identity, the regime-1 gap arithmetic,
and the invariant packaging consequences. `q_last = 2` globally
is false and `dl >= 12` is unproved; neither is formalized.
-/

namespace CollatzConjecture.SingleOddSuffixRegime1

/-- `2^q mod 3` is `1` for even `q`. -/
theorem two_pow_mod_three_even {q : ℕ} (hq : Even q) :
    2 ^ q % 3 = 1 := by
  obtain ⟨k, rfl⟩ := hq
  rw [show k + k = 2 * k by ring, pow_mul]
  have : (2 ^ 2) % 3 = 1 := by norm_num
  rw [Nat.pow_mod, this]
  simp

/-- `2^q mod 3` is `2` for odd `q`. -/
theorem two_pow_mod_three_odd {q : ℕ} (hq : Odd q) :
    2 ^ q % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hq
  rw [pow_succ, pow_mul]
  have h1 : (2 ^ 2) % 3 = 1 := by norm_num
  rw [Nat.mul_mod, Nat.pow_mod, h1]
  simp

/-- Predecessor gate: with all-zero-suffix `b = 2^(q-1)`, the
requirement `2b = 1 mod 3` holds iff `q` is even. In
particular odd `q` admits no A/B/flip predecessor: the
single-odd suffix backward set is empty for odd `q` under the
stated predecessor characterization. -/
theorem gate_iff_even {q : ℕ} (hq : 1 ≤ q) :
    (2 * 2 ^ (q - 1)) % 3 = 1 ↔ Even q := by
  have h : 2 * 2 ^ (q - 1) = 2 ^ q := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h]
  constructor
  · intro hmod
    by_contra hne
    have hodd : Odd q := Nat.not_even_iff_odd.mp hne
    rw [two_pow_mod_three_odd hodd] at hmod
    norm_num at hmod
  · intro hev
    exact two_pow_mod_three_even hev

/-- Odd-`q` emptiness packaging: if every backward state for
the single-odd suffix requires the gate `2b = 1 mod 3` with
`b = 2^(q-1)` (explicit predecessor-characterization
hypothesis), then for odd `q` there are no backward states. -/
theorem odd_q_empty {q : ℕ} (hq : Odd q) {State : Type*}
    (hgate : ∀ _ : State, (2 * 2 ^ (q - 1)) % 3 = 1) :
    IsEmpty State := by
  constructor
  intro st
  have h1 := hgate st
  have hq1 : 1 ≤ q := hq.pos
  exact (Nat.not_even_iff_odd.mpr hq) ((gate_iff_even hq1).mp h1)

/-- Integrality of the unique sw1 `b`-coordinate numerator:
for even `q`, `3 ∣ 2^q - 1`, so `2^(s-q-1) * (1 - 2^q) / 3`
is an integer (signed). -/
theorem three_dvd_two_pow_sub_one {q : ℕ} (hq : Even q) :
    3 ∣ 2 ^ q - 1 := by
  have hmod := two_pow_mod_three_even hq
  have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  omega

/-- Count identity: the h-distribution `C(s-1, h)` sums to
`2^(s-1)`, and with the extra `h = 0` state the even-`q`
count is `2^(s-1) + 1`. -/
theorem count_identity {s : ℕ} (hs : 1 ≤ s) :
    (∑ h ∈ Finset.range s, Nat.choose (s - 1) h) + 1
      = 2 ^ (s - 1) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  simp [Nat.sum_range_choose]

/-- Regime-1 gap arithmetic, case A: `q1 = 2 mod 6` is even
with `q1 = 2 mod 3`. -/
theorem regime_case_a {q1 : ℕ} (h : q1 % 6 = 2) :
    Even q1 ∧ q1 % 3 = 2 := by
  exact ⟨⟨q1 / 2, by omega⟩, by omega⟩

/-- Regime-1 gap arithmetic, case B: `q1 = 4 mod 6` is even
with `q1 = 1 mod 3`. -/
theorem regime_case_b {q1 : ℕ} (h : q1 % 6 = 4) :
    Even q1 ∧ q1 % 3 = 1 := by
  exact ⟨⟨q1 / 2, by omega⟩, by omega⟩

/-- Regime-1 impossibility packaging: if the unique backward
state invariant (sw = 1, h = oa - 1, b = 0 mod 3) holds as an
explicit hypothesis for the stated gap patterns, then no
swap0 class with `oa ≥ 2` exists for those gaps. -/
theorem regime1_no_swap0 {oa : ℕ} (hoa : 2 ≤ oa)
    {State : Type*} (sw : State → ℕ) (h : State → ℕ)
    (huniq : ∀ st : State, sw st = 1 ∧ h st = oa - 1)
    (st : State) : ¬ sw st = 0 := by
  have h1 := (huniq st).1
  omega

/-- Flip-chain h = 0 forcing packaging: if every flip-chain
state has h = 0 (explicit hypothesis), the chain contributes
only the extra h = 0 state counted in `count_identity`. -/
theorem flip_chain_h_zero {State : Type*} (h : State → ℕ)
    (hforce : ∀ st : State, h st = 0) (st : State) :
    h st = 0 :=
  hforce st

end CollatzConjecture.SingleOddSuffixRegime1
