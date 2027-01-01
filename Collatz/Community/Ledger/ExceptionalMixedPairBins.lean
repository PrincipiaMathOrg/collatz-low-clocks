import Mathlib.Tactic

/- Abstract conditional core for part `lean-caabeb7ec3fd`:
count exceptional mixed-pair levels via overlapping exponent
bins. The normalized Evertse-Ferretti Thm 3.3 interval bound
(note n-4483362875) is an external hypothesis, assumed
explicitly, never proved here. -/
namespace ExceptionalMixedPairBins

/-- Overlapping-bin double counting: if every bad level lies in
at least `B` exponent bins, total bin incidences are at least
`B * (number of bad levels)`. This is the counting step behind
the exceptional harmonic mass bound. -/
theorem bin_incidence_lower {α : Type*} [DecidableEq α]
    (bad : Finset α) (bins : α → Finset ℕ) {B : ℕ}
    (h : ∀ x ∈ bad, B ≤ (bins x).card) :
    B * bad.card ≤ ∑ x ∈ bad, (bins x).card := by
  have hsum : ∑ _x ∈ bad, B = B * bad.card := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum]
  exact Finset.sum_le_sum fun x hx => h x hx

/-- Consequence: an upper bound on total incidences bounds the
number of bad levels, `B * bad ≤ cap`. -/
theorem bad_count_bound {α : Type*} [DecidableEq α]
    (bad : Finset α) (bins : α → Finset ℕ) {B cap : ℕ}
    (h : ∀ x ∈ bad, B ≤ (bins x).card)
    (hcap : ∑ x ∈ bad, (bins x).card ≤ cap) :
    B * bad.card ≤ cap :=
  le_trans (bin_incidence_lower bad bins h) hcap

/-- Height range in integer form: `1 ≤ q ≤ 0.04 * M` is
`1 ≤ q ∧ 25 * q ≤ M`. -/
theorem height_range {q M : ℕ} (h : 25 * q ≤ M) :
    25 * q ≤ M ∧ q ≤ M := by
  constructor
  · exact h
  · omega

/-- Pair gain: a DI/ID mixed pair has gain `3/4`; in integer
form four pairs compound to `3^4` against `4^4`, a strict
contraction. -/
theorem pair_gain_contraction : 3 ^ 4 < 4 ^ 4 ∧ 3 * 4 = 12 := by
  norm_num

/-- Probability lower bound in integer form: probability at
least `3^(-h) / 4` for a count out of `total` outcomes is
`4 * 3^h * count ≥ total`. Given that hypothesis, the count is
positive whenever the total is. -/
theorem count_positive_of_prob_bound {count total h : ℕ}
    (htotal : 0 < total)
    (hprob : total ≤ 4 * 3 ^ h * count) : 0 < count := by
  rcases Nat.eq_zero_or_pos count with hc | hc
  · rw [hc] at hprob
    simp at hprob
    omega
  · exact hc

/-- Exceptional mass shape: if mass is at most
`B^2 * L + R` (the `O(B^2 ln^2 (2B) + ln ln T)` shape with
`L`, `R` abstract), it is at most `(B^2 + 1) * (L + R)`. -/
theorem mass_shape_bound {mass B L R : ℕ}
    (h : mass ≤ B ^ 2 * L + R) :
    mass ≤ (B ^ 2 + 1) * (L + R) := by
  have h1 : B ^ 2 * L + R ≤ (B ^ 2 + 1) * (L + R) := by
    nlinarith [Nat.zero_le (B ^ 2 * R), Nat.zero_le L, Nat.zero_le R]
  exact le_trans h h1

/-- Nondecreasing budget: if `h` is nondecreasing and `h 1 ≥ 1`
then every `h M ≥ 1` for `M ≥ 1`. -/
theorem budget_pos {h : ℕ → ℕ} (hmono : Monotone h)
    (h1 : 1 ≤ h 1) {M : ℕ} (hM : 1 ≤ M) : 1 ≤ h M :=
  le_trans h1 (hmono hM)

/-- Good-word conclusion, conditional form: assuming the
external interval bound gives the probability estimate for every
good word and admissible height, that estimate holds as stated.
The external theorem is the hypothesis `hEF`, not proved here. -/
theorem good_word_estimate {Good : ℕ → Prop} {count total : ℕ → ℕ}
    {h M : ℕ}
    (hEF : ∀ q, Good q → 1 ≤ q → 25 * q ≤ M →
      total q ≤ 4 * 3 ^ h * count q)
    {q : ℕ} (hg : Good q) (hq : 1 ≤ q) (hqM : 25 * q ≤ M) :
    total q ≤ 4 * 3 ^ h * count q :=
  hEF q hg hq hqM

end ExceptionalMixedPairBins
