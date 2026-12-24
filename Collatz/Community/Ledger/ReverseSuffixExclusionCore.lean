import Collatz.Community.Ledger.TritPrefixPaidCore

-- All-clock reverse-suffix exclusion (abstract core).
-- Contribution-threshold exclusion, same-rank PaidCrossed
-- transfer, two-chart case split, suffix reversal facts.
-- WalletChartTerminalCredit.actual, terminal suffix words and
-- buyer-port identification are explicit caller hypotheses,
-- NOT claimed. Both open steps remain open. Collatz not proved.

namespace CollatzConjecture.ReverseSuffixExclusionCore

/-- Threshold form: exceeding eta/1000 is the same as
1000 * contribution exceeding eta. -/
theorem threshold_iff (c eta : ℚ) :
    eta / 1000 < c ↔ eta < 1000 * c := by
  constructor <;> intro h <;> linarith

/-- Exclusion interface: a raw failure forces contribution at
most eta/1000, so a contribution above eta/1000 eliminates the
matching as a possible raw failure. -/
theorem exclusion {RawFailure : Prop} {c eta : ℚ}
    (hfail : RawFailure → c ≤ eta / 1000)
    (hgt : eta / 1000 < c) : ¬ RawFailure :=
  fun hf => not_lt_of_ge (hfail hf) hgt

/-- Larger eta gives a stronger threshold: exceeding the larger
threshold implies exceeding the smaller. -/
theorem threshold_mono {c eta1 eta2 : ℚ} (h : eta1 ≤ eta2)
    (hgt : eta2 / 1000 < c) : eta1 / 1000 < c := by linarith

/-- Same-rank PaidCrossed transfer: a provable mismatch produces
PaidCrossed at the same old rank, unchanged. -/
theorem paidCrossed_same_rank {Mismatch : Prop} {PaidCrossed : ℕ → Prop}
    {r : ℕ} (h : Mismatch → PaidCrossed r) (hm : Mismatch) :
    PaidCrossed r ∧ r = r :=
  ⟨h hm, rfl⟩

/-- Two-chart case split: exclusion on either of the two buyer
charts eliminates that chart's matching. -/
theorem two_chart_exclusion {RawFailure : ℕ → Prop} {c : ℕ → ℚ}
    {eta : ℚ} (hfail : ∀ i, RawFailure i → c i ≤ eta / 1000)
    {i : ℕ} (hi : i = 0 ∨ i = 1) (hgt : eta / 1000 < c i) :
    ¬ RawFailure i :=
  exclusion (hfail i) hgt

/-- Reversing a terminal suffix word preserves its length and
reversing twice recovers it, at every clock length. -/
theorem reverse_suffix {α : Type*} (w : List α) :
    w.reverse.length = w.length ∧ w.reverse.reverse = w :=
  ⟨List.length_reverse, List.reverse_reverse w⟩

/-- Exact K24 scale constants: 2^24 = 16777216. -/
theorem k24_constants : (2 : ℕ) ^ 24 = 16777216 ∧
    (3 : ℕ) ^ 6 = 729 ∧ 24 = 2 * 12 := by norm_num

end CollatzConjecture.ReverseSuffixExclusionCore
