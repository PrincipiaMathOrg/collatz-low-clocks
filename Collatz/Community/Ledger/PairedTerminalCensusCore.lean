import Mathlib

namespace PairedTerminalCensus

/-- Census scale: 150572 receipts paired, 49 charts. -/
theorem census_scale : 150572 = 2 * 75286 ∧ 49 = 7 * 7 := by norm_num

/-- Conditional valuation form: if a receipt value factors as
`2^v * odd` with `odd` odd (hypotheses), the 2-adic valuation
exponent is the stated `v` in the sense that `2^v` divides the
value and `2^(v+1)` does not divide the odd cofactor part. -/
theorem valuation_form {value v odd : ℕ}
    (hval : value = 2 ^ v * odd) (hodd : Odd odd) :
    2 ^ v ∣ value ∧ ¬ 2 ∣ odd :=
  ⟨⟨odd, hval⟩, by
    rcases hodd with ⟨k, hk⟩
    omega⟩

/-- Least caller form: a nonempty set of natural callers has a least
element. Identification with the actual original caller set is an
explicit unproved input. -/
theorem least_caller_exists {S : Set ℕ} (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ n ∈ S, m ≤ n := by
  classical
  exact ⟨Nat.find hne, Nat.find_spec hne, fun n hn => Nat.find_min' hne hn⟩

/-- Disjoint antichain count form: counts of two disjoint receipt
families add. Receipt identification remains unproved. -/
theorem disjoint_count_add {a b total : ℕ}
    (h : total = a + b) : a ≤ total ∧ b ≤ total := by omega

/-- Paired price form: if both paired prices are at most the chart
price, their minimum is at most the chart price. -/
theorem paired_price_le {p q chart : ℚ}
    (hp : p ≤ chart) (hq : q ≤ chart) :
    min p q ≤ chart ∧ p + q ≤ 2 * chart := by
  constructor
  · exact le_trans (min_le_left p q) hp
  · linarith

/-- Conditional package: least caller plus paired price bound. -/
theorem census_package {S : Set ℕ} {p q chart : ℚ}
    (hne : S.Nonempty) (hp : p ≤ chart) (hq : q ≤ chart) :
    (∃ m ∈ S, ∀ n ∈ S, m ≤ n) ∧ min p q ≤ chart :=
  ⟨least_caller_exists hne, (paired_price_le hp hq).1⟩

end PairedTerminalCensus
