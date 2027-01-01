import Collatz.Community.Ledger.SignedReturnClockCore

/- Seven signed return certificates (lean-fd9633cc5392), staged
   seventh slice. Seven-clock layer over the landed Paid-clock
   core: any two of seven clocks in the same mu window are
   pairwise close, the earliest and latest clocks differ by at
   most the window width, and seven fees each at most B have
   average at most B. NOT established here: the jet lift in
   situ, calledZ source proofs, original fees, or the
   identification mu = log_6 B + O(1). Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnOrderCore

open CollatzConjecture.SignedReturnClockCore

/-- Any two of seven Paid clocks in the same mu window differ
    by less than the window width. -/
theorem seven_clocks_pairwise_close {h : ℕ} {mu : ℕ → ℕ}
    (hlo : ∀ i ∈ Finset.range 7, h < mu i)
    (hhi : ∀ i ∈ Finset.range 7, mu i ≤ h + 1777)
    {i j : ℕ} (hi : i ∈ Finset.range 7)
    (hj : j ∈ Finset.range 7) :
    mu i ≤ mu j + 1776 ∧ mu j ≤ mu i + 1776 :=
  paid_clock_close (hlo i hi) (hhi i hi) (hlo j hj) (hhi j hj)

/-- Clock order is transitive through a common window: a clock
    no later than a window clock is within the width of every
    other window clock. -/
theorem clock_order_trans {h a b c : ℕ}
    (hab : a ≤ b) (hb1 : h < b) (hb2 : b ≤ h + 1777)
    (hc1 : h < c) (hc2 : c ≤ h + 1777) :
    a ≤ c + 1776 ∧ c ≤ b + 1776 := by
  have hclose := paid_clock_close hb1 hb2 hc1 hc2
  constructor <;> omega

/-- Seven fees each at most B have average at most B, stated
    division-free. -/
theorem seven_fee_average {fee : ℕ → ℚ} {B : ℚ}
    (hfee : ∀ i ∈ Finset.range 7, fee i ≤ B) :
    ∑ i ∈ Finset.range 7, fee i ≤ 7 * B ∧
      (∑ i ∈ Finset.range 7, fee i) / 7 ≤ B := by
  have hsum : ∑ i ∈ Finset.range 7, fee i ≤ 7 * B := by
    have := seven_buyer_package (jet := fun _ => (0 : ℚ))
      (off := 1) (fee := fee) (B := B)
      (by intro i _; simp) hfee
    exact this.2
  refine ⟨hsum, ?_⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 7)]
  linarith

/-- The full seven-buyer ordering package: pairwise clock
    closeness, positive total lift, and the fee average bound. -/
theorem seven_order_package {h : ℕ} {mu : ℕ → ℕ}
    {jet fee : ℕ → ℚ} {off B : ℚ}
    (hlo : ∀ i ∈ Finset.range 7, h < mu i)
    (hhi : ∀ i ∈ Finset.range 7, mu i ≤ h + 1777)
    (hjet : ∀ i ∈ Finset.range 7, |jet i| < off)
    (hfee : ∀ i ∈ Finset.range 7, fee i ≤ B) :
    (∀ i ∈ Finset.range 7, ∀ j ∈ Finset.range 7,
      mu i ≤ mu j + 1776) ∧
    0 < ∑ i ∈ Finset.range 7, (jet i + off) ∧
    (∑ i ∈ Finset.range 7, fee i) / 7 ≤ B :=
  ⟨fun i hi j hj =>
      (seven_clocks_pairwise_close hlo hhi hi hj).1,
    (seven_buyer_package hjet hfee).1,
    (seven_fee_average hfee).2⟩

end CollatzConjecture.SignedReturnOrderCore
