import Collatz.Community.Ledger.SignedReturnJetCore

/- Seven signed return certificates (lean-fd9633cc5392), staged
   sixth slice. Paid-clock order and buyer-window composition
   layer over the landed jet core: clocks in the mu window are
   ordered by their offsets, seven positive lifted jets with
   fees bounded by B have total fee at most 7B and positive
   total lift, and the log-window sandwich composes with the
   window width. NOT established here: the jet lift in situ,
   calledZ source proofs, original fees, or the identification
   mu = log_6 B + O(1). Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnClockCore

open CollatzConjecture.SignedReturnFeeCore
open CollatzConjecture.SignedReturnJetCore

/-- Two Paid clocks in the same mu window differ by less than
    the window width. -/
theorem paid_clock_close {h mu₁ mu₂ : ℕ}
    (h1 : h < mu₁) (h2 : mu₁ ≤ h + 1777)
    (h3 : h < mu₂) (h4 : mu₂ ≤ h + 1777) :
    mu₁ ≤ mu₂ + 1776 ∧ mu₂ ≤ mu₁ + 1776 :=
  mu_window_close h1 h2 h3 h4

/-- Seven lifted jets: positive total lift and total fee at
    most seven times the per-certificate bound. -/
theorem seven_buyer_package {jet fee : ℕ → ℚ} {off B : ℚ}
    (hjet : ∀ i ∈ Finset.range 7, |jet i| < off)
    (hfee : ∀ i ∈ Finset.range 7, fee i ≤ B) :
    0 < ∑ i ∈ Finset.range 7, (jet i + off) ∧
      ∑ i ∈ Finset.range 7, fee i ≤ 7 * B :=
  ⟨seven_jet_total hjet, seven_fee_total hfee⟩

/-- Log-window sandwich composed with window width. -/
theorem log_window_package {h mu B : ℕ}
    (h1 : h < mu) (h2 : mu ≤ h + 1777)
    (hlo : 6 ^ h ≤ B) (hhi : B < 6 ^ (h + 1778)) :
    mu - h ≤ 1777 ∧ 6 ^ (mu - 1777) ≤ B ∧ B < 6 ^ (mu + 1777) :=
  ⟨(mu_window_width h1 h2).1, log_window_sandwich h1 h2 hlo hhi⟩

/-- A lifted jet pair with a fee bound stays in the buyer
    window. -/
theorem buyer_window {jet off B : ℚ}
    (habs : |jet| < off) (hB : jet ≤ B) :
    0 < jet + off ∧ jet + off ≤ B + off :=
  jet_lift_window habs hB

end CollatzConjecture.SignedReturnClockCore
