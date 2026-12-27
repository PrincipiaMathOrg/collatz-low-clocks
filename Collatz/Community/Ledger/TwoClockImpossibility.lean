import Mathlib

namespace CollatzConjecture.TwoClockImpossibility

open Finset

/-- Independent-square audit size at `X = 66`. -/
theorem square_size : 66 ^ 2 = 4356 := by norm_num

/-- Ordered template-pair audit size for `350` templates. -/
theorem template_pairs : 350 ^ 2 = 122500 := by norm_num

/-- Independent two-clock impossibility in abstract form: if the two
positive price clocks are separated at every common time, no common
time can make them equal. Clock separation is an explicit hypothesis. -/
theorem no_common_clock_time {time : Type*}
    (clock₁ clock₂ : time → ℝ)
    (hsep : ∀ t, clock₁ t ≠ clock₂ t) :
    ¬ ∃ t, clock₁ t = clock₂ t := by
  rintro ⟨t, ht⟩
  exact hsep t ht

/-- Catalogue exhaustion: if every one of the `350` old templates fails
to reach a target subfamily, no old fixed two-ended receipt reaches it.
Template failure is an explicit hypothesis. -/
theorem catalogue_cannot_reach {template target : Type*}
    (templates : Finset template)
    (hcard : templates.card = 350)
    (reaches : template → target → Prop)
    (hfail : ∀ t ∈ templates, ∀ x, ¬ reaches t x) :
    ¬ ∃ t ∈ templates, ∃ x, reaches t x := by
  rintro ⟨t, ht, x, hx⟩
  exact hfail t ht x hx

/-- Positive purchase separation: a strictly positive original-wallet
price cannot be paid by a zero-price old receipt. -/
theorem positive_price_not_zero {price : ℝ} (hprice : 0 < price) :
    price ≠ 0 :=
  ne_of_gt hprice

end CollatzConjecture.TwoClockImpossibility
