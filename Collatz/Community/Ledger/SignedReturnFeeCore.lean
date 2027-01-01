import Collatz.Community.Ledger.SignedReturnCrtCore

/- Seven signed return certificates (lean-fd9633cc5392), staged
   fourth slice. Mu-window width and fee-composition layer over the
   landed CRT core: the window h < mu <= h + 1777 has width at most
   1777, two buyers in the same window differ by less than 1777,
   nonnegative fees compose additively without decreasing either
   summand, and seven certificates pair into at most 21 unordered
   pairs. NOT established here: the lift from signed rational jets,
   calledZ source proofs, original fees in situ, or the log bound.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeCore

open CollatzConjecture.SignedReturnCrtCore

/-- Mu-window width: h < mu <= h + 1777 bounds mu - h. -/
theorem mu_window_width {h mu : ℕ} (h1 : h < mu) (h2 : mu ≤ h + 1777) :
    mu - h ≤ 1777 ∧ 1 ≤ mu - h := by
  constructor <;> omega

/-- Two buyers in the same mu window differ by less than 1777. -/
theorem mu_window_close {h mu₁ mu₂ : ℕ}
    (h1 : h < mu₁) (h2 : mu₁ ≤ h + 1777)
    (h3 : h < mu₂) (h4 : mu₂ ≤ h + 1777) :
    mu₁ ≤ mu₂ + 1776 ∧ mu₂ ≤ mu₁ + 1776 := by
  constructor <;> omega

/-- Nonnegative fees compose without decreasing either summand. -/
theorem fee_compose_ge {f g : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ≤ f + g ∧ g ≤ f + g := by
  constructor <;> linarith

/-- Seven certificates have exactly 21 unordered pairs. -/
theorem seven_pairs : Nat.choose 7 2 = 21 := by decide

/-- A fee bound for each of seven certificates bounds the total
    fee by seven times the bound. -/
theorem seven_fee_total {fee : ℕ → ℚ} {B : ℚ}
    (h : ∀ i ∈ Finset.range 7, fee i ≤ B) :
    ∑ i ∈ Finset.range 7, fee i ≤ 7 * B := by
  calc ∑ i ∈ Finset.range 7, fee i
      ≤ ∑ _i ∈ Finset.range 7, B := Finset.sum_le_sum h
    _ = 7 * B := by simp

end CollatzConjecture.SignedReturnFeeCore
