/- 617-class 709-clock payment: arithmetic core.
   Part lean-a17a6e14112e.  Word certificates, slope/Paid
   identification are explicit hypotheses; this file proves the
   stated parameter arithmetic for B=82+288h, U=291+1024h and
   L>=616 (donor clock 93+L, odds 39+L, 709 at L=616). -/

namespace Clock709PaymentCore

theorem B_mod (h : Nat) : (82 + 288 * h) % 288 = 82 := by omega

theorem U_mod (h : Nat) : (291 + 1024 * h) % 1024 = 291 := by omega

theorem clock_at_616 : 93 + 616 = 709 := by decide

theorem odds_at_616 : 39 + 616 = 655 := by decide

theorem clock_ge {L : Nat} (hL : 616 ≤ L) : 709 ≤ 93 + L := by omega

theorem odds_ge {L : Nat} (hL : 616 ≤ L) : 655 ≤ 39 + L := by omega

/-- Sharp threshold packaging: s_615 and s_616 straddle 1/K in the
    cleared form K*s_615 > 1 > K*s_616 (integers abstracted). -/
theorem sharp_package {K s615 s616 : Nat}
    (h1 : 1 < K * s615) (h2 : K * s616 < 1) :
    K * s616 < K * s615 := by omega

/-- Assembly with payment/slope identification explicit. -/
theorem package
    (pays : Nat → Prop) (K D B L : Nat)
    (hL : 616 ≤ L) (hKD : K * D < B)
    (hpay : ∀ h, pays (82 + 288 * h)) (h : Nat) :
    pays (82 + 288 * h) ∧ 709 ≤ 93 + L ∧ K * D < B ∧
    (82 + 288 * h) % 288 = 82 := by
  exact ⟨hpay h, clock_ge hL, hKD, B_mod h⟩

end Clock709PaymentCore
