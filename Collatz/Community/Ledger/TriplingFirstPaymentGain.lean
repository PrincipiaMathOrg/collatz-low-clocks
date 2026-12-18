import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-! Wallet gain for a first affordable predecessor.
The inequality allows clocks up to B/(2K) and keeps the original physical endpoints. -/
namespace CollatzConjecture.TriplingFirstPaymentGain
open Function TriplingPhysicalBitHorizonWords
open private word_of_iterate from Collatz.Community.Ledger.TriplingFullHorizonResidual

private theorem forward_slope (m x : ℕ) :
    3^(shortcutOddCount m x)*x ≤ 2^m*shortcutStep^[m] x := by
  obtain ⟨w,wl,path⟩ := word_of_iterate m x
  have affine := (route_iff w x (shortcutStep^[m] x)).mp path
  have odd := (itinerary path).2
  rw [wl] at affine odd
  rw [odd]
  omega

private theorem wallet_loss (K B : ℕ) (m y : ℕ)
    (before : ∀ j : ℕ, 0 < j → j ≤ m → B < K * shortcutStep^[j] y) :
    2*B*(2^m*shortcutStep^[m] y) ≤
      2*B*(3^(shortcutOddCount m y)*y) + K*m*(2^m*shortcutStep^[m] y) := by
  induction m generalizing y with
  | zero => simp [shortcutOddCount]
  | succ m ih =>
    let x := shortcutStep y
    have tail : ∀ j : ℕ, 0 < j → j ≤ m → B < K * shortcutStep^[j] x := by
      intro i ip im
      simpa only [Function.iterate_succ_apply, x] using before (i+1) (by omega) (by omega)
    have first : B<K*x := by
      simpa [x] using before 1 (by decide) (by omega)
    have h := Nat.mul_le_mul_left 2 (ih x tail)
    have price : 2*B*(3^(shortcutOddCount m x)) ≤ 2*K*(2^m*shortcutStep^[m] x) := by
      calc
        _ ≤ 2*(K*x)*3^(shortcutOddCount m x) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 first.le)
        _ = 2*K*(3^(shortcutOddCount m x)*x) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (forward_slope m x)
    rw [Function.iterate_succ_apply, pow_succ]
    by_cases ev : Even y
    · have two : y=2*x := by
        dsimp [x]
        rw [shortcutStep,ite_eq_left ev]
        rw [Nat.even_iff] at ev
        omega
      simp only [shortcutOddCount,ev,ite_true,add_zero]
      change 2*B*(2^m*2*shortcutStep^[m] x) ≤
        2*B*(3^(shortcutOddCount m x)*y) + K*(m+1)*(2^m*2*shortcutStep^[m] x)
      rw [two]
      have bump : 0≤K*(2^m*shortcutStep^[m] x) := Nat.zero_le _
      nlinarith only [h,bump]
    · have three : 3*y+1=2*x := by
        dsimp [x]
        rw [shortcutStep,ite_eq_right ev]
        rw [Nat.even_iff] at ev
        omega
      simp only [shortcutOddCount,ev,ite_false]
      change 2*B*(2^m*2*shortcutStep^[m] x) ≤
        2*B*(3^(shortcutOddCount m x+1)*y) + K*(m+1)*(2^m*2*shortcutStep^[m] x)
      rw [pow_succ]
      have exactStep := congrArg (fun n => 2*B*3^(shortcutOddCount m x)*n) three
      nlinarith only [h,price,exactStep]

theorem first_payment_gain {K B m y : ℕ} (bp : 0<B)
    (scale : 2*K*m ≤ B) (paid : K*y ≤ B)
    (before : ∀ j : ℕ, 0 < j → j ≤ m → B < K * shortcutStep^[j] y) :
    3*K*(2^m*shortcutStep^[m] y) ≤ 4*B*3^(shortcutOddCount m y) := by
  let d := 2^m*shortcutStep^[m] y
  let g := 3^(shortcutOddCount m y)
  have loss : 2*B*d ≤ 2*B*(g*y)+K*m*d := wallet_loss K B m y before
  have scaled := Nat.mul_le_mul_left 2 loss
  have pay2 := Nat.mul_le_mul_right d scale
  have fact : B*(3*d) ≤ B*(4*(g*y)) := by nlinarith only [scaled,pay2]
  have cancelled := Nat.le_of_mul_le_mul_left fact bp
  have cash := Nat.mul_le_mul_left (4*g) paid
  change 3*K*d ≤ 4*B*g
  nlinarith only [Nat.mul_le_mul_left K cancelled, cash]

/-- On the upper operand, the same first-payment condition gives gain at
least 6K without a binary-length restriction. -/
theorem upper_first_payment_gain {K B m y : ℕ} (bp : 0 < B)
    (scale : 2*K*m ≤ B) (paid : K*y ≤ B)
    (before : ∀ j : ℕ, 0 < j → j ≤ m → B < K * shortcutStep^[j] y)
    (ends : shortcutStep^[m] y = 9*B-1) :
    6*K*2^m ≤ 3^(shortcutOddCount m y) := by
  have main := first_payment_gain bp scale paid before
  rw [ends] at main
  have xb : 8*B ≤ 9*B-1 := by omega
  have low := Nat.mul_le_mul_left (3*K*2^m) xb
  have price : (4*B)*(6*K*2^m) ≤ (4*B)*3^(shortcutOddCount m y) := by
    nlinarith only [low,main]
  exact Nat.le_of_mul_le_mul_left price (by positivity)

#print axioms first_payment_gain
#print axioms upper_first_payment_gain
end CollatzConjecture.TriplingFirstPaymentGain
