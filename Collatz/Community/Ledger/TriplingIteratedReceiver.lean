import Collatz.Community.Ledger.TriplingReceiverLadders
import Collatz.Community.Ledger.TriplingSelectiveScaledRank

namespace CollatzConjecture.TriplingIteratedReceiver
open TriplingAffineRoute TriplingChargedClassRank

/-- A single original-parent price bound pays for arbitrarily many four-height
returns. Extra factors of three in the input can be included in `s`. -/
theorem descend {P : ℕ → Prop} {V : ℕ → ℕ} {bl : List (ℕ × ℕ)}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (fees : ∀ n, n % 576 = 568 → V n ≤ TriplingSelectiveValuationRank.weight bl n)
    (r e s q : ℕ) (hq : 0 < q)
    (budget : (20 + 4*r + e + 2*s)*q < V B) :
    P (4096 * 2^(4*r+e) * 3^s * q - 1) ↔ P (4096 * 2^e * 3^s * q - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let h := 4*r+e
    let z := 2^h * 3^s * q
    have pos : 0<z := by dsimp [z]; positivity
    have sub : z-1+1=z := Nat.sub_add_cancel pos
    have cert (n : ℕ) (a b : ℕ) (ha : 6≤a) (hb : 2≤b)
        (cell : n%576=568) (eqn : n+8=2^a*3^b*q)
        (lim : a+2*b≤20+4*(r+1)+e+2*s) : V n<V B :=
      (fees n cell).trans_lt (((TriplingSelectiveValuationRank.minus_eight_price ha hb hq eqn).trans
        (Nat.mul_le_mul_right q lim)).trans_lt budget)
    have p1 : V (1179640+1179648*(z-1))<V B := by
      apply cert _ (17+h) (2+s) (by omega) (by omega) (by omega)
      · have fact : 2^(17+h)*3^(2+s)*q=1179648*z := by
          rw [pow_add 2 17 h, pow_add 3 2 s]
          dsimp only [z]
          ring
        rw [fact]
        omega
      · dsimp [h]; omega
    have p2 : V (1259704+1259712*(z-1))<V B := by
      apply cert _ (6+h) (9+s) (by omega) (by omega) (by omega)
      · have fact : 2^(6+h)*3^(9+s)*q=1259712*z := by
          rw [pow_add 2 6 h, pow_add 3 9 s]
          dsimp only [z]
          ring
        rw [fact]
        omega
      · dsimp [h]; omega
    have step := TriplingReceiverLadders.minus_one_return hp below (z-1) p1 p2
    have start : 4096*2^(4*(r+1)+e)*3^s*q-1=65535+65536*(z-1) := by
      rw [show 4*(r+1)+e=4+h by dsimp [h]; omega, pow_add]
      have fact : 4096*(2^4*2^h)*3^s*q=65536*z := by dsimp only [z]; ring
      rw [fact]
      omega
    have finish : 4096*2^(4*r+e)*3^s*q-1=4095+4096*(z-1) := by
      change 4096*2^h*3^s*q-1=_
      have fact : 4096*2^h*3^s*q=4096*z := by dsimp only [z]; ring
      rw [fact]
      omega
    rw [←start,←finish] at step
    exact step.trans (ih ((Nat.mul_le_mul_right q (by omega)).trans_lt budget))

#print axioms descend
end CollatzConjecture.TriplingIteratedReceiver
