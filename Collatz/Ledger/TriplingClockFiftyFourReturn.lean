import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

private theorem clock54Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The two arms at the admissible base `8*q` reach `q` in three halvings
and `162*q-1` in two odd shortcuts. -/
theorem triplingClock54_paidCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b q : ℕ} (hres : q % 9 = 8) (hraw : 2 ^ 24 * q ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P q ↔ P (162 * q - 1) := by
  have hq : 0 < q := by omega
  have hfull : 1048576 * (8 * q) < 2 ^ 24 * q := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) hq
  have hcost : W (8 * q) < W b := (hW.2.1 _).trans_lt
    (hfull.trans_le (hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have hpaid := hbelow (8 * q) (by omega) (by omega) hcost
  have hleft : shortcutStep^[3] (8 * q) = q := shortcutFork_halvings 3 q
  have hfirst : shortcutStep (9 * (8 * q) - 1) = 108 * q - 1 := by
    rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]
    omega
  have hsecond : shortcutStep (108 * q - 1) = 162 * q - 1 := by
    rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]
    omega
  have hright : shortcutStep^[2] (9 * (8 * q) - 1) = 162 * q - 1 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iterate_succ_apply', iterate_one, hfirst]
    exact hsecond
  exact (clock54Label hp hleft).symm.trans (hpaid.trans (clock54Label hp hright))

/-- At clock 54 the exact depth-drop and shallow landings leave one comparison
at the same funded cofactor `q`. -/
theorem triplingAgreement_of_clockFiftyFourWithGap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 54 * v) (hv : Odd v)
    (hgap : ∀ q, q % 6561 = 1709 → 2 ^ 33 * q ≤ 2 ^ d * u → (P q ↔ P (9 * q + 2)))
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 1062882 = 276857 :=
    triplingUpperCofactorResidue (m := 12) (r := 276857) (by omega) (by decide) hshape hv (by decide)
  have hsplit : v = 276857 + 1062882 * (v / 1062882) := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  let q := 1709 + 6561 * (v / 1062882)
  have hqres : q % 6561 = 1709 := by dsimp only [q]; omega
  have hvq : v + 1 = 162 * q := by dsimp only [q]; omega
  have hvq' : 162 * q - 1 = v := by omega
  have hq9 : q % 9 = 8 := by omega
  have hphasePrice := triplingUpperClockCofactorPrice (C := 26) (by decide) hmax hphase hshape
  have hle : 128 * q ≤ v := by omega
  have hqPrice : 2 ^ 33 * q ≤ 2 ^ d * u := by
    have hm := Nat.mul_le_mul_left (2 ^ 26) hle
    rw [← mul_assoc, show (2 : ℕ) ^ 26 * 128 = 2 ^ 33 by decide] at hm
    exact hm.trans hphasePrice
  have hentry := triplingClock54_paidCofactor hp hW hq9
    ((Nat.mul_le_mul_right q (by decide : (2 : ℕ) ^ 24 ≤ 2 ^ 33)).trans hqPrice) hbelow
  rw [hvq'] at hentry
  have hland : (28 + v) / 27 = 6 * q + 1 := by omega
  have hstep : shortcutStep (6 * q + 1) = 9 * q + 2 := by
    rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]
    omega
  have hconnect : P ((28 + v) / 27) ↔ P v := by
    rw [hland]
    exact ((hp _).trans (Iff.of_eq (congrArg P hstep))).trans
      ((hgap q hqres hqPrice).symm.trans hentry)
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase (by decide) (k := 3)
    (E := 0) (A := 28) (by decide) hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 3 = 27 by decide] using hconnect

#print axioms triplingClock54_paidCofactor
#print axioms triplingAgreement_of_clockFiftyFourWithGap

end CollatzConjecture
