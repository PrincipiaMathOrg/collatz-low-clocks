import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem clock53HighChecked :
    earlySignedCheck ⟨2 ^ 23 * 2764771, 2 ^ 23 * 8957952⟩
      ⟨2764771, 8957952⟩ 0 (11, 12) ⟨102401, 331776⟩
      [⟨14745564, 16, 0, 4, false, 0, 4, true⟩,
        ⟨12441574, 11, 3, 0, false, 12, 7, true⟩] = true := by decide

/-- For `B = 4096*x`, the two paid bases are `(16*B-4)/9`
and `243*(B/2)-26`. Both comparisons use their full price. -/
theorem triplingClock53_twoAnchorHigh {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hres : x % 81 = 25) (hraw : 2 ^ 23 * (110592 * x - 29) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 4096 * x) ↔ P (110592 * x - 29) := by
  let j := x / 81
  have hx : x = 25 + 81 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hw : 1 + 4096 * x = 102401 + 331776 * j := by omega
  have hv : 110592 * x - 29 = 2764771 + 8957952 * j := by omega
  have hprice : (⟨2 ^ 23 * 2764771, 2 ^ 23 * 8957952⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 23 * 2764771 + (2 ^ 23 * 8957952) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW clock53HighChecked j hprice hbelow
  change P (102401 + 331776 * j) ↔ P (2764771 + 8957952 * j) at hcmp
  rwa [← hw, ← hv] at hcmp

/-- The exact clock-53 landing and forced ternary residue, independent of
the comparison used to join the normalized arms. -/
theorem triplingAgreement_of_clockFiftyThreeWithCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 53 * v) (hv : Odd v)
    (hconnect : ∀ w, v + 56 = 27 * w → w % 1594323 = 591317 → 2 ^ 25 * v ≤ 2 ^ d * u →
      (P w ↔ P v))
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 15965503 :=
    triplingUpperCofactorResidue (m := 16) (r := 15965503) (by omega) (by decide) hshape hv (by decide)
  have hsplit : v = 15965503 + 86093442 * (v / 86093442) := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  let w := 591317 + 3188646 * (v / 86093442)
  have hvw : v + 56 = 27 * w := by dsimp only [w]; omega
  have hwres : w % 1594323 = 591317 := by
    dsimp only [w]
    rw [show 3188646 * (v / 86093442) = 1594323 * (2 * (v / 86093442)) by ring,
      Nat.add_mul_mod_self_left]
  have hcmp := hconnect w hvw hwres
    (triplingUpperClockCofactorPrice (by decide) hmax hphase hshape)
  have hland : P ((56 + v) / 27) ↔ P v := by
    rw [Nat.add_comm 56, hvw, Nat.mul_div_cancel_left _ (by decide : 0 < 27)]
    exact hcmp
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 3) (E := 0) (A := 56) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 3 = 27 by decide] using hland

theorem triplingClock53_cofactorRelation {v w : ℕ} (hvw : v + 56 = 27 * w) :
    v + 29 = 27 * (w - 1) := by omega

/-- At clock 53 the signed paths through -5 and -1 fund every lift with
twelve matching binary places in either raw profile. -/
theorem triplingAgreement_of_clockFiftyThreeHigh {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 53 * v) (hv : Odd v) (hhigh : 2 ^ 12 ∣ v + 29)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  refine triplingAgreement_of_clockFiftyThreeWithCofactor hp hW
    hguard hmax hphase hshape hv ?_ hadm hbelow
  intro w hvw hwres hraw
  clear hguard hmax hphase hshape hv hadm
  have hwlo : w % 81 = 17 := by
    rw [← Nat.mod_mod_of_dvd w (by decide : 81 ∣ 1594323), hwres]
  have hrelation := triplingClock53_cofactorRelation hvw
  rw [hrelation, show (2 : ℕ) ^ 12 = 4096 by decide] at hhigh
  obtain ⟨x, hx⟩ := (by decide : Nat.Coprime 4096 27).dvd_of_dvd_mul_left hhigh
  have hwpos : 1 ≤ w := calc
    1 ≤ 591317 := by decide
    _ = w % 1594323 := hwres.symm
    _ ≤ w := Nat.mod_le _ _
  have hwx : w = 1 + 4096 * x := calc
    w = (w - 1) + 1 := (Nat.sub_add_cancel hwpos).symm
    _ = 1 + 4096 * x := by rw [hx, Nat.add_comm]
  have hxr : x % 81 = 25 := by
    have hm : Nat.ModEq 81 (1 + 4096 * x) (1 + 4096 * 25) := by
      change (1 + 4096 * x) % 81 = 17
      rwa [← hwx]
    exact (Nat.ModEq.add_left_cancel' 1 hm).cancel_left_of_coprime (by decide)
  have hscaled : v + 29 = 110592 * x := by rw [hrelation, hx]; ring
  have hvx : 110592 * x - 29 = v := by rw [← hscaled, Nat.add_sub_cancel]
  have hprice : 2 ^ 23 * (110592 * x - 29) ≤ 2 ^ d * u := by
    rw [hvx]
    exact (Nat.mul_le_mul_right v (by decide : (2 : ℕ) ^ 23 ≤ 2 ^ 25)).trans hraw
  have hcmp := triplingClock53_twoAnchorHigh hp hW hxr hprice hbelow
  rwa [← hwx, hvx] at hcmp

#print axioms triplingClock53_twoAnchorHigh
#print axioms triplingAgreement_of_clockFiftyThreeWithCofactor
#print axioms triplingAgreement_of_clockFiftyThreeHigh

end CollatzConjecture
