import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

/-- The cofactor with ten bits at the center one and forty forced ternary digits. -/
def triplingClock25CenterOneCofactor : EarlySignedAffine :=
  ⟨11053065778073864361985, 12449449430074295092224⟩

/-- The protected comparison base `(2^53 * (v - 1) - 3593264047604802456) / 3^37`. -/
def triplingClock25CenterOneHelper : EarlySignedAffine :=
  ⟨221098654729557245944, 249031044995078946816⟩

def triplingClock25CenterOneLanding : EarlySignedAffine :=
  ⟨191677070852133602716, 215892499727278669824⟩

private def clock25CenterOnePrice : EarlySignedAffine :=
  ⟨1842177629678977393664, 2074908238345715848704⟩

private def clock25CenterOneLower : EarlySignedAffine :=
  ⟨10794009548900258167, 12157665459056928801⟩

private def clock25CenterOneUpper : EarlySignedAffine :=
  ⟨32382028646700774502, 36472996377170786403⟩

private theorem clock25CenterOneLeftChecked :
    earlySignedCheck clock25CenterOnePrice clock25CenterOneLower 0 (20, 0)
      triplingClock25CenterOneLanding [] = true := by decide

private theorem clock25CenterOneRightChecked :
    triplingFundedAffineCheck clock25CenterOnePrice clock25CenterOneUpper (63, 0)
      triplingClock25CenterOneCofactor
      [⟨triplingClock25CenterOneHelper, false, false, 9, 62⟩] = true := by decide

/-- The common paid entry through ten bits leaves an integer and its `3a+1`
label. Both joins and the unraised helper price hold along the whole progression. -/
theorem triplingClock25_centerOneContacts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % triplingClock25CenterOneCofactor.stride = triplingClock25CenterOneCofactor.seed)
    (hraw : v ≤ 6 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    (P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P ((1023 + v) / 1024)) ∧
      (P v ↔ P (3 * ((1023 + v) / 1024) + 1)) := by
  let j := v / triplingClock25CenterOneCofactor.stride
  have hv : triplingClock25CenterOneCofactor.value j = v := by
    change triplingClock25CenterOneCofactor.seed + triplingClock25CenterOneCofactor.stride * j = v
    rw [← hres]
    exact Nat.mod_add_div _ _
  have hbudget : clock25CenterOnePrice.value j ≤ b := by
    rw [← hv] at hraw
    change 11053065778073864361985 + 12449449430074295092224 * j ≤ 6 * b at hraw
    change 1842177629678977393664 + 2074908238345715848704 * j ≤ b
    omega
  have hf : triplingClock25CenterOneLanding.value j = (104444 + 2 ^ 10 * v) / 3 ^ 10 := by
    rw [← hv]
    change 191677070852133602716 + 215892499727278669824 * j =
      (104444 + 1024 * (11053065778073864361985 + 12449449430074295092224 * j)) / 59049
    omega
  have ha : clock25CenterOneLower.value j = (1023 + v) / 1024 := by
    rw [← hv]
    change 10794009548900258167 + 12157665459056928801 * j =
      (1023 + (11053065778073864361985 + 12449449430074295092224 * j)) / 1024
    omega
  have hu : clock25CenterOneUpper.value j = 3 * ((1023 + v) / 1024) + 1 := by
    rw [← ha]
    change 32382028646700774502 + 36472996377170786403 * j =
      3 * (10794009548900258167 + 12157665459056928801 * j) + 1
    omega
  have hl := earlySignedCheck_sound hp hW clock25CenterOneLeftChecked j hbudget hbelow
  have hr := triplingAgreement_of_fundedAffineCheck hp hW clock25CenterOneRightChecked hbudget hbelow
  exact ⟨by rwa [hf, ha] at hl, by rwa [hv, hu] at hr⟩

private theorem clock25CenterOneResidue {D u v : ℕ} (hD : 40 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hbinary : v % 1024 = 1) :
    v % triplingClock25CenterOneCofactor.stride = triplingClock25CenterOneCofactor.seed := by
  have hodd : Odd v := by
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 1024), hbinary]
  have htri := triplingUpperCofactorResidue (m := 40) (r := triplingClock25CenterOneCofactor.seed)
    hD (by decide) hshape hodd (by decide)
  have ht := htri.of_dvd (by decide : (3 : ℕ) ^ 40 ∣ 2 * 3 ^ 40)
  have hb : Nat.ModEq 1024 v triplingClock25CenterOneCofactor.seed := hbinary.trans (by decide)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 1024 (3 ^ 40))).mp ⟨hb, ht⟩
  change v % triplingClock25CenterOneCofactor.stride =
    triplingClock25CenterOneCofactor.seed % triplingClock25CenterOneCofactor.stride at hm
  exact hm.trans (by decide)

private theorem clock25CenterOneRawPrice {d D u v : ℕ} (hD : 40 ≤ D) (hmax : D ≤ 42)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) :
    v ≤ 6 * (2 ^ d * u) := by
  have hsmall : (3 : ℕ) ^ D ≤ 6 * 2 ^ (D + 22) := by interval_cases D <;> decide
  have hpow : (2 : ℕ) ^ (D + 22) ≤ 2 ^ (d + 25) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcoef := hsmall.trans (Nat.mul_le_mul_left 6 hpow)
  have hb : (3 : ℕ) ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 25) * v := by
    rw [Nat.mul_left_comm, hshape, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← pow_add]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [Nat.mul_left_comm (3 ^ D) 6, hb]
  calc
    _ ≤ (6 * 2 ^ (d + 25)) * v := Nat.mul_le_mul_right v hcoef
    _ = 6 * (2 ^ (d + 25) * v) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- At clock 25, ten bits of the center-one shift provide a return whenever
the resulting affine pair `a, 3a+1` agrees. -/
theorem triplingAgreement_of_clockTwentyFiveCenterOneReturnWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 40 ≤ D) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbinary : v % 1024 = 1) (hgap : P ((1023 + v) / 1024) ↔ P (3 * ((1023 + v) / 1024) + 1))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hleft, hright⟩ := triplingClock25_centerOneContacts hp hW
    (clock25CenterOneResidue hD hshape hbinary) (clock25CenterOneRawPrice hD hmax hphase hshape) hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW (g := 25) (by omega) hmax hphase (by decide)
    hshape hadm (hleft.trans (hgap.trans hright.symm)) hbelow

/-- With eleven bits the intervening label is odd and the two arms join freely. -/
theorem triplingAgreement_of_clockTwentyFiveCenterOneReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 40 ≤ D) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbinary : v % 2048 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hbin : v % 1024 = 1 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 1024 ∣ 2048), hbinary]
  apply triplingAgreement_of_clockTwentyFiveCenterOneReturnWith hp hW hD hmax hphase hshape hadm hbin _ hbelow
  let a := (1023 + v) / 1024
  have hrepr := Nat.mod_add_div v 2048
  rw [hbinary] at hrepr
  have ha : Odd a := by
    rw [Nat.odd_iff]
    change (1023 + v) / 1024 % 2 = 1
    omega
  have hEven : Even (3 * a + 1) := by
    rw [Nat.even_iff]
    have h := Nat.odd_iff.mp ha
    omega
  have hleft : P a ↔ P ((3 * a + 1) / 2) := by
    simpa only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ha)] using hp a
  have hright : P (3 * a + 1) ↔ P ((3 * a + 1) / 2) := by
    simpa only [shortcutStep, ite_eq_left hEven] using hp (3 * a + 1)
  exact hleft.trans hright.symm

#print axioms triplingClock25_centerOneContacts
#print axioms triplingAgreement_of_clockTwentyFiveCenterOneReturnWith
#print axioms triplingAgreement_of_clockTwentyFiveCenterOneReturn

end CollatzConjecture
