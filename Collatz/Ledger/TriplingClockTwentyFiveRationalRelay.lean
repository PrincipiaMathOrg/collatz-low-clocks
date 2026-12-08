import Collatz.Ledger.TriplingClockTwentyFiveReserveReturn

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1300

/-- An affine comparison path can attach the cofactor to the rational landing
of the eighteen-bit drop whenever the same affine price fits throughout the progression. -/
theorem triplingAgreement_of_affineRationalDropCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {g scale x : ℕ} {start landing allowance : EarlySignedAffine}
    {finish : ℕ × ℕ} {path : List EarlySignedStep}
    (hcheck : earlySignedCheck allowance landing x finish start path = true)
    (hscale : 0 < scale)
    (hseed : 104444 + 2 ^ (g - 15) * start.seed = 3 ^ 10 * landing.seed)
    (hstride : 2 ^ (g - 15) * start.stride = 3 ^ 10 * landing.stride)
    (hcostSeed : scale * allowance.seed ≤ start.seed)
    (hcostStride : scale * allowance.stride ≤ start.stride)
    {b v : ℕ} (hres : v % start.stride = start.seed) (hprice : v ≤ scale * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ (g - 15) * v) / 3 ^ 10) ↔ P v := by
  let j := v / start.stride
  have hv : start.value j = v := by
    rw [EarlySignedAffine.value, ← hres]
    exact Nat.mod_add_div v start.stride
  have hcost : scale * allowance.value j ≤ start.value j := by
    rw [EarlySignedAffine.value, EarlySignedAffine.value, mul_add, ← mul_assoc]
    exact Nat.add_le_add hcostSeed (Nat.mul_le_mul_right j hcostStride)
  have hraw : start.value j ≤ scale * b := by rwa [hv]
  have hbudget : allowance.value j ≤ b :=
    Nat.le_of_mul_le_mul_left (hcost.trans hraw) hscale
  have hnum : 104444 + 2 ^ (g - 15) * v = 3 ^ 10 * landing.value j := by
    rw [← hv]
    unfold EarlySignedAffine.value
    calc
      _ = (104444 + 2 ^ (g - 15) * start.seed) + (2 ^ (g - 15) * start.stride) * j := by ring
      _ = _ := by rw [hseed, hstride]; ring
  have hlanding : (104444 + 2 ^ (g - 15) * v) / 3 ^ 10 = landing.value j := by
    rw [hnum, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  rw [hlanding, ← hv]
  exact (earlySignedCheck_sound hp hW hcheck j hbudget hbelow).symm

private theorem clock25RationalRelayResidue {D u v h m r seed : ℕ} (hm : m ≤ D)
    (hr : (1 + 2 ^ 25 * r) % 3 ^ m = 0) (hodd : Odd r)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v)
    (hbin : Nat.ModEq (2 ^ h) v seed) (hseed : Nat.ModEq (3 ^ m) r seed) :
    Nat.ModEq (2 ^ h * 3 ^ m) v seed := by
  have htri := (triplingUpperCofactorResidue hm hr hshape hv hodd).of_dvd (dvd_mul_left (3 ^ m) 2)
  have hcop : Nat.Coprime (2 ^ h) (3 ^ m) := ((by decide : Nat.Coprime 2 3).pow_left h).pow_right m
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hbin, htri.trans hseed⟩

private theorem clock25MinusEightyFiveRationalChecked :
    earlySignedCheck ⟨649877871164571641, 7782220156096217088⟩
      ⟨1406908050012908956, 16847578091810193408⟩ 0 (29, 0)
      ⟨81129407661340098475, 971516248772754014208⟩
      [⟨17546702521443434280, 58, 0, 3, true, 19, 58, false⟩] = true := by decide

private theorem clock25MinusSixtyNineRationalChecked :
    earlySignedCheck ⟨2853865904358832724, 4269358515114641664⟩
      ⟨9502156983592971676, 14215144014964850688⟩ 0 (31, 0)
      ⟨547942253636895883195, 819716834902011199488⟩
      [⟨2853865904358832723, 8, 28, 0, false, 14, 8, false⟩,
        ⟨17556915825202102056, 55, 0, 3, true, 6, 53, false⟩] = true := by decide

private theorem clock25MinusEightyFiveRationalCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 32 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v)
    (hb : v % 524288 = 524203) (hprice : v ≤ 120 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  have hbin : Nat.ModEq (2 ^ 19) v 81129407661340098475 := hb
  have hres := clock25RationalRelayResidue (m := 32) (r := 477753028795813)
    hD (by decide) (by decide) hv hshape hbin (by decide)
  exact triplingAgreement_of_affineRationalDropCofactor hp hW (g := 25) (scale := 120)
    clock25MinusEightyFiveRationalChecked (by decide) (by decide) (by decide)
    (by decide) (by decide) hres hprice hbelow

private theorem clock25MinusSixtyNineRationalCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 35 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v)
    (hb : v % 16384 = 16315) (hprice : v ≤ 120 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  have hbin : Nat.ModEq (2 ^ 14) v 547942253636895883195 := hb
  have hres := clock25RationalRelayResidue (m := 35) (r := 96834802849091545)
    hD (by decide) (by decide) hv hshape hbin (by decide)
  exact triplingAgreement_of_affineRationalDropCofactor hp hW (g := 25) (scale := 120)
    clock25MinusSixtyNineRationalChecked (by decide) (by decide) (by decide)
    (by decide) (by decide) hres hprice hbelow

/-- The two rational relay progressions at clock 25. -/
def TriplingClockTwentyFiveRationalRelayGuard (D v : ℕ) : Prop :=
  (32 ≤ D ∧ v % 524288 = 524203) ∨ (35 ≤ D ∧ v % 16384 = 16315)

theorem triplingAgreement_of_clockTwentyFiveRationalRelay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hD : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hguard : TriplingClockTwentyFiveRationalRelayGuard D v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hsmall : v ≤ 6 * (2 ^ d * u) := by
    simpa using triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6)
      hD hphase hshape (by decide)
  have hprice : v ≤ 120 * (2 ^ d * u) :=
    hsmall.trans (Nat.mul_le_mul_right _ (by decide))
  apply triplingAgreement_of_rationalEighteenBitDrop hp hW hd hD hphase (by decide)
    hshape hadm _ hbelow
  rcases hguard with ⟨hlo, hbin⟩ | ⟨hlo, hbin⟩
  · exact clock25MinusEightyFiveRationalCofactor hp hW hlo hshape hv hbin hprice hbelow
  · exact clock25MinusSixtyNineRationalCofactor hp hW hlo hshape hv hbin hprice hbelow

def TriplingClockTwentyFiveRationalRelayCovered (b : ℕ) : Prop :=
  ∃ d D u v : ℕ, 19 ≤ d ∧ d < 40 ∧ D ≤ 42 ∧ (D = d + 2 ∨ D = d + 3) ∧
    b = 2 ^ d * u ∧ 3 ^ D * u = 1 + 2 ^ 25 * v ∧ Odd v ∧
    TriplingClockTwentyFiveRationalRelayGuard D v

theorem triplingAgreement_of_clockTwentyFiveRationalRelayCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (hcovered : TriplingClockTwentyFiveRationalRelayCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, v, hd, _, hD, hphase, rfl, hshape, hv, hguard⟩ := hcovered
  exact triplingAgreement_of_clockTwentyFiveRationalRelay hp hW hd hD hphase hshape hv hadm hguard hbelow

#print axioms triplingAgreement_of_affineRationalDropCofactor
#print axioms triplingAgreement_of_clockTwentyFiveRationalRelay
#print axioms triplingAgreement_of_clockTwentyFiveRationalRelayCovered

end CollatzConjecture
