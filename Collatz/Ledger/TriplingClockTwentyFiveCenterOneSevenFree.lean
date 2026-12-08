import Collatz.Ledger.TriplingClockTwentyFiveFundedDeep
import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

def triplingClock25CenterOneSevenFreeCofactor : EarlySignedAffine :=
  ⟨9496884599314577475457, 12449449430074295092224⟩

def triplingClock25CenterOneSevenFreeHelper : EarlySignedAffine :=
  ⟨189969774105172377592, 249031044995078946816⟩

def triplingClock25CenterOneSevenFreeLanding : EarlySignedAffine :=
  ⟨164690508386223768988, 215892499727278669824⟩

private def clock25CenterOneSevenFreePrice : EarlySignedAffine :=
  ⟨189969774105172377593, 249031044995078946816⟩

private theorem clock25CenterOneSevenFreeChecked :
    triplingFundedAffineCheck clock25CenterOneSevenFreePrice triplingClock25CenterOneSevenFreeLanding (62, 19)
      triplingClock25CenterOneSevenFreeCofactor
      [⟨triplingClock25CenterOneSevenFreeHelper, false, false, 10, 63⟩] = true := by decide

private theorem clock25CenterOneSevenFreeResidue {D u v : ℕ} (hD : 40 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hbin : v % 1024 = 897) :
    v % triplingClock25CenterOneSevenFreeCofactor.stride = triplingClock25CenterOneSevenFreeCofactor.seed := by
  have hodd : Odd v := by
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 1024), hbin]
  have ht := triplingUpperCofactorResidue (m := 40) (r := triplingClock25CenterOneSevenFreeCofactor.seed)
    hD (by decide) hshape hodd (by decide)
  have ht' := ht.of_dvd (by decide : (3 : ℕ) ^ 40 ∣ 2 * 3 ^ 40)
  have hb : Nat.ModEq 1024 v triplingClock25CenterOneSevenFreeCofactor.seed := hbin.trans (by decide)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 1024 (3 ^ 40))).mp ⟨hb, ht'⟩
  change v % triplingClock25CenterOneSevenFreeCofactor.stride =
    triplingClock25CenterOneSevenFreeCofactor.seed % triplingClock25CenterOneSevenFreeCofactor.stride at hm
  exact hm.trans (by decide)

/-- Two ordinary gap-three mergers retime the center-one helper through the
shorter binary displacement. The resulting single paid edge uses unit weight. -/
theorem triplingClock25_centerOneSevenFreeContacts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 40 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v)
    (hbin : v % 1024 = 897) (hraw : v ≤ 6 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  have hres := clock25CenterOneSevenFreeResidue hD hshape hbin
  let j := v / triplingClock25CenterOneSevenFreeCofactor.stride
  have hv : triplingClock25CenterOneSevenFreeCofactor.value j = v := by
    unfold EarlySignedAffine.value
    rw [← hres]
    exact Nat.mod_add_div v triplingClock25CenterOneSevenFreeCofactor.stride
  have hfund : clock25CenterOneSevenFreePrice.value j ≤ b := by
    have hcost : 6 * clock25CenterOneSevenFreePrice.value j ≤ triplingClock25CenterOneSevenFreeCofactor.value j := by
      unfold clock25CenterOneSevenFreePrice triplingClock25CenterOneSevenFreeCofactor EarlySignedAffine.value
      rw [mul_add, ← mul_assoc]
      exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right j (by decide))
    exact Nat.le_of_mul_le_mul_left (hcost.trans (hv.symm ▸ hraw)) (by decide)
  have hf : (104444 + 2 ^ 10 * v) / 3 ^ 10 = triplingClock25CenterOneSevenFreeLanding.value j := by
    rw [← hv]
    have he : 104444 + 2 ^ 10 * triplingClock25CenterOneSevenFreeCofactor.value j =
        3 ^ 10 * triplingClock25CenterOneSevenFreeLanding.value j := by
      simp only [EarlySignedAffine.value, triplingClock25CenterOneSevenFreeCofactor,
        triplingClock25CenterOneSevenFreeLanding]
      ring
    rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have h := triplingAgreement_of_fundedAffineCheck hp hW clock25CenterOneSevenFreeChecked hfund hbelow
  rw [← hf, hv] at h
  exact h.symm

/-- The class `v % 1024 = 897` at clock 25 closes with the existing eighteen-bit
drop and one protected comparison. -/
theorem triplingAgreement_of_clockTwentyFiveCenterOneSevenFreeReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 40 ≤ D) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbin : v % 1024 = 897) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hraw : v ≤ 6 * (2 ^ d * u) := by
    simpa only [one_mul] using triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6)
      hmax hphase hshape (by decide)
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW (by omega : 19 ≤ d) hmax hphase
    (by decide) hshape hadm (triplingClock25_centerOneSevenFreeContacts hp hW hD hshape hbin hraw hbelow) hbelow

#print axioms triplingClock25_centerOneSevenFreeContacts
#print axioms triplingAgreement_of_clockTwentyFiveCenterOneSevenFreeReturn

end CollatzConjecture
