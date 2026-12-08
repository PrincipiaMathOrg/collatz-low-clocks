import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentyNineAffine

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private def clock25DyadicBudget : EarlySignedAffine := ⟨205701134, 229582512⟩

private theorem clock25DyadicChecked :
    earlySignedCheck clock25DyadicBudget ⟨21403036, 23887872⟩ 0 (4, 3)
      ⟨1234206805, 1377495072⟩
      [⟨1369794168, 21, 0, 2, true, 5, 21, false⟩,
       ⟨42806073, 16, 0, 1, true, 11, 6, false⟩] = true := by decide

/-- Two fixed-clock comparisons suffice on the forced progression
when 3*v+1 is divisible by 32. -/
theorem triplingAgreement_of_clockTwentyFiveDyadicCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1377495072 = 1234206805) (hprice : v ≤ 6 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 1377495072
  have hv : v = 1234206805 + 1377495072 * j := by
    rw [← hres]
    exact (Nat.mod_add_div v 1377495072).symm
  have hfund : clock25DyadicBudget.value j ≤ b := by
    change 205701134 + 229582512 * j ≤ b
    rw [hv] at hprice
    omega
  have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 = 21403036 + 23887872 * j := by
    rw [hv]
    norm_num
    omega
  have hpath := earlySignedCheck_sound hp hW clock25DyadicChecked j hfund hbelow
  change P (1234206805 + 1377495072 * j) ↔ P (21403036 + 23887872 * j) at hpath
  rw [← hv, ← hF] at hpath
  exact hpath.symm

private theorem clock25Dyadic_residue {D u v : ℕ} (hD : 16 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hdiv : 32 ∣ 3 * v + 1) :
    v % 1377495072 = 1234206805 := by
  have hternary : v % (2 * 3 ^ 16) = 28898617 :=
    triplingUpperCofactorResidue (m := 16) (r := 28898617) hD (by decide) hshape hv (by decide)
  have hm : Nat.ModEq (3 ^ 16) v 1234206805 := by
    change v % 43046721 = _
    rw [← Nat.mod_mod_of_dvd v (by decide : 43046721 ∣ 2 * 3 ^ 16), hternary]
    decide
  have hmod : v % 32 = 21 := by
    have hzero := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have hm32 : Nat.ModEq 32 v 1234206805 := hmod
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 (3 ^ 16))).mp ⟨hm32, hm⟩
  exact hh

theorem triplingAgreement_of_clockTwentyFiveDyadicReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hdiv : 32 ∣ 3 * v + 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres := clock25Dyadic_residue (by omega : 16 ≤ D) hshape hv hdiv
  have hprice := triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6) hmax hD hshape (by decide)
  have hpath := triplingAgreement_of_clockTwentyFiveDyadicCofactor hp hW hres (by simpa using hprice) hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hmax hD (by decide) hshape hadm hpath hbelow

#print axioms triplingAgreement_of_clockTwentyFiveDyadicCofactor
#print axioms triplingAgreement_of_clockTwentyFiveDyadicReturn

end CollatzConjecture
