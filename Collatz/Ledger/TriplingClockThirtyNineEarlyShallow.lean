import Collatz.Ledger.TriplingClockFortyOneShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private def clock39EarlySecondFamily : TriplingAffineCofactorFamily :=
  ⟨162, 109, 2 ^ 33, 9, 0, 3 ^ 17, 0⟩

private theorem clock39EarlySecondChecked :
    (⟨0, 0, [
    ⟨2009205, 12, 0, 4, false, 1, 12, true⟩,
    ⟨502290, 10, 0, 2, false, 6, 4, true⟩,
    ⟨16072776, 15, 0, 3, false, 8, 13, false⟩,
    ⟨8036364, 14, 0, 1, false, 10, 9, false⟩,
    ⟨32145420, 16, 0, 1, false, 9, 11, false⟩,
    ⟨2057306310, 22, 0, 3, false, 9, 15, false⟩,
    ⟨2057306130, 22, 0, 2, false, 18, 18, false⟩,
    ⟨2057306122, 22, 0, 0, false, 8, 8, false⟩,
    ⟨4213362917934, 33, 0, 3, false, 20, 31, false⟩,
    ⟨499925385226, 22, 5, 0, false, 29, 18, false⟩],
      (22, 1)⟩ : TriplingAffineCofactorChart).checked clock39EarlySecondFamily = true := by decide

private theorem clock39EarlySecondComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 109) (hprice : 2 ^ 33 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * v) ↔ P (3 ^ 17 * v) := by
  simpa only [clock39EarlySecondFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39EarlySecondChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock39EarlyThirdLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 415, 2 ^ 33, 9, 0, 3 ^ 16, 0⟩

private theorem clock39EarlyThirdLowerChecked :
    (⟨0, 0, [
    ⟨81592677, 17, 0, 4, false, 1, 17, true⟩,
    ⟨40796274, 16, 0, 1, true, 14, 13, false⟩,
    ⟨10199043, 14, 0, 2, false, 14, 12, false⟩,
    ⟨40796166, 16, 0, 1, false, 0, 2, false⟩,
    ⟨10443817080, 24, 0, 3, false, 8, 16, false⟩,
    ⟨7832862730, 22, 1, 0, false, 22, 20, false⟩,
    ⟨70495764490, 22, 3, 0, false, 20, 20, false⟩,
    ⟨634461880330, 22, 5, 0, false, 20, 20, false⟩],
      (22, 1)⟩ : TriplingAffineCofactorChart).checked clock39EarlyThirdLowerFamily = true := by decide

private theorem clock39EarlyThirdLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 415) (hprice : 2 ^ 33 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * v) ↔ P (3 ^ 16 * v) := by
  simpa only [clock39EarlyThirdLowerFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39EarlyThirdLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock39EarlyThirdUpperFamily : TriplingAffineCofactorFamily :=
  ⟨486, 307, 2 ^ 33, 9, 0, 3 ^ 16, 0⟩

private theorem clock39EarlyThirdUpperChecked :
    (⟨0, 0, [
    ⟨943110, 11, 0, 3, false, 1, 11, false⟩,
    ⟨120717378, 18, 0, 4, false, 0, 7, true⟩,
    ⟨7544836, 14, 0, 0, false, 4, 0, false⟩,
    ⟨965738628, 21, 0, 2, false, 9, 16, false⟩,
    ⟨965738541, 21, 0, 1, false, 19, 19, false⟩,
    ⟨123614527950, 28, 0, 3, false, 19, 26, false⟩,
    ⟨494458110048, 30, 0, 1, false, 24, 26, false⟩,
    ⟨469348909066, 22, 5, 0, false, 28, 20, false⟩],
      (22, 1)⟩ : TriplingAffineCofactorChart).checked clock39EarlyThirdUpperFamily = true := by decide

private theorem clock39EarlyThirdUpperComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 307) (hprice : 2 ^ 33 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * v) ↔ P (3 ^ 16 * v) := by
  simpa only [clock39EarlyThirdUpperFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39EarlyThirdUpperChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock39EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 37, 2 ^ 32, 1, 0, 3 ^ 14, 0⟩

private theorem clock39EarlyFourthChecked :
    (⟨0, 0, [
    ⟨10911753, 16, 0, 4, true, 0, 15, true⟩,
    ⟨5455926, 15, 0, 2, false, 6, 5, false⟩,
    ⟨2727948, 14, 0, 1, false, 8, 7, false⟩,
    ⟨349176204, 21, 0, 3, false, 9, 16, false⟩,
    ⟨349175943, 21, 0, 2, false, 19, 19, false⟩,
    ⟨1396703277, 23, 0, 3, false, 19, 21, false⟩,
    ⟨698351626, 22, 0, 0, false, 11, 10, false⟩,
    ⟨6285164554, 22, 2, 0, false, 20, 20, false⟩],
      (22, 1)⟩ : TriplingAffineCofactorChart).checked clock39EarlyFourthFamily = true := by decide

private theorem clock39EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 37) (hprice : 2 ^ 32 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 14 * v) := by
  simpa only [clock39EarlyFourthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock39EarlySixthFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 199, 2 ^ 32, 1, 0, 3 ^ 13, 0⟩

private theorem clock39EarlySixthChecked :
    (⟨0, 0, [
    ⟨6520833, 16, 0, 2, true, 0, 15, true⟩,
    ⟨52166682, 19, 0, 2, false, 1, 4, false⟩,
    ⟨1669333204, 24, 0, 0, false, 15, 20, false⟩,
    ⟨6677332047, 26, 0, 2, false, 21, 23, false⟩,
    ⟨53418655792, 29, 0, 0, false, 23, 26, false⟩],
      (29, 1)⟩ : TriplingAffineCofactorChart).checked clock39EarlySixthFamily = true := by decide

private theorem clock39EarlySixthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 199) (hprice : 2 ^ 32 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 13 * v) := by
  simpa only [clock39EarlySixthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39EarlySixthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock39EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 199, 2 ^ 27, 1, 0, 3 ^ 11, 0⟩

private theorem clock39EarlySeventhChecked :
    (⟨0, 0, [
    ⟨815104, 13, 1, 0, false, 0, 12, false⟩,
    ⟨569798993988, 34, 0, 3, true, 12, 33, false⟩,
    ⟨2225777322, 26, 0, 1, true, 11, 3, false⟩,
    ⟨5007998998, 24, 2, 0, false, 12, 10, false⟩],
      (24, 1)⟩ : TriplingAffineCofactorChart).checked clock39EarlySeventhFamily = true := by decide

private theorem clock39EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 199) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 11 * v) := by
  simpa only [clock39EarlySeventhFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock39EarlyNinthFamily : TriplingAffineCofactorFamily :=
  ⟨39366, 17695, 2 ^ 27, 1, 0, 3 ^ 10, 0⟩

private theorem clock39EarlyNinthChecked :
    (⟨0, 0, [
    ⟨4638638080, 19, 3, 0, false, 0, 18, false⟩,
    ⟨1407397153744, 32, 0, 0, true, 3, 16, false⟩],
      (32, 1)⟩ : TriplingAffineCofactorChart).checked clock39EarlyNinthFamily = true := by decide

private theorem clock39EarlyNinthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 39366 = 17695) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 10 * v) := by
  simpa only [clock39EarlyNinthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39EarlyNinthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock39EarlyTenthFamily : TriplingAffineCofactorFamily :=
  ⟨118098, 57061, 2 ^ 24, 1, 0, 3 ^ 9, 0⟩

private theorem clock39EarlyTenthChecked :
    (⟨0, 0, [
    ⟨12102475500045, 35, 0, 3, true, 0, 34, false⟩,
    ⟨79777060183, 23, 3, 0, true, 23, 11, false⟩],
      (23, 1)⟩ : TriplingAffineCofactorChart).checked clock39EarlyTenthFamily = true := by decide

private theorem clock39EarlyTenthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 118098 = 57061) (hprice : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 9 * v) := by
  simpa only [clock39EarlyTenthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39EarlyTenthChecked hr
      (Nat.mod_one _).symm hprice hbelow

def triplingClockThirtyNineEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 18 else if D = 3 then 17 else if D ≤ 5 then 15 else
    if D = 6 then 14 else if D ≤ 8 then 12 else if D = 9 then 11 else 10

def triplingClockThirtyNineEarlyShallowPrice (D : ℕ) : ℕ :=
  if D ≤ 3 then 2 ^ 33 else if D ≤ 6 then 2 ^ 32 else if D ≤ 9 then 2 ^ 27 else 2 ^ 24

private theorem clock39EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 39))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 39) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 39) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 39) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 39) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock39EarlyBudgetCheck : ∀ D : Fin 11, 2 ≤ D.val →
    3 ^ D.val * triplingClockThirtyNineEarlyShallowPrice D.val ≤ 2 ^ (D.val - 3 + 39) := by decide

theorem triplingClockThirtyNineEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) :
    triplingClockThirtyNineEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock39EarlyBudgetCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 39 ≤ d + 39))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 39) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock39EarlyPure {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyNineEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ (triplingClockThirtyNineEarlyShallowExponent D - 1) * v) := by
  have h18 : v % 18 = 1 :=
    triplingUpperCofactorResidue (m := 2) (r := 1) hlo (by decide) hshape hv (by decide)
  have hunit : v % 3 ≠ 0 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 18), h18]; decide
  by_cases hsmall : D ≤ 3
  · have h9 : P v ↔ P (9 * v) := (triplingOddNine_of_unitWithBudget hp hW hv hunit
      (by simpa only [triplingClockThirtyNineEarlyShallowPrice, ite_eq_left hsmall] using hprice) hbelow).symm
    rcases (show D = 2 ∨ D = 3 by omega) with rfl | rfl
    · have hd : d = 0 := by omega
      subst d
      have hres : v % 162 = 109 := clock39EarlyLowResidue (r := 109) hshape hadm hv (by decide) (by decide)
        (by decide) (by decide) (by decide)
      exact h9.trans (clock39EarlySecondComparison hp hW hres hprice hbelow)
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · have hres : v % 486 = 415 := clock39EarlyLowResidue (r := 415) hshape hadm hv (by decide) (by decide)
          (by decide) (by decide) (by decide)
        exact h9.trans (clock39EarlyThirdLowerComparison hp hW hres hprice hbelow)
      · have hres : v % 486 = 307 := clock39EarlyLowResidue (r := 307) hshape hadm hv (by decide) (by decide)
          (by decide) (by decide) (by decide)
        exact h9.trans (clock39EarlyThirdUpperComparison hp hW hres hprice hbelow)
  by_cases hmiddle : D ≤ 5
  · have hres : v % 162 = 37 :=
      triplingUpperCofactorResidue (m := 4) (r := 37) (by omega) (by decide) hshape hv (by decide)
    rcases (show D = 4 ∨ D = 5 by omega) with rfl | rfl <;>
      exact clock39EarlyFourthComparison hp hW hres hprice hbelow
  by_cases h6 : D = 6
  · subst D
    have hres : v % 1458 = 199 :=
      triplingUpperCofactorResidue (m := 6) (r := 199) (by decide) (by decide) hshape hv (by decide)
    exact clock39EarlySixthComparison hp hW hres hprice hbelow
  by_cases hmid : D ≤ 8
  · have hres : v % 4374 = 199 :=
      triplingUpperCofactorResidue (m := 7) (r := 199) (by omega) (by decide) hshape hv (by decide)
    rcases (show D = 7 ∨ D = 8 by omega) with rfl | rfl <;>
      exact clock39EarlySeventhComparison hp hW hres hprice hbelow
  rcases (show D = 9 ∨ D = 10 by omega) with rfl | rfl
  · have hres : v % 39366 = 17695 :=
      triplingUpperCofactorResidue (m := 9) (r := 17695) (by decide) (by decide) hshape hv (by decide)
    exact clock39EarlyNinthComparison hp hW hres hprice hbelow
  · have hres : v % 118098 = 57061 :=
      triplingUpperCofactorResidue (m := 10) (r := 57061) (by decide) (by decide) hshape hv (by decide)
    exact clock39EarlyTenthComparison hp hW hres hprice hbelow

theorem triplingClockThirtyNineEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyNineEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ triplingClockThirtyNineEarlyShallowExponent D * v) := by
  let E := triplingClockThirtyNineEarlyShallowExponent D
  have he : 1 ≤ E := by
    dsimp [E, triplingClockThirtyNineEarlyShallowExponent]
    split_ifs <;> decide
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  have hterminal : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h
  exact (clock39EarlyPure hp hW hlo hhi hphase hshape hv hadm hprice hbelow).trans hterminal.symm

private theorem clock39EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 39 0 (triplingClockThirtyNineEarlyShallowExponent D.val) 1 1 := by decide

theorem triplingClockThirtyNineEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) :
    shortcutStep^[39] u = 1 + 3 ^ triplingClockThirtyNineEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (39 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock39EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

private theorem clock39EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockThirtyNineEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock39EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock39EarlyLabel hp (triplingClockThirtyNineEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtyNineEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtyNineEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 39) hphase hshape).symm)

#print axioms triplingClockThirtyNineEarlyShallowBudget
#print axioms triplingClockThirtyNineEarlyShallowComparison
#print axioms triplingClockThirtyNineEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtyNineEarlyShallow

end CollatzConjecture
