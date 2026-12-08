import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

private theorem clock26EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The mixed landings of the early shallow references at clock 26. -/
def triplingClockTwentySixEarlyExcess : ℕ → ℕ
  | 2 => 12 | 3 => 11 | 4 => 9 | 5 => 9 | 6 => 8 | 7 => 6 | 8 => 6 | 9 => 5 | 10 => 4 | _ => 0

private theorem clock26EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 26 0 (triplingClockTwentySixEarlyExcess D.val) 2 1 := by decide

theorem triplingClockTwentySixEarlyLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) :
    shortcutStep^[26] u = 2 + 3 ^ triplingClockTwentySixEarlyExcess D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (26 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  have h := clock26EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (by omega : 0 ≤ D) hx h.1 h.2

private theorem clock26EarlyCoefficient : ∀ D : Fin 11, 6 ≤ D.val →
    3 ^ D.val * 131072 ≤ 2 ^ (D.val - 3 + 26) := by decide

private theorem clock26EarlyBudget {d D u v : ℕ} (hlo : 6 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) :
    131072 * v ≤ 2 ^ d * u := by
  have hcoeff := (clock26EarlyCoefficient ⟨D, by omega⟩ hlo).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 26 ≤ d + 26))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 26) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock26D63Checked :
    triplingFundedAffineCheck ⟨131072 * 6725, 131072 * 13122⟩ ⟨6561 * 6725 + 2, 6561 * 13122⟩
      (23, 0) ⟨6725, 13122⟩
      [⟨⟨696461590, 1358954496⟩, true, false, 0, 23⟩] = true := by decide

private theorem clock26D64Checked :
    triplingFundedAffineCheck ⟨131072 * 12557, 131072 * 13122⟩ ⟨6561 * 12557 + 2, 6561 * 13122⟩
      (23, 0) ⟨12557, 13122⟩
      [⟨⟨1300441366, 1358954496⟩, true, false, 0, 23⟩] = true := by decide

private theorem clock26D74Checked :
    triplingFundedAffineCheck ⟨131072 * 14015, 131072 * 39366⟩ ⟨729 * 14015 + 2, 729 * 39366⟩
      (22, 0) ⟨14015, 39366⟩
      [⟨⟨241906051, 679477248⟩, true, false, 0, 22⟩] = true := by decide

private theorem clock26D75Checked :
    triplingFundedAffineCheck ⟨131072 * 22763, 131072 * 39366⟩ ⟨729 * 22763 + 2, 729 * 39366⟩
      (22, 0) ⟨22763, 39366⟩
      [⟨⟨392900995, 679477248⟩, true, false, 0, 22⟩] = true := by decide

private theorem clock26D85Checked :
    triplingFundedAffineCheck ⟨131072 * 44633, 131072 * 118098⟩ ⟨729 * 44633 + 2, 729 * 118098⟩
      (22, 0) ⟨44633, 118098⟩
      [⟨⟨770388355, 2038431744⟩, true, false, 0, 22⟩] = true := by decide

private theorem clock26D86Checked :
    triplingFundedAffineCheck ⟨131072 * 57755, 131072 * 118098⟩ ⟨729 * 57755 + 2, 729 * 118098⟩
      (19, 1) ⟨57755, 118098⟩
      [⟨⟨5192110, 10616832⟩, false, false, 1, 17⟩,
       ⟨⟨2190412, 4478976⟩, false, false, 17, 11⟩,
       ⟨⟨186915151, 382205952⟩, true, false, 11, 19⟩] = true := by decide

private theorem clock26D96Checked :
    triplingFundedAffineCheck ⟨131072 * 149609, 131072 * 354294⟩ ⟨243 * 149609 + 2, 243 * 354294⟩
      (19, 1) ⟨149609, 354294⟩
      [⟨⟨4787488, 11337408⟩, false, false, 1, 6⟩,
       ⟨⟨1452559312, 3439853568⟩, true, false, 6, 19⟩] = true := by decide

private theorem clock26D97Checked :
    triplingFundedAffineCheck ⟨131072 * 346439, 131072 * 354294⟩ ⟨243 * 346439 + 2, 243 * 354294⟩
      (21, 0) ⟨346439, 354294⟩
      [⟨⟨332206327, 339738624⟩, true, false, 0, 21⟩] = true := by decide

private theorem clock26D107Checked :
    triplingFundedAffineCheck ⟨131072 * 307073, 131072 * 1062882⟩ ⟨81 * 307073 + 2, 81 * 1062882⟩
      (23, 0) ⟨307073, 1062882⟩
      [⟨⟨392610124, 1358954496⟩, true, false, 0, 23⟩] = true := by decide

private theorem clock26D108Checked :
    triplingFundedAffineCheck ⟨131072 * 70877, 131072 * 1062882⟩ ⟨81 * 70877 + 2, 81 * 1062882⟩
      (23, 0) ⟨70877, 1062882⟩
      [⟨⟨90620236, 1358954496⟩, true, false, 0, 23⟩] = true := by decide

private theorem clock26EarlyChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {v b r s C : ℕ} {rows : List TriplingFundedAffineStep} {finish : ℕ × ℕ}
    (hcheck : triplingFundedAffineCheck ⟨131072 * r, 131072 * s⟩ ⟨C * r + 2, C * s⟩
      finish ⟨r, s⟩ rows = true)
    (hres : v % s = r) (hprice : 131072 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + C * v) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨131072 * r, 131072 * s⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hprice
  have h := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  change P (r + s * j) ↔ P (C * r + 2 + (C * s) * j) at h
  rw [hv]
  convert h using 2
  ring

theorem triplingAgreement_of_clockTwentySixEarlyCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 6 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : 131072 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockTwentySixEarlyExcess D * v) := by
  interval_cases D
  · rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
    · have hr : v % 13122 = 6725 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 6561 * v)
      exact clock26EarlyChart hp hW (C := 6561) clock26D63Checked hr hprice hbelow
    · have hr : v % 13122 = 12557 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 6561 * v)
      exact clock26EarlyChart hp hW (C := 6561) clock26D64Checked hr hprice hbelow
  · rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
    · have hr : v % 39366 = 14015 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 729 * v)
      exact clock26EarlyChart hp hW (C := 729) clock26D74Checked hr hprice hbelow
    · have hr : v % 39366 = 22763 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 729 * v)
      exact clock26EarlyChart hp hW (C := 729) clock26D75Checked hr hprice hbelow
  · rcases (show d = 5 ∨ d = 6 by omega) with rfl | rfl
    · have hr : v % 118098 = 44633 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 729 * v)
      exact clock26EarlyChart hp hW (C := 729) clock26D85Checked hr hprice hbelow
    · have hr : v % 118098 = 57755 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 729 * v)
      exact clock26EarlyChart hp hW (C := 729) clock26D86Checked hr hprice hbelow
  · rcases (show d = 6 ∨ d = 7 by omega) with rfl | rfl
    · have hr : v % 354294 = 149609 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 243 * v)
      exact clock26EarlyChart hp hW (C := 243) clock26D96Checked hr hprice hbelow
    · have hr : v % 354294 = 346439 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 243 * v)
      exact clock26EarlyChart hp hW (C := 243) clock26D97Checked hr hprice hbelow
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl
    · have hr : v % 1062882 = 307073 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 81 * v)
      exact clock26EarlyChart hp hW (C := 81) clock26D107Checked hr hprice hbelow
    · have hr : v % 1062882 = 70877 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 81 * v)
      exact clock26EarlyChart hp hW (C := 81) clock26D108Checked hr hprice hbelow

/-- All shallow phases from six through ten at clock 26 have a funded
whole-progression return under the same rank. -/
theorem triplingAgreement_of_clockTwentySixEarlyReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 6 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 26 * v by positivity)) hshape
  have hl := (clock26EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock26EarlyLabel hp (triplingClockTwentySixEarlyLanding (by omega) hhi hshape))
  have hcmp := triplingAgreement_of_clockTwentySixEarlyCofactor hp hW hlo hhi hphase hshape hv hadm
    (clock26EarlyBudget hlo hhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 26) hphase hshape).symm)

#print axioms triplingClockTwentySixEarlyLanding
#print axioms triplingAgreement_of_clockTwentySixEarlyCofactor
#print axioms triplingAgreement_of_clockTwentySixEarlyReturn

end CollatzConjecture
