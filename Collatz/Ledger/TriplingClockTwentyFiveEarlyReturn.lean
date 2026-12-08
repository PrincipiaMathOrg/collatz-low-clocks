import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

private theorem clock25EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The positive landings of the early shallow references at clock 25. -/
def triplingClockTwentyFiveEarlyExcess : ℕ → ℕ
  | 2 => 11 | 3 => 10 | 4 => 8 | 5 => 8 | 6 => 7 | 7 => 5 | 8 => 5 | 9 => 4 | 10 => 3 | _ => 0

private theorem clock25EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 25 0 (triplingClockTwentyFiveEarlyExcess D.val) 1 1 := by decide

theorem triplingClockTwentyFiveEarlyLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) :
    shortcutStep^[25] u = 1 + 3 ^ triplingClockTwentyFiveEarlyExcess D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (25 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  have h := clock25EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (by omega : 0 ≤ D) hx h.1 h.2

private theorem clock25EarlyCoefficient : ∀ D : Fin 11, 6 ≤ D.val →
    3 ^ D.val * 65536 ≤ 2 ^ (D.val - 3 + 25) := by decide

private theorem clock25EarlyBudget {d D u v : ℕ} (hlo : 6 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) :
    65536 * v ≤ 2 ^ d * u := by
  have hcoeff := (clock25EarlyCoefficient ⟨D, by omega⟩ hlo).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 25 ≤ d + 25))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 25) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock25D63Checked :
    triplingFundedAffineCheck ⟨65536 * 6889, 65536 * 13122⟩ ⟨2187 * 6889 + 1, 2187 * 13122⟩
      (22, 0) ⟨6889, 13122⟩
      [⟨⟨356722966, 679477248⟩, true, false, 0, 22⟩] = true := by decide

private theorem clock25D64Checked :
    triplingFundedAffineCheck ⟨65536 * 5431, 65536 * 13122⟩ ⟨2187 * 5431 + 1, 2187 * 13122⟩
      (22, 0) ⟨5431, 13122⟩
      [⟨⟨281225494, 679477248⟩, true, false, 0, 22⟩] = true := by decide

private theorem clock25D74Checked :
    triplingFundedAffineCheck ⟨65536 * 8347, 65536 * 39366⟩ ⟨243 * 8347 + 1, 243 * 39366⟩
      (21, 0) ⟨8347, 39366⟩
      [⟨⟨72036739, 339738624⟩, true, false, 0, 21⟩] = true := by decide

private theorem clock25D75Checked :
    triplingFundedAffineCheck ⟨65536 * 25843, 65536 * 39366⟩ ⟨243 * 25843 + 1, 243 * 39366⟩
      (21, 0) ⟨25843, 39366⟩
      [⟨⟨223031683, 339738624⟩, true, false, 0, 21⟩] = true := by decide

private theorem clock25D85Checked :
    triplingFundedAffineCheck ⟨65536 * 30217, 65536 * 118098⟩ ⟨243 * 30217 + 1, 243 * 118098⟩
      (21, 0) ⟨30217, 118098⟩
      [⟨⟨260780419, 1019215872⟩, true, false, 0, 21⟩] = true := by decide

private theorem clock25D86Checked :
    triplingFundedAffineCheck ⟨65536 * 56461, 65536 * 118098⟩ ⟨243 * 56461 + 1, 243 * 118098⟩
      (18, 1) ⟨56461, 118098⟩
      [⟨⟨1070668, 2239488⟩, false, false, 1, 10⟩,
       ⟨⟨274090978, 573308928⟩, false, false, 10, 18⟩] = true := by decide

private theorem clock25D96Checked :
    triplingFundedAffineCheck ⟨65536 * 122071, 65536 * 354294⟩ ⟨81 * 122071 + 1, 81 * 354294⟩
      (17, 0) ⟨122071, 354294⟩
      [⟨⟨1953136, 5668704⟩, false, false, 0, 4⟩,
       ⟨⟨592595920, 1719926784⟩, true, false, 3, 16⟩] = true := by decide

private theorem clock25D97Checked :
    triplingFundedAffineCheck ⟨65536 * 161437, 65536 * 354294⟩ ⟨81 * 161437 + 1, 81 * 354294⟩
      (20, 0) ⟨161437, 354294⟩
      [⟨⟨77402359, 169869312⟩, true, false, 0, 20⟩] = true := by decide

private theorem clock25D107Checked :
    triplingFundedAffineCheck ⟨65536 * 82705, 65536 * 1062882⟩ ⟨27 * 82705 + 1, 27 * 1062882⟩
      (22, 0) ⟨82705, 1062882⟩
      [⟨⟨52871500, 679477248⟩, true, false, 0, 22⟩] = true := by decide

private theorem clock25D108Checked :
    triplingFundedAffineCheck ⟨65536 * 673195, 65536 * 1062882⟩ ⟨27 * 673195 + 1, 27 * 1062882⟩
      (22, 0) ⟨673195, 1062882⟩
      [⟨⟨430358860, 679477248⟩, true, false, 0, 22⟩] = true := by decide

private theorem clock25EarlyChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {v b r s C : ℕ} {rows : List TriplingFundedAffineStep} {finish : ℕ × ℕ}
    (hcheck : triplingFundedAffineCheck ⟨65536 * r, 65536 * s⟩ ⟨C * r + 1, C * s⟩
      finish ⟨r, s⟩ rows = true)
    (hres : v % s = r) (hprice : 65536 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + C * v) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨65536 * r, 65536 * s⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hprice
  have h := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  change P (r + s * j) ↔ P (C * r + 1 + (C * s) * j) at h
  rw [hv]
  convert h using 2
  ring

theorem triplingAgreement_of_clockTwentyFiveEarlyCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 6 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : 65536 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ triplingClockTwentyFiveEarlyExcess D * v) := by
  interval_cases D
  · rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
    · have hr : v % 13122 = 6889 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 2187 * v)
      exact clock25EarlyChart hp hW (C := 2187) clock25D63Checked hr hprice hbelow
    · have hr : v % 13122 = 5431 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 2187 * v)
      exact clock25EarlyChart hp hW (C := 2187) clock25D64Checked hr hprice hbelow
  · rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
    · have hr : v % 39366 = 8347 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 243 * v)
      exact clock25EarlyChart hp hW (C := 243) clock25D74Checked hr hprice hbelow
    · have hr : v % 39366 = 25843 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 243 * v)
      exact clock25EarlyChart hp hW (C := 243) clock25D75Checked hr hprice hbelow
  · rcases (show d = 5 ∨ d = 6 by omega) with rfl | rfl
    · have hr : v % 118098 = 30217 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 243 * v)
      exact clock25EarlyChart hp hW (C := 243) clock25D85Checked hr hprice hbelow
    · have hr : v % 118098 = 56461 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 243 * v)
      exact clock25EarlyChart hp hW (C := 243) clock25D86Checked hr hprice hbelow
  · rcases (show d = 6 ∨ d = 7 by omega) with rfl | rfl
    · have hr : v % 354294 = 122071 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 81 * v)
      exact clock25EarlyChart hp hW (C := 81) clock25D96Checked hr hprice hbelow
    · have hr : v % 354294 = 161437 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 81 * v)
      exact clock25EarlyChart hp hW (C := 81) clock25D97Checked hr hprice hbelow
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl
    · have hr : v % 1062882 = 82705 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 27 * v)
      exact clock25EarlyChart hp hW (C := 27) clock25D107Checked hr hprice hbelow
    · have hr : v % 1062882 = 673195 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 27 * v)
      exact clock25EarlyChart hp hW (C := 27) clock25D108Checked hr hprice hbelow

/-- All shallow phases from six through ten at clock 25 have a funded
whole-progression return under the same rank. -/
theorem triplingAgreement_of_clockTwentyFiveEarlyReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 6 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 25 * v by positivity)) hshape
  have hl := (clock25EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock25EarlyLabel hp (triplingClockTwentyFiveEarlyLanding (by omega) hhi hshape))
  have hcmp := triplingAgreement_of_clockTwentyFiveEarlyCofactor hp hW hlo hhi hphase hshape hv hadm
    (clock25EarlyBudget hlo hhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 25) hphase hshape).symm)

#print axioms triplingClockTwentyFiveEarlyLanding
#print axioms triplingAgreement_of_clockTwentyFiveEarlyCofactor
#print axioms triplingAgreement_of_clockTwentyFiveEarlyReturn

end CollatzConjecture
