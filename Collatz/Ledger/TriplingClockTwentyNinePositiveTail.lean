import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentyNineAffine
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149LightRational

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private theorem clock29PositiveLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock29PositiveAttachmentChecked :
    earlySignedCheck ⟨63685825, 86093442⟩ ⟨3144979, 4251528⟩ 0 (13, 1)
      ⟨17670556, 23887872⟩ [⟨17670556, 15, 0, 0, false, 0, 0, false⟩] = true := by decide

/-- The eighteen-bit entry pays only its own protected comparison to reach
the lift of the rational reference `-7/243`, whose clock-twelve landing is `1`. -/
theorem triplingClock29_positiveAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v h t : ℕ} (hres : v % 86093442 = 63685825) (hh : 9 ≤ h)
    (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t) (hvprice : v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 14 * v) / 3 ^ 10) ↔ P (1 + 2 ^ (h - 9) * t) := by
  let j := v / 86093442
  let F := (4 * v - 1) / 81
  have hv : v = 63685825 + 86093442 * j := by
    rw [← hres]
    exact (Nat.mod_add_div v 86093442).symm
  have he : (104444 + 2 ^ 14 * v) / 3 ^ 10 = 17670556 + 23887872 * j := by
    rw [hv]
    norm_num
    omega
  have hF : F = 3144979 + 4251528 * j := by
    dsimp only [F]
    rw [hv]
    omega
  have hFnum : 81 * F + 1 = 4 * v := by rw [hF, hv]; omega
  have hbound : (⟨63685825, 86093442⟩ : EarlySignedAffine).value j ≤ b := by
    change 63685825 + 86093442 * j ≤ b
    rwa [← hv]
  have hentry := earlySignedCheck_sound hp hW clock29PositiveAttachmentChecked j hbound hbelow
  change P (17670556 + 23887872 * j) ↔ P (3144979 + 4251528 * j) at hentry
  rw [← he, ← hF] at hentry
  have hscale : (3 : ℕ) ^ 5 * F + 7 = 2 ^ (12 + (h - 9)) * t := by
    rw [show 12 + (h - 9) = 2 + (h + 1) by omega, pow_add, mul_assoc, ← hsecondary]
    norm_num
    omega
  have hs : (3 : ℤ) ^ 5 * (F : ℤ) + 7 = 2 ^ (12 + (h - 9)) * (t : ℤ) := by
    exact_mod_cast hscale
  have hcast := shortcutRational_lift_to_integer (M := 5) (k := 12) (H := h - 9)
    (e := 0) (z := 1) hs (by decide) (by decide)
  have hland : shortcutStep^[12] F = 1 + 2 ^ (h - 9) * t := by
    simp only [pow_zero, one_mul] at hcast
    exact_mod_cast hcast
  exact hentry.trans (clock29PositiveLabel hp hland)

private theorem clock29PositiveWindowPrice {h : ℕ} (hh : 25 ≤ h) :
    triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h - 9)) ≤ (2 : ℕ) ^ h := by
  let k := triplingPositiveLightTailEnd (h - 9) - 5
  have hk : 15 + 2 * k ≤ h := by dsimp [k, triplingPositiveLightTailEnd]; omega
  have hone : (1 : ℕ) ≤ 4 ^ k := Nat.succ_le_of_lt (by positivity)
  have hconst : (20 : ℕ) ≤ 2 ^ 14 * 4 ^ k :=
    (by decide : (20 : ℕ) ≤ 2 ^ 14 * 1).trans (Nat.mul_le_mul_left _ hone)
  have hscale : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
  calc
    _ = 20 + 2 ^ 14 * 3 ^ k := rfl
    _ ≤ 2 ^ 14 * 4 ^ k + 2 ^ 14 * 4 ^ k := Nat.add_le_add hconst (Nat.mul_le_mul_left _ hscale)
    _ = 2 ^ (15 + 2 * k) := by rw [pow_add, pow_mul]; ring
    _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hk

private theorem clock29PositiveDyadicBudget {b v h t : ℕ} (hv : Odd v)
    (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t) (hprice : 5 * v ≤ 2 * b) :
    2 ^ h * t ≤ b := by
  have hvpos := hv.pos
  rw [pow_succ, show 2 ^ h * 2 * t = 2 * (2 ^ h * t) by ring] at hsecondary
  omega

/-- The clock-29 return is funded whenever the odd-nine price fits, at any
secondary depth that permits the protected continuation. -/
theorem triplingAgreement_of_clockTwentyNinePositiveTailOfBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t)
    (hh : 25 ≤ h) (ht : Odd t) (hnine : 2 ^ 33 * t ≤ 2 ^ d * u) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 63685825 :=
    triplingUpperCofactorResidue (m := 16) (r := 63685825) (by omega) (by decide) hshape hv (by decide)
  have hprice := triplingUpperCofactor_budget_of_topProfile (A := 5) (B := 2) hmax hD hshape (by decide)
  have hdyadic := clock29PositiveDyadicBudget hv hsecondary hprice
  have hattach := triplingClock29_positiveAttachment hp hW hres (by omega : 9 ≤ h) hsecondary
    (by omega : v ≤ 2 ^ d * u) hbelow
  have hunit : t % 3 ≠ 0 := by
    intro ht0
    have hz : (2 ^ (h + 1) * t) % 3 = 0 := by rw [Nat.mul_mod, ht0, mul_zero]; rfl
    have hone : (3 * v + 1) % 3 = 1 := by omega
    rw [hsecondary, hz] at hone
    contradiction
  have hb := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 _)
  have hcap : 1048576 * triplingPositiveSmallPhaseBase t 13 < W (2 ^ d * u) := by
    have hsmall : 1048576 * triplingPositiveSmallPhaseBase t 13 < 2 ^ 33 * t := by
      have htpos := ht.pos
      norm_num [triplingPositiveSmallPhaseBase, Nat.mul_add, Nat.mul_assoc]
      omega
    exact hsmall.trans_le (hnine.trans hb)
  have hwindow : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h - 9)) * t ≤
      2 ^ d * u := (Nat.mul_le_mul_right t (clock29PositiveWindowPrice hh)).trans hdyadic
  have htail := triplingAgreement_of_lightPositiveHalvingTail hp hW (by omega : 16 ≤ h - 9) ht
    (triplingOddNine_of_unitWithBudget hp hW ht hunit hnine hbelow).symm hcap hwindow hbelow
  have hstep : shortcutStep v = 2 ^ h * t := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hsecondary, pow_succ,
      show 2 ^ h * 2 * t = 2 * (2 ^ h * t) by ring]
    omega
  have htarget : P v ↔ P t := by
    have hfirst := hp v
    rw [hstep] at hfirst
    exact hfirst.trans (clock29PositiveLabel hp (shortcutFork_halvings h t))
  have hconnect := hattach.trans (htail.symm.trans htarget.symm)
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hmax hD (by decide) hshape hadm hconnect hbelow

/-- At secondary depth 33 and beyond the profile funds the continuation
without any residue or weight guard beyond compatible rank. -/
theorem triplingClock29_positiveTailBudget {d D u v h t : ℕ}
    (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v)
    (hv : Odd v) (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t) (hh : 33 ≤ h) :
    2 ^ 33 * t ≤ 2 ^ d * u :=
  (Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide) hh)).trans
    (clock29PositiveDyadicBudget hv hsecondary
      (triplingUpperCofactor_budget_of_topProfile (A := 5) (B := 2) hmax hD hshape (by decide)))

def TriplingClockTwentyNinePositiveTailCovered (b : ℕ) : Prop :=
  b % 9 = 1 ∧ ∃ d D u v h t : ℕ, b = 2 ^ d * u ∧ 19 ≤ d ∧ D ≤ 42 ∧
    (D = d + 2 ∨ D = d + 3) ∧ 3 ^ D * u = 1 + 2 ^ 29 * v ∧ Odd v ∧
    3 * v + 1 = 2 ^ (h + 1) * t ∧ 25 ≤ h ∧ Odd t ∧ 2 ^ 33 * t ≤ b

theorem triplingAgreement_of_clockTwentyNinePositiveTailCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwentyNinePositiveTailCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hadm, d, D, u, v, h, t, rfl, hd, hmax, hD, hshape, hv, hsecondary, hh, ht, hprice⟩ := h
  exact triplingAgreement_of_clockTwentyNinePositiveTailOfBudget hp hW hd hmax hD hshape hv
    hsecondary hh ht hprice hadm hbelow

#print axioms triplingClock29_positiveAttachment
#print axioms triplingAgreement_of_clockTwentyNinePositiveTailOfBudget
#print axioms triplingClock29_positiveTailBudget
#print axioms triplingAgreement_of_clockTwentyNinePositiveTailCovered

end CollatzConjecture
