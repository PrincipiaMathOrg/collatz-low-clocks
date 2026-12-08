import Collatz.Ledger.GapTwoRationalRestart
import Collatz.Ledger.TriplingAboveReferenceSigned

namespace CollatzConjecture

open Function

private theorem rationalSignedOddPower (m : ℕ) : (3 : ℤ) ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, Int.mul_emod, ih]; decide

/-- A rational reference replay may land at any signed integer, with the exact residual slope. -/
theorem shortcutRational_lift_to_integer {M k H u t e : ℕ} {A z : ℤ}
    (hshape : (3 : ℤ) ^ M * (u : ℤ) + A = 2 ^ (k + H) * (t : ℤ))
    (harrival : (shortcutRationalNumeratorStep ((3 : ℤ) ^ M))^[k] (-A) = 3 ^ M * z)
    (hcount : shortcutRationalOddCount ((3 : ℤ) ^ M) k (-A) = M + e) :
    (shortcutStep^[k] u : ℤ) = z + 2 ^ H * (3 ^ e * (t : ℤ)) := by
  let D : ℤ := 3 ^ M
  have h : D * (u : ℤ) = -A + 2 ^ k * (2 ^ H * (t : ℤ)) := by
    rw [pow_add, mul_assoc] at hshape
    change D * (u : ℤ) + A = _ at hshape
    omega
  apply mul_left_cancel₀ (by dsimp [D]; positivity : D ≠ 0)
  rw [← shortcutRationalNumeratorIterate_mul_nat (rationalSignedOddPower M), h,
    shortcutRationalNumeratorIterate_add_pow]
  change (shortcutRationalNumeratorStep D)^[k] (-A) +
    3 ^ (shortcutRationalOddCount D k (-A)) * (2 ^ H * (t : ℤ)) = _
  rw [harrival, hcount, pow_add]
  dsimp [D]
  ring

/-- Specialize the exact rational replay to any of the three protected signed cycles. -/
theorem shortcutRational_lift_to_signedBasin {M k H u t e : ℕ} {A : ℤ} (s : TriplingSignedBasin)
    (hshape : (3 : ℤ) ^ M * (u : ℤ) + A = 2 ^ (k + H) * (t : ℤ))
    (harrival : (shortcutRationalNumeratorStep ((3 : ℤ) ^ M))^[k] (-A) =
      -(3 ^ M * (s.offset : ℤ)))
    (hcount : shortcutRationalOddCount ((3 : ℤ) ^ M) k (-A) = M + e) :
    shortcutStep^[k] u = (TriplingSignedLift.mk s.offset H e).value t := by
  have hz := shortcutRational_lift_to_integer hshape (z := -(s.offset : ℤ))
    (by simpa only [mul_neg] using harrival) hcount
  have hNat : shortcutStep^[k] u + s.offset = 2 ^ H * (3 ^ e * t) := by
    have hInt : (shortcutStep^[k] u : ℤ) + s.offset = 2 ^ H * (3 ^ e * (t : ℤ)) := by
      rw [hz]
      ring
    exact_mod_cast hInt
  change shortcutStep^[k] u = 2 ^ H * 3 ^ e * t - s.offset
  rw [mul_assoc]
  omega

private theorem rationalSignedLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k u v : ℕ} (h : shortcutStep^[k] u = v) : P u ↔ P v := by
  subst v
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The signed finish budget applies directly to a basin lift supplied by any replay. -/
theorem triplingSigned_finish_of_basinLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {s : TriplingSignedBasin} {h p i unitCost b t : ℕ} (hf : TriplingAboveSignedFinish s h p i unitCost)
    (ht : 0 < t) (hprice : unitCost * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((TriplingSignedLift.mk s.offset h p).value t) ↔ P (3 ^ i * t - 1) := by
  cases hf with
  | direct hs hi =>
      subst s
      subst i
      have hrun := adaptive_odd_shift h (3 ^ p * t) (by positivity)
      rw [show 3 ^ h * (3 ^ p * t) = 3 ^ (h + p) * t by rw [pow_add, mul_assoc]] at hrun
      simpa [TriplingSignedLift.value, TriplingSignedLift.stride, TriplingSignedBasin.offset, mul_assoc]
        using rationalSignedLabel hp hrun
  | mixed m H Q hh hQ hrun hl hr hi hphase hcost =>
      have hcost' := (Nat.mul_lt_mul_of_pos_right hcost ht).trans_le hprice
      have hm := triplingOddRunMixer_link hp hW m hh hQ ht hl hr hcost' hbelow
      rw [← hphase] at hm
      exact (triplingSignedBasin_label hp s ht hrun (by omega) hi).trans hm

private theorem thirdPhaseRationalBudget {u H t : ℕ} (hH : 34 ≤ H) (ht : 0 < t)
    (hshape : 81 * u + 14045 = 2 ^ (H + 5) * t) : 2 ^ (H - 2) * t < u := by
  let x := (2 : ℕ) ^ (H - 2) * t
  have h32 : 32 ≤ H - 2 := by omega
  have hx : (2 : ℕ) ^ 32 ≤ x :=
    (Nat.pow_le_pow_right (by decide) h32).trans (Nat.le_mul_of_pos_right _ ht)
  have hscale : (2 : ℕ) ^ (H + 5) * t = 128 * x := by
    rw [show H + 5 = 7 + (H - 2) by omega, pow_add]
    simp only [x, mul_assoc, show (2 : ℕ) ^ 7 = 128 by decide]
  rw [hscale] at hshape
  change x < u
  omega

/-- Both rational references are usable throughout the entire high-precision cylinder. -/
theorem triplingAgreement_of_depthThreeRationalLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d u H t : ℕ} (hd : d = 0 ∨ d = 1) (hH : 34 ≤ H) (ht : 0 < t)
    (hshape : 81 * u + 14045 = 2 ^ (H + 5) * t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let b := 2 ^ d * u
  let v := (27 * u - 1) / 32
  let C := (2 : ℕ) ^ (H - 2)
  have hu : 0 < u := by have := thirdPhaseRationalBudget hH ht hshape; omega
  have hphase : 3 = d + 2 ∨ 3 = d + 3 := by omega
  have hscale : (2 : ℕ) ^ (H + 5) * t = 32 * (2 ^ H * t) := by
    rw [show H + 5 = 5 + H by omega, pow_add, mul_assoc, show (2 : ℕ) ^ 5 = 32 by decide]
  have hv : 27 * u = 1 + 32 * v := by
    rw [hscale] at hshape
    dsimp [v]
    omega
  have hvshape : 3 * v + 439 = 2 ^ H * t := by rw [hscale] at hshape; omega
  have hLu : (3 : ℤ) ^ 4 * (u : ℤ) + 14045 = 2 ^ (16 + (H - 11)) * (t : ℤ) := by
    rw [show 16 + (H - 11) = H + 5 by omega]
    exact_mod_cast hshape
  have hRv : (3 : ℤ) ^ 1 * (v : ℤ) + 439 = 2 ^ (11 + (H - 11)) * (t : ℤ) := by
    rw [show 11 + (H - 11) = H by omega]
    exact_mod_cast hvshape
  have hL := rationalSignedLabel hp (shortcutRational_lift_to_signedBasin .minusFive
    (e := 3) hLu (by decide) (by decide))
  have hR := rationalSignedLabel hp (shortcutRational_lift_to_signedBasin .minusSeventeen
    (e := 4) hRv (by decide) (by decide))
  have hbudget : C * t < b := by
    change 2 ^ (H - 2) * t < 2 ^ d * u
    have hpow : 0 < (2 : ℕ) ^ d := by positivity
    exact (thirdPhaseRationalBudget hH ht hshape).trans_le
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right u hpow)
  have hFiveCost : (2 : ℕ) ^ (H - 10) * 3 ^ 4 < C := by
    have hEq : C = 2 ^ (H - 10) * 2 ^ 8 := by
      change (2 : ℕ) ^ (H - 2) = 2 ^ (H - 10) * 2 ^ 8
      rw [← pow_add, show H - 10 + 8 = H - 2 by omega]
    rw [hEq]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  have hSeventeenCost : (2 : ℕ) ^ (H - 17) * 3 ^ 9 < C := by
    have hEq : C = 2 ^ (H - 17) * 2 ^ 15 := by
      change (2 : ℕ) ^ (H - 2) = 2 ^ (H - 17) * 2 ^ 15
      rw [← pow_add, show H - 17 + 15 = H - 2 by omega]
    rw [hEq]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  have hf : TriplingAboveSignedFinish .minusFive (H - 11) 3 (H - 13) C :=
    .mixed triplingOddRunMixerFive (H - 10) 4 (by omega) (by decide) (by decide)
      (by change 7 ≤ H - 10; omega) (by change 11 ≤ H - 10; omega)
      (by change 2 * (H - 11) + 3 * 3 = 2 * (H - 10 - 7) + 3 * (4 + 3); omega)
      (by change H - 13 = H - 10 - 11 + (4 + 2 + 2); omega) hFiveCost
  have hs : TriplingAboveSignedFinish .minusSeventeen (H - 11) 4 (H - 18) C :=
    .mixed triplingOddRunMixerSeventeen (H - 17) 9 (by omega) (by decide) (by decide)
      (by change 5 ≤ H - 17; omega) (by change 17 ≤ H - 17; omega)
      (by change 7 * (H - 11) + 11 * 4 = 7 * (H - 17 - 5) + 11 * (9 + 2); omega)
      (by change H - 18 = H - 17 - 17 + (9 + 2 + 5); omega) hSeventeenCost
  have hl := hL.trans (triplingSigned_finish_of_basinLift hp hW hf ht hbudget.le hbelow)
  have hr := hR.trans (triplingSigned_finish_of_basinLift hp hW hs ht hbudget.le hbelow)
  have hw : 1458 * 2 ^ (H - 13 - 1) * t < b := by
    have hEq : C = 2 ^ (H - 13 - 1) * 2 ^ 12 := by
      change (2 : ℕ) ^ (H - 2) = 2 ^ (H - 13 - 1) * 2 ^ 12
      rw [← pow_add, show H - 13 - 1 + 12 = H - 2 by omega]
    have hlt : 1458 * 2 ^ (H - 13 - 1) < C := by
      rw [hEq, mul_comm 1458]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    exact (Nat.mul_lt_mul_of_pos_right hlt ht).trans hbudget
  have bridge := triplingNegativePhase_lightWindow hp hW (i := H - 18) (j := H - 13)
    (by omega) ht (Or.inr ⟨by omega, hw⟩) hbelow
  have hupper := triplingUpperHalving_upperLabel hp hu (g := 5) (by decide) hphase hv
  exact (rationalSignedLabel hp (shortcutFork_halvings d u)).trans
    (hl.trans (bridge.symm.trans (hr.symm.trans hupper.symm)))

/-- The protected signed rational cylinder at phase three and first upper depth five. -/
def TriplingDepthThreeRationalCovered (b : ℕ) : Prop :=
  ∃ d u : ℕ, (d = 0 ∨ d = 1) ∧ b = 2 ^ d * u ∧ 2 ^ 39 ∣ 81 * u + 14045

theorem triplingAgreement_of_depthThreeRationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingDepthThreeRationalCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, hd, rfl, t, ht⟩ := hc
  exact triplingAgreement_of_depthThreeRationalLift hp hW hd (H := 34) (by decide) (by omega) ht hbelow

#print axioms shortcutRational_lift_to_integer
#print axioms shortcutRational_lift_to_signedBasin
#print axioms triplingSigned_finish_of_basinLift
#print axioms triplingAgreement_of_depthThreeRationalLift
#print axioms triplingAgreement_of_depthThreeRationalCovered

end CollatzConjecture
