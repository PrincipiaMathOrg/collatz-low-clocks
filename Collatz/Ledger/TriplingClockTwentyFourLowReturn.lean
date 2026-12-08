import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

/-- Raw multiples of the cofactor that fund the full low-phase chains at clock 24. -/
def triplingClockTwentyFourLowPrice : ℕ → ℕ → ℕ
  | 3, 0 => 262145
  | 3, _ => 786433
  | 4, 1 => 331776
  | 4, _ => 589824
  | 5, 2 => 55296
  | _, _ => 138085

private theorem clock24LowCoefficient : ∀ (D : Fin 6) (d : Fin 4), 3 ≤ D.val →
    (D.val = d.val + 2 ∨ D.val = d.val + 3) →
    3 ^ D.val * triplingClockTwentyFourLowPrice D.val d.val ≤ 2 ^ (d.val + 24) := by decide

theorem triplingClockTwentyFourLowPrice_le_base {d D u v : ℕ}
    (hlo : 3 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 24 * v) :
    triplingClockTwentyFourLowPrice D d * v ≤ 2 ^ d * u := by
  have hcoeff := clock24LowCoefficient ⟨D, by omega⟩ ⟨d, by omega⟩ hlo hphase
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 24) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

/-- Exact lower landings at clock 24 for phases two through five. -/
def triplingClockTwentyFourLowExcess : ℕ → ℕ
  | 2 => 11 | 3 => 10 | 4 => 8 | 5 => 8 | _ => 0

private theorem clock24LowReferences : ∀ D : Fin 6, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 24 0 (triplingClockTwentyFourLowExcess D.val) 2 1 := by decide

theorem triplingClockTwentyFourLowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 5)
    (hshape : 3 ^ D * u = 1 + 2 ^ 24 * v) :
    shortcutStep^[24] u = 2 + 3 ^ triplingClockTwentyFourLowExcess D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (24 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  have h := clock24LowReferences ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (by omega : 0 ≤ D) hx h.1 h.2

private theorem clock24LowChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {v b r s C price : ℕ} {rows : List TriplingFundedAffineStep} {finish : ℕ × ℕ}
    (hcheck : triplingFundedAffineCheck ⟨price * r, price * s⟩ ⟨C * r + 2, C * s⟩
      finish ⟨r, s⟩ rows = true)
    (hres : v % s = r) (hprice : price * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + C * v) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨price * r, price * s⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hprice
  have h := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  change P (r + s * j) ↔ P (C * r + 2 + (C * s) * j) at h
  rw [hv]
  convert h using 2
  ring

private theorem clock24LowD30Checked :
    triplingFundedAffineCheck ⟨262145 * 197, 262145 * 486⟩ ⟨59049 * 197 + 2, 59049 * 486⟩
      (18, 0) ⟨197, 486⟩
      [⟨⟨67348, 165888⟩, false, false, 1, 11⟩,
       ⟨⟨11224, 27648⟩, true, false, 11, 10⟩,
       ⟨⟨44938, 110592⟩, true, true, 10, 12⟩,
       ⟨⟨3736, 9216⟩, false, true, 10, 8⟩,
       ⟨⟨134488, 331776⟩, false, false, 5, 7⟩,
       ⟨⟨605188, 1492992⟩, false, false, 10, 9⟩,
       ⟨⟨2420740, 5971968⟩, false, false, 9, 11⟩,
       ⟨⟨9682948, 23887872⟩, false, false, 9, 11⟩,
       ⟨⟨43573267, 107495424⟩, true, false, 7, 6⟩,
       ⟨⟨51642370, 127401984⟩, false, false, 13, 18⟩] = true := by decide

private theorem clock24LowD31Checked :
    triplingFundedAffineCheck ⟨786433 * 305, 786433 * 486⟩ ⟨59049 * 305 + 2, 59049 * 486⟩
      (18, 0) ⟨305, 486⟩
      [⟨⟨832852, 1327104⟩, false, false, 0, 13⟩,
       ⟨⟨16865254, 26873856⟩, false, false, 7, 5⟩,
       ⟨⟨1665694, 2654208⟩, true, false, 11, 14⟩,
       ⟨⟨138808, 221184⟩, true, true, 2, 0⟩,
       ⟨⟨208216, 331776⟩, false, false, 4, 3⟩,
       ⟨⟨936964, 1492992⟩, false, false, 10, 9⟩,
       ⟨⟨3747844, 5971968⟩, false, false, 9, 11⟩,
       ⟨⟨14991364, 23887872⟩, false, false, 9, 11⟩,
       ⟨⟨67461139, 107495424⟩, true, false, 7, 6⟩,
       ⟨⟨239861782, 382205952⟩, false, false, 13, 18⟩] = true := by decide

private theorem clock24LowD41Checked :
    triplingFundedAffineCheck ⟨331776 * 1061, 331776 * 1458⟩ ⟨6561 * 1061 + 2, 6561 * 1458⟩
      (13, 0) ⟨1061, 1458⟩
      [⟨⟨15451930, 21233664⟩, false, false, 0, 17⟩,
       ⟨⟨352014283, 483729408⟩, true, false, 14, 9⟩,
       ⟨⟨120718, 165888⟩, true, false, 12, 10⟩,
       ⟨⟨724312, 995328⟩, false, false, 2, 3⟩,
       ⟨⟨3259396, 4478976⟩, false, false, 10, 9⟩,
       ⟨⟨13037572, 17915904⟩, false, false, 9, 11⟩,
       ⟨⟨78225427, 107495424⟩, true, false, 9, 10⟩] = true := by decide

private theorem clock24LowD42Checked :
    triplingFundedAffineCheck ⟨589824 * 1223, 589824 * 1458⟩ ⟨6561 * 1223 + 2, 6561 * 1458⟩
      (13, 0) ⟨1223, 1458⟩
      [⟨⟨626176, 746496⟩, false, false, 0, 9⟩,
       ⟨⟨721354735, 859963392⟩, true, false, 5, 12⟩,
       ⟨⟨360677368, 429981696⟩, true, false, 6, 5⟩,
       ⟨⟨5937076, 7077888⟩, true, false, 3, 5⟩,
       ⟨⟨2504710, 2985984⟩, false, false, 11, 5⟩,
       ⟨⟨3757060, 4478976⟩, false, false, 8, 7⟩,
       ⟨⟨15028228, 17915904⟩, false, false, 9, 11⟩,
       ⟨⟨90169363, 107495424⟩, true, false, 9, 10⟩] = true := by decide

private theorem clock24LowD52Checked :
    triplingFundedAffineCheck ⟨55296 * 899, 55296 * 4374⟩ ⟨6561 * 899 + 2, 6561 * 4374⟩
      (15, 0) ⟨899, 4374⟩
      [⟨⟨2454868, 11943936⟩, false, false, 0, 13⟩,
       ⟨⟨49711078, 241864704⟩, false, false, 7, 5⟩,
       ⟨⟨363682, 1769472⟩, true, false, 11, 15⟩,
       ⟨⟨272764, 1327104⟩, false, false, 11, 9⟩,
       ⟨⟨3682306, 17915904⟩, false, false, 13, 12⟩,
       ⟨⟨9819478, 47775744⟩, false, false, 8, 11⟩] = true := by decide

private theorem clock24LowD53Checked :
    triplingFundedAffineCheck ⟨138085 * 3329, 138085 * 4374⟩ ⟨6561 * 3329 + 2, 6561 * 4374⟩
      (15, 0) ⟨3329, 4374⟩
      [⟨⟨897814, 1179648⟩, true, true, 0, 16⟩,
       ⟨⟨1010044, 1327104⟩, false, false, 12, 9⟩,
       ⟨⟨13635586, 17915904⟩, false, false, 13, 12⟩,
       ⟨⟨36361558, 47775744⟩, false, false, 8, 11⟩] = true := by decide

/-- Every odd cofactor from an admissible low shallow profile at clock 24
reaches the ordinary landing by exact affine contacts with strictly funded comparisons. -/
theorem triplingAgreement_of_clockTwentyFourLowCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 3 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 24 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockTwentyFourLowPrice D d * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockTwentyFourLowExcess D * v) := by
  interval_cases D
  · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 197 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 59049 * v)
      exact clock24LowChart hp hW (C := 59049) clock24LowD30Checked hr hprice hbelow
    · have hr : v % 486 = 305 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 59049 * v)
      exact clock24LowChart hp hW (C := 59049) clock24LowD31Checked hr hprice hbelow
  · rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have hr : v % 1458 = 1061 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 6561 * v)
      exact clock24LowChart hp hW (C := 6561) clock24LowD41Checked hr hprice hbelow
    · have hr : v % 1458 = 1223 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 6561 * v)
      exact clock24LowChart hp hW (C := 6561) clock24LowD42Checked hr hprice hbelow
  · rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
    · have hr : v % 4374 = 899 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 6561 * v)
      exact clock24LowChart hp hW (C := 6561) clock24LowD52Checked hr hprice hbelow
    · have hr : v % 4374 = 3329 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 6561 * v)
      exact clock24LowChart hp hW (C := 6561) clock24LowD53Checked hr hprice hbelow

private theorem clock24LowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The low clock-24 profiles satisfy the weighted tripling agreement. -/
theorem triplingAgreement_of_clockTwentyFourLowReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 3 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 24 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 24 * v by positivity)) hshape
  have hl := (clock24LowLabel hp (shortcutFork_halvings d u)).trans
    (clock24LowLabel hp (triplingClockTwentyFourLowLanding (by omega) hhi hshape))
  have hcmp := triplingAgreement_of_clockTwentyFourLowCofactor hp hW hlo hhi hphase hshape hv hadm
    (triplingClockTwentyFourLowPrice_le_base hlo hhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 24) hphase hshape).symm)

#print axioms triplingClockTwentyFourLowLanding
#print axioms triplingClockTwentyFourLowPrice_le_base
#print axioms triplingAgreement_of_clockTwentyFourLowCofactor
#print axioms triplingAgreement_of_clockTwentyFourLowReturn

end CollatzConjecture
