import Collatz.Ledger.TriplingClockTwentyFiveEarlyReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

/-- Raw multiples of the cofactor that fund the full low-phase chains at clock 25. -/
def triplingClockTwentyFiveLowPrice : ℕ → ℕ
  | 2 => 3359233
  | 3 => 524289
  | 4 => 174769
  | _ => 21846

private theorem clock25LowCoefficient : ∀ D : Fin 6, 2 ≤ D.val →
    3 ^ D.val * triplingClockTwentyFiveLowPrice D.val ≤ 2 ^ (D.val - 3 + 25) := by decide

theorem triplingClockTwentyFiveLowPrice_le_base {d D u v : ℕ}
    (hlo : 2 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) :
    triplingClockTwentyFiveLowPrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock25LowCoefficient ⟨D, by omega⟩ hlo).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 25 ≤ d + 25))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 25) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock25LowChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {v b r s C price : ℕ} {rows : List TriplingFundedAffineStep} {finish : ℕ × ℕ}
    (hcheck : triplingFundedAffineCheck ⟨price * r, price * s⟩ ⟨C * r + 1, C * s⟩
      finish ⟨r, s⟩ rows = true)
    (hres : v % s = r) (hprice : price * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + C * v) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨price * r, price * s⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hprice
  have h := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  change P (r + s * j) ↔ P (C * r + 1 + (C * s) * j) at h
  rw [hv]
  convert h using 2
  ring

private theorem clock25LowD20Checked :
    triplingFundedAffineCheck ⟨3359233 * 49, 3359233 * 162⟩ ⟨177147 * 49 + 1, 177147 * 162⟩
      (9, 0) ⟨49, 162⟩
      [⟨⟨262, 864⟩, false, false, 1, 5⟩,
       ⟨⟨11152, 36864⟩, false, true, 3, 10⟩,
       ⟨⟨75268, 248832⟩, false, false, 11, 9⟩,
       ⟨⟨301060, 995328⟩, false, true, 9, 11⟩,
       ⟨⟨1204228, 3981312⟩, false, false, 9, 11⟩,
       ⟨⟨4816900, 15925248⟩, false, false, 9, 11⟩,
       ⟨⟨21676051, 71663616⟩, true, false, 7, 6⟩,
       ⟨⟨25690114, 84934656⟩, false, false, 13, 18⟩,
       ⟨⟨65028115, 214990848⟩, false, false, 18, 13⟩,
       ⟨⟨86704138, 286654464⟩, false, false, 8, 10⟩,
       ⟨⟨164602387, 544195584⟩, false, false, 7, 0⟩] = true := by decide

private theorem clock25LowD30Checked :
    triplingFundedAffineCheck ⟨524289 * 463, 524289 * 486⟩ ⟨59049 * 463 + 1, 59049 * 486⟩
      (19, 0) ⟨463, 486⟩
      [⟨⟨17560, 18432⟩, false, true, 1, 11⟩,
       ⟨⟨632152, 663552⟩, false, false, 5, 7⟩,
       ⟨⟨2844676, 2985984⟩, false, false, 10, 9⟩,
       ⟨⟨11378692, 11943936⟩, false, false, 9, 11⟩,
       ⟨⟨45514756, 47775744⟩, false, false, 9, 11⟩,
       ⟨⟨204816403, 214990848⟩, true, false, 7, 6⟩,
       ⟨⟨242745346, 254803968⟩, false, false, 13, 18⟩] = true := by decide

private theorem clock25LowD31Checked :
    triplingFundedAffineCheck ⟨524289 * 31, 524289 * 486⟩ ⟨59049 * 31 + 1, 59049 * 486⟩
      (19, 0) ⟨31, 486⟩
      [⟨⟨496, 7776⟩, false, false, 0, 4⟩,
       ⟨⟨571366, 8957952⟩, true, false, 4, 11⟩,
       ⟨⟨1015768, 15925248⟩, true, false, 8, 12⟩,
       ⟨⟨28216, 442368⟩, true, true, 7, 5⟩,
       ⟨⟨42328, 663552⟩, false, false, 4, 3⟩,
       ⟨⟨190468, 2985984⟩, false, false, 10, 9⟩,
       ⟨⟨761860, 11943936⟩, false, false, 9, 11⟩,
       ⟨⟨3047428, 47775744⟩, false, false, 9, 11⟩,
       ⟨⟨13713427, 214990848⟩, true, false, 7, 6⟩,
       ⟨⟨16252930, 254803968⟩, false, false, 13, 18⟩] = true := by decide

private theorem clock25LowD41Checked :
    triplingFundedAffineCheck ⟨174769 * 895, 174769 * 1458⟩ ⟨6561 * 895 + 1, 6561 * 1458⟩
      (14, 0) ⟨895, 1458⟩
      [⟨⟨67888, 110592⟩, false, true, 1, 12⟩,
       ⟨⟨1374724, 2239488⟩, false, false, 11, 9⟩,
       ⟨⟨5498884, 8957952⟩, false, false, 9, 11⟩,
       ⟨⟨21995524, 35831808⟩, false, false, 9, 11⟩,
       ⟨⟨131973139, 214990848⟩, true, false, 9, 10⟩] = true := by decide

private theorem clock25LowD42Checked :
    triplingFundedAffineCheck ⟨174769 * 247, 174769 * 1458⟩ ⟨6561 * 247 + 1, 6561 * 1458⟩
      (14, 0) ⟨247, 1458⟩
      [⟨⟨74944, 442368⟩, false, false, 1, 14⟩,
       ⟨⟨24281848, 143327232⟩, false, false, 8, 10⟩,
       ⟨⟨43167727, 254803968⟩, false, false, 15, 19⟩,
       ⟨⟨379396, 2239488⟩, false, false, 19, 9⟩,
       ⟨⟨1517572, 8957952⟩, false, false, 9, 11⟩,
       ⟨⟨6070276, 35831808⟩, false, false, 9, 11⟩,
       ⟨⟨36421651, 214990848⟩, true, false, 9, 10⟩] = true := by decide

private theorem clock25LowD52Checked :
    triplingFundedAffineCheck ⟨21846 * 1543, 21846 * 4374⟩ ⟨6561 * 1543 + 1, 6561 * 4374⟩
      (16, 0) ⟨1543, 4374⟩
      [⟨⟨29260, 82944⟩, false, false, 1, 10⟩,
       ⟨⟨936316, 2654208⟩, false, false, 4, 9⟩,
       ⟨⟨12640258, 35831808⟩, false, false, 13, 12⟩,
       ⟨⟨33707350, 95551488⟩, false, false, 8, 11⟩] = true := by decide

private theorem clock25LowD53Checked :
    triplingFundedAffineCheck ⟨21846 * 571, 21846 * 4374⟩ ⟨6561 * 571 + 1, 6561 * 4374⟩
      (16, 0) ⟨571, 4374⟩
      [⟨⟨10828, 82944⟩, false, false, 1, 10⟩,
       ⟨⟨346492, 2654208⟩, false, false, 4, 9⟩,
       ⟨⟨4677634, 35831808⟩, false, false, 13, 12⟩,
       ⟨⟨12473686, 95551488⟩, false, false, 8, 11⟩] = true := by decide

/-- Every odd cofactor from an admissible low shallow profile at clock 25
reaches the ordinary landing by exact affine contacts with strictly funded comparisons. -/
theorem triplingAgreement_of_clockTwentyFiveLowCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockTwentyFiveLowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ triplingClockTwentyFiveEarlyExcess D * v) := by
  interval_cases D
  · have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 49 :=
      triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
    change P v ↔ P (1 + 177147 * v)
    exact clock25LowChart hp hW (C := 177147) clock25LowD20Checked hr hprice hbelow
  · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 463 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 59049 * v)
      exact clock25LowChart hp hW (C := 59049) clock25LowD30Checked hr hprice hbelow
    · have hr : v % 486 = 31 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 59049 * v)
      exact clock25LowChart hp hW (C := 59049) clock25LowD31Checked hr hprice hbelow
  · rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have hr : v % 1458 = 895 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 6561 * v)
      exact clock25LowChart hp hW (C := 6561) clock25LowD41Checked hr hprice hbelow
    · have hr : v % 1458 = 247 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 6561 * v)
      exact clock25LowChart hp hW (C := 6561) clock25LowD42Checked hr hprice hbelow
  · rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
    · have hr : v % 4374 = 1543 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 6561 * v)
      exact clock25LowChart hp hW (C := 6561) clock25LowD52Checked hr hprice hbelow
    · have hr : v % 4374 = 571 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (1 + 6561 * v)
      exact clock25LowChart hp hW (C := 6561) clock25LowD53Checked hr hprice hbelow

private theorem clock25LowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The low clock-25 profiles satisfy the weighted tripling agreement. -/
theorem triplingAgreement_of_clockTwentyFiveLowReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 25 * v by positivity)) hshape
  have hl := (clock25LowLabel hp (shortcutFork_halvings d u)).trans
    (clock25LowLabel hp (triplingClockTwentyFiveEarlyLanding hlo (by omega) hshape))
  have hcmp := triplingAgreement_of_clockTwentyFiveLowCofactor hp hW hlo hhi hphase hshape hv hadm
    (triplingClockTwentyFiveLowPrice_le_base hlo hhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 25) hphase hshape).symm)

#print axioms triplingClockTwentyFiveLowPrice_le_base
#print axioms triplingAgreement_of_clockTwentyFiveLowCofactor
#print axioms triplingAgreement_of_clockTwentyFiveLowReturn

end CollatzConjecture
