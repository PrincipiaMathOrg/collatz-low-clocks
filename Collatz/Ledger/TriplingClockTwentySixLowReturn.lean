import Collatz.Ledger.TriplingClockTwentySixEarlyReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

/-- Raw multiples of the cofactor that fund the full low-phase chains at clock 26. -/
def triplingClockTwentySixLowPrice : ℕ → ℕ
  | 2 => 6291488
  | 3 => 1990657
  | _ => 221185

private theorem clock26LowCoefficient : ∀ D : Fin 6, 2 ≤ D.val →
    3 ^ D.val * triplingClockTwentySixLowPrice D.val ≤ 2 ^ (D.val - 3 + 26) := by decide

theorem triplingClockTwentySixLowPrice_le_base {d D u v : ℕ}
    (hlo : 2 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) :
    triplingClockTwentySixLowPrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock26LowCoefficient ⟨D, by omega⟩ hlo).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 26 ≤ d + 26))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 26) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock26LowChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {v b r s C price : ℕ} {rows : List TriplingFundedAffineStep}
    (hcheck : triplingFundedAffineCheck ⟨price * r, price * s⟩ ⟨C * r + 2, C * s⟩
      (13, 0) ⟨r, s⟩ rows = true)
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

private theorem clock26LowD20Checked :
    triplingFundedAffineCheck ⟨6291488 * 65, 6291488 * 162⟩ ⟨531441 * 65 + 2, 531441 * 162⟩
      (13, 0) ⟨65, 162⟩
      [⟨⟨2080, 5184⟩, false, false, 0, 5⟩,
       ⟨⟨7188427, 17915904⟩, false, false, 5, 12⟩,
       ⟨⟨236656, 589824⟩, true, true, 9, 12⟩,
       ⟨⟨88750, 221184⟩, false, true, 9, 6⟩,
       ⟨⟨532486, 1327104⟩, false, false, 12, 13⟩,
       ⟨⟨798724, 1990656⟩, false, true, 8, 7⟩,
       ⟨⟨3194884, 7962624⟩, false, false, 9, 11⟩,
       ⟨⟨12779524, 31850496⟩, false, false, 9, 11⟩,
       ⟨⟨51118084, 127401984⟩, false, false, 9, 11⟩,
       ⟨⟨204472324, 509607936⟩, false, false, 9, 11⟩,
       ⟨⟨388177939, 967458816⟩, true, false, 15, 8⟩] = true := by decide

private theorem clock26LowD30Checked :
    triplingFundedAffineCheck ⟨1990657 * 353, 1990657 * 486⟩ ⟨177147 * 353 + 2, 177147 * 486⟩
      (13, 0) ⟨353, 486⟩
      [⟨⟨11296, 15552⟩, false, false, 0, 5⟩,
       ⟨⟨13012966, 17915904⟩, true, false, 4, 11⟩,
       ⟨⟨8675308, 11943936⟩, false, false, 5, 6⟩,
       ⟨⟨428410, 589824⟩, true, true, 11, 13⟩,
       ⟨⟨963928, 1327104⟩, false, false, 5, 3⟩,
       ⟨⟨4337668, 5971968⟩, false, false, 10, 9⟩,
       ⟨⟨17350660, 23887872⟩, false, false, 9, 11⟩,
       ⟨⟨69402628, 95551488⟩, false, false, 9, 11⟩,
       ⟨⟨277610500, 382205952⟩, false, false, 9, 11⟩,
       ⟨⟨702701587, 967458816⟩, true, false, 13, 8⟩] = true := by decide

private theorem clock26LowD31Checked :
    triplingFundedAffineCheck ⟨1990657 * 137, 1990657 * 486⟩ ⟨177147 * 137 + 2, 177147 * 486⟩
      (13, 0) ⟨137, 486⟩
      [⟨⟨4384, 15552⟩, false, false, 0, 5⟩,
       ⟨⟨7575526, 26873856⟩, true, false, 5, 11⟩,
       ⟨⟨249400, 884736⟩, true, true, 5, 8⟩,
       ⟨⟨374104, 1327104⟩, false, false, 4, 3⟩,
       ⟨⟨1683460, 5971968⟩, false, false, 10, 9⟩,
       ⟨⟨6733828, 23887872⟩, false, false, 9, 11⟩,
       ⟨⟨26935300, 95551488⟩, false, false, 9, 11⟩,
       ⟨⟨107741188, 382205952⟩, false, false, 9, 11⟩,
       ⟨⟨272719891, 967458816⟩, true, false, 13, 8⟩] = true := by decide

private theorem clock26LowD41Checked :
    triplingFundedAffineCheck ⟨221185 * 83, 221185 * 1458⟩ ⟨19683 * 83 + 2, 19683 * 1458⟩
      (13, 0) ⟨83, 1458⟩
      [⟨⟨9442, 165888⟩, false, false, 0, 10⟩,
       ⟨⟨2098, 36864⟩, true, true, 7, 8⟩,
       ⟨⟨12592, 221184⟩, false, true, 2, 3⟩,
       ⟨⟨254980, 4478976⟩, false, false, 11, 9⟩,
       ⟨⟨1019908, 17915904⟩, false, false, 9, 11⟩,
       ⟨⟨4079620, 71663616⟩, false, false, 9, 11⟩,
       ⟨⟨18358291, 322486272⟩, true, false, 7, 6⟩] = true := by decide

private theorem clock26LowD42Checked :
    triplingFundedAffineCheck ⟨221185 * 1217, 221185 * 1458⟩ ⟨19683 * 1217 + 2, 19683 * 1458⟩
      (13, 0) ⟨1217, 1458⟩
      [⟨⟨70895386, 84934656⟩, false, false, 0, 19⟩,
       ⟨⟨255511576, 306110016⟩, true, false, 19, 5⟩,
       ⟨⟨553870, 663552⟩, true, false, 3, 10⟩,
       ⟨⟨3323224, 3981312⟩, false, false, 2, 3⟩,
       ⟨⟨14954500, 17915904⟩, false, false, 10, 9⟩,
       ⟨⟨59817988, 71663616⟩, false, false, 9, 11⟩,
       ⟨⟨269180947, 322486272⟩, true, false, 7, 6⟩] = true := by decide

private theorem clock26LowD52Checked :
    triplingFundedAffineCheck ⟨221185 * 1865, 221185 * 4374⟩ ⟨19683 * 1865 + 2, 19683 * 4374⟩
      (13, 0) ⟨1865, 4374⟩
      [⟨⟨35371, 82944⟩, false, false, 1, 10⟩,
       ⟨⟨424450, 995328⟩, false, false, 0, 2⟩,
       ⟨⟨70732, 165888⟩, false, false, 12, 11⟩,
       ⟨⟨5092696, 11943936⟩, false, false, 0, 3⟩,
       ⟨⟨22917124, 53747712⟩, false, false, 10, 9⟩,
       ⟨⟨91668484, 214990848⟩, false, false, 9, 11⟩,
       ⟨⟨412508179, 967458816⟩, true, false, 7, 6⟩] = true := by decide

private theorem clock26LowD53Checked :
    triplingFundedAffineCheck ⟨221185 * 1379, 221185 * 4374⟩ ⟨19683 * 1379 + 2, 19683 * 4374⟩
      (13, 0) ⟨1379, 4374⟩
      [⟨⟨139492, 442368⟩, false, true, 1, 14⟩,
       ⟨⟨557866, 1769472⟩, false, false, 14, 16⟩,
       ⟨⟨11296774, 35831808⟩, false, false, 15, 13⟩,
       ⟨⟨16945156, 53747712⟩, false, false, 8, 7⟩,
       ⟨⟨67780612, 214990848⟩, false, false, 9, 11⟩,
       ⟨⟨305012755, 967458816⟩, true, false, 7, 6⟩] = true := by decide

/-- Every odd cofactor from an admissible low shallow profile at clock 26
reaches the ordinary landing by exact affine contacts with strictly funded comparisons. -/
theorem triplingAgreement_of_clockTwentySixLowCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockTwentySixLowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockTwentySixEarlyExcess D * v) := by
  interval_cases D
  · have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 65 :=
      triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
    change P v ↔ P (2 + 531441 * v)
    exact clock26LowChart hp hW (C := 531441) clock26LowD20Checked hr hprice hbelow
  · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 353 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 177147 * v)
      exact clock26LowChart hp hW (C := 177147) clock26LowD30Checked hr hprice hbelow
    · have hr : v % 486 = 137 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 177147 * v)
      exact clock26LowChart hp hW (C := 177147) clock26LowD31Checked hr hprice hbelow
  · rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have hr : v % 1458 = 83 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 19683 * v)
      exact clock26LowChart hp hW (C := 19683) clock26LowD41Checked hr hprice hbelow
    · have hr : v % 1458 = 1217 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 19683 * v)
      exact clock26LowChart hp hW (C := 19683) clock26LowD42Checked hr hprice hbelow
  · rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
    · have hr : v % 4374 = 1865 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 19683 * v)
      exact clock26LowChart hp hW (C := 19683) clock26LowD52Checked hr hprice hbelow
    · have hr : v % 4374 = 1379 :=
        triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv (by decide) (by decide) (by decide)
      change P v ↔ P (2 + 19683 * v)
      exact clock26LowChart hp hW (C := 19683) clock26LowD53Checked hr hprice hbelow

private theorem clock26LowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The low clock-26 profiles satisfy the weighted tripling agreement. -/
theorem triplingAgreement_of_clockTwentySixLowReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 5) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 26 * v by positivity)) hshape
  have hl := (clock26LowLabel hp (shortcutFork_halvings d u)).trans
    (clock26LowLabel hp (triplingClockTwentySixEarlyLanding hlo (by omega) hshape))
  have hcmp := triplingAgreement_of_clockTwentySixLowCofactor hp hW hlo hhi hphase hshape hv hadm
    (triplingClockTwentySixLowPrice_le_base hlo hhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 26) hphase hshape).symm)

#print axioms triplingClockTwentySixLowPrice_le_base
#print axioms triplingAgreement_of_clockTwentySixLowCofactor
#print axioms triplingAgreement_of_clockTwentySixLowReturn

end CollatzConjecture
