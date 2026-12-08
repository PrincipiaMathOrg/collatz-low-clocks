import Collatz.Ledger.TriplingLowSecondaryReplay
import Collatz.Ledger.TriplingPhaseSixRelayFifths

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 350000

private theorem phaseSixHighGap_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An even scaled gap enters the positive tail at the height determined by
the exponent of the ternary multiplier. -/
theorem triplingAgreement_of_scaledEvenGapPositive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h E q : ℕ} (hh : 1 ≤ h) (hprecision : 16 ≤ h - 1 + 2 * E)
    (hq : Odd q) (hunit : q % 3 ≠ 0) (hentry : 2 ^ 33 * q ≤ b)
    (hwindow : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h - 1 + 2 * E)) * q ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ h * q) ↔ P (3 ^ E * (2 ^ h * q) + 2) := by
  let n := h - 1
  let H := n + 2 * E
  let i := H / 2 - 1
  have hcap : 1048576 * triplingPositiveSmallPhaseBase q 13 < W b := by
    have hnum : 1048576 * triplingPositiveSmallPhaseBase q 13 < 2 ^ 33 * q := by
      norm_num [triplingPositiveSmallPhaseBase, Nat.mul_add, Nat.mul_assoc]
      have := hq.pos
      omega
    exact hnum.trans_le (hentry.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hnine := (triplingOddNine_of_unitWithBudget hp hW hq hunit hentry hbelow).symm
  have htail := triplingAgreement_of_lightPositiveHalvingTail hp hW
    (n := H) hprecision hq hnine hcap hwindow hbelow
  have hlarge := triplingRationalBridgePhase hp (n := H) (E := 0) (i := i) hq (by
    change 16 ≤ H at hprecision
    dsimp only [i]
    omega)
  rw [pow_zero, one_mul, show H % 2 = n % 2 by dsimp only [H]; omega] at hlarge
  have hscaled := triplingRationalBridgePhase hp (n := n) (E := E) (i := i) hq (by
    change 16 ≤ H at hprecision
    dsimp only [i, H] at *
    omega)
  have hright : P (3 ^ E * (2 ^ h * q) + 2) ↔ P (1 + 2 ^ n * (3 ^ E * q)) := by
    have hpow : (2 : ℕ) ^ h = 2 * 2 ^ n := by
      rw [← pow_succ', show n + 1 = h by dsimp only [n]; omega]
    have htwo : 3 ^ E * (2 ^ h * q) + 2 = 2 * (1 + 2 ^ n * (3 ^ E * q)) := by
      rw [hpow]
      ring
    rw [htwo]
    have heq : shortcutStep^[1] (2 * (1 + 2 ^ n * (3 ^ E * q))) = 1 + 2 ^ n * (3 ^ E * q) := by
      simpa only [pow_one] using (shortcutFork_halvings 1 (1 + 2 ^ n * (3 ^ E * q)))
    exact phaseSixHighGap_label hp heq
  exact (phaseSixHighGap_label hp (shortcutFork_halvings h q)).trans
    (htail.trans (hlarge.trans (hscaled.symm.trans hright.symm)))

private theorem phaseSixHighGap_windowStep {h : ℕ} (hh : 32 ≤ h)
    (hold : 2 * triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h + 3)) ≤ 5 * 2 ^ h) :
    2 * triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h + 2 + 3)) ≤ 5 * 2 ^ (h + 2) := by
  let j := triplingPositiveLightTailEnd (h + 3)
  have hj : 5 ≤ j := by dsimp only [j, triplingPositiveLightTailEnd]; omega
  have hnext : triplingPositiveLightTailEnd (h + 2 + 3) = j + 1 := by
    dsimp only [j, triplingPositiveLightTailEnd]
    omega
  have hgrow : triplingPositiveNineteenWindowPrice (j + 1) ≤ 3 * triplingPositiveNineteenWindowPrice j := by
    unfold triplingPositiveNineteenWindowPrice
    rw [show j + 1 - 5 = (j - 5) + 1 by omega, pow_succ (3 : ℕ) (j - 5), ← mul_assoc]
    omega
  change 2 * triplingPositiveNineteenWindowPrice j ≤ 5 * 2 ^ h at hold
  rw [hnext]
  calc
    _ ≤ 3 * (2 * triplingPositiveNineteenWindowPrice j) := by omega
    _ ≤ 3 * (5 * 2 ^ h) := Nat.mul_le_mul_left 3 hold
    _ ≤ _ := by rw [pow_add]; norm_num; omega

private theorem phaseSixHighGap_window (h : ℕ) (hh : 32 ≤ h) :
    2 * triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h + 3)) ≤ 5 * 2 ^ h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases he32 : h = 32
    · subst h
      decide
    by_cases he33 : h = 33
    · subst h
      decide
    have hprev : 32 ≤ h - 2 := by omega
    have old := ih (h - 2) (by omega) hprev
    have next := phaseSixHighGap_windowStep hprev old
    simpa only [Nat.sub_add_cancel (by omega : 2 ≤ h)] using next

/-- The phase window fits the phase-six price without using a comparison at
the possibly charged even gap base itself. -/
theorem triplingAgreement_of_highEvenScaledGapTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h q : ℕ} (hh : 32 ≤ h) (hq : Odd q) (hunit : q % 3 ≠ 0)
    (hbudget : 5 * (2 ^ h * q) ≤ 2 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ h * q) ↔ P (9 * (2 ^ h * q) + 2) := by
  have hpow : (2 : ℕ) ^ 33 ≤ 2 * 2 ^ h := by
    rw [← pow_succ' (2 : ℕ) h]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hentry : 2 ^ 33 * q ≤ b := calc
    _ ≤ 2 * (2 ^ h * q) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right q hpow
    _ ≤ _ := by omega
  have hwin : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h + 3)) * q ≤ b := by
    have haux := Nat.mul_le_mul_right q (phaseSixHighGap_window h hh)
    rw [mul_assoc, mul_assoc] at haux
    omega
  have hheight : h - 1 + 2 * 2 = h + 3 := by omega
  exact triplingAgreement_of_scaledEvenGapPositive hp hW (E := 2) (by omega)
    (by omega) hq hunit hentry (by simpa only [hheight] using hwin) hbelow

private theorem phaseSixHighGap_ternary {d a : ℕ} (hd : d = 3 ∨ d = 4)
    (hadm : (2 ^ d * (1 + 16 * a)) % 9 = 1) :
    (1 + 9 * a) % 81 = 10 ∨ (1 + 9 * a) % 81 = 28 := by
  have hlt := Nat.mod_lt a (by decide : 0 < 9)
  have hx : 1 + 9 * a = (1 + 9 * (a % 9)) + 81 * (a / 9) := by omega
  have hzero : (81 * (a / 9)) % 81 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have he : (1 + 9 * a) % 81 = 1 + 9 * (a % 9) := by
    rw [hx, Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [he]
  rcases hd with rfl | rfl
  · have hsmall : (8 + 128 * a) % 9 = 1 := by
      rw [show 8 + 128 * a = 2 ^ 3 * (1 + 16 * a) by ring]
      exact hadm
    rw [Nat.add_mod, Nat.mul_mod 128 a 9] at hsmall
    norm_num at hsmall
    omega
  · have hsmall : (16 + 256 * a) % 9 = 1 := by
      rw [show 16 + 256 * a = 2 ^ 4 * (1 + 16 * a) by ring]
      exact hadm
    rw [Nat.add_mod, Nat.mul_mod 256 a 9] at hsmall
    norm_num at hsmall
    omega

/-- The exact short relay exposes a common gap for every possible width
and supplies the parent price to a chosen gap consumer. -/
theorem triplingAgreement_of_phaseSixLengthThree_of_gap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d u v z : ℕ} (hd : d = 3 ∨ d = 4) (hadm : (2 ^ d * u) % 9 = 1)
    (hshape : 729 * u = 1 + 8 * v) (hv : Odd v) (hexit : shortcutStep v = 8 * (6 * z + 1))
    (hgap : z % 81 = 28 → 729 * (2 ^ d * u) = 2 ^ d * (256 * z + 41) → (P z ↔ P (9 * z + 2)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let a := u / 16
  let y := 1 + 9 * a
  let j := y / 16
  have hu : u = 1 + 16 * a := by
    have hvo := Nat.odd_iff.mp hv
    dsimp only [a]
    clear * - hshape hvo
    omega
  have hupos : 0 < u := by clear * - hu; omega
  have hyLand : shortcutStep^[4] u = y := by
    rw [show u = 1 + 2 ^ 4 * a by exact hu, shortcutIterate_add_pow,
      show shortcutStep^[4] 1 = 1 by decide, show shortcutSlope 4 1 = 9 by decide]
  have hstep : shortcutStep v + 106 = 243 * y := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    dsimp only [y]
    clear * - hshape hu
    omega
  have hy : y = 6 + 16 * j := by
    dsimp only [j]
    clear * - hstep hexit
    omega
  have hz' : z = 28 + 81 * j := by clear * - hstep hexit hy; omega
  have h81 : y % 81 = 10 ∨ y % 81 = 28 :=
    phaseSixHighGap_ternary hd (by simpa only [← hu] using hadm)
  have h281 : z % 81 = 28 := by clear * - hz'; omega
  have hpow : 8 ≤ (2 : ℕ) ^ d := by rcases hd with rfl | rfl <;> decide
  have hpriceY : 2 * y ≤ 2 ^ d * u :=
    (show 2 * y ≤ 8 * u by dsimp only [y]; clear * - hu; omega).trans (Nat.mul_le_mul_right u hpow)
  have hparent : 729 * u = 256 * z + 41 := by
    dsimp only [y] at hy
    clear * - hu hy hz'
    omega
  have hparent' : 729 * (2 ^ d * u) = 2 ^ d * (256 * z + 41) := by
    rw [← hparent]
    ring
  have hleft : P y ↔ P z := by
    rw [hy, hz']
    exact triplingAgreement_of_phaseSixRelayThree hp hW (by simpa only [← hy] using h81)
      (by simpa only [← hy] using hpriceY) hbelow
  have hphase : 6 = d + 2 ∨ 6 = d + 3 := by clear * - hd; omega
  have hupper := triplingUpperHalving_upperLabel hp hupos (by decide : 2 ≤ 3) hphase hshape
  have hhalve : shortcutStep^[3] (shortcutStep v) = 6 * z + 1 := by
    rw [hexit]
    exact shortcutFork_halvings 3 _
  have hlast : shortcutStep (6 * z + 1) = 9 * z + 2 := by
    clear * - z
    have ho : Odd (6 * z + 1) := ⟨3 * z, by omega⟩
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    omega
  have hright := hupper.trans ((hp v).trans ((phaseSixHighGap_label hp hhalve).trans
    (show P (6 * z + 1) ↔ P (9 * z + 2) by simpa only [hlast] using hp (6 * z + 1))))
  exact (phaseSixHighGap_label hp (shortcutFork_halvings d u)).trans
    ((phaseSixHighGap_label hp hyLand).trans (hleft.trans ((hgap h281 hparent').trans hright.symm)))

def TriplingPhaseSixThreeHighGapCovered (b : ℕ) : Prop :=
  ∃ d u v z h q : ℕ, b = 2 ^ d * u ∧ (d = 3 ∨ d = 4) ∧ 729 * u = 1 + 8 * v ∧ Odd v ∧
    shortcutStep v = 8 * (6 * z + 1) ∧ z = 2 ^ h * q ∧ Odd q ∧ 32 ≤ h

theorem triplingAgreement_of_phaseSixThreeHighGapCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingPhaseSixThreeHighGapCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, z, h, q, rfl, hd, hshape, hv, hexit, hz, hq, hh⟩ := h
  refine triplingAgreement_of_phaseSixLengthThree_of_gap hp hW hd hadm hshape hv hexit ?_ hbelow
  intro hres hparent
  have hunit : q % 3 ≠ 0 := by
    intro hbad
    have hz3 : z % 3 = 0 := by rw [hz, Nat.mul_mod, hbad, mul_zero, Nat.zero_mod]
    have hmod := Nat.mod_mod_of_dvd z (by decide : 3 ∣ 81)
    rw [hres, hz3] at hmod
    norm_num at hmod
  have hpow : 8 ≤ (2 : ℕ) ^ d := by rcases hd with rfl | rfl <;> decide
  have hbound : 8 * (256 * z + 41) ≤ 729 * (2 ^ d * u) := by
    rw [hparent]
    exact Nat.mul_le_mul_right _ hpow
  have hprice : 5 * z ≤ 2 * (2 ^ d * u) := by clear * - hbound; omega
  rw [hz]
  exact triplingAgreement_of_highEvenScaledGapTwo hp hW hh hq hunit (by simpa only [← hz] using hprice) hbelow

#print axioms triplingAgreement_of_scaledEvenGapPositive
#print axioms triplingAgreement_of_highEvenScaledGapTwo
#print axioms triplingAgreement_of_phaseSixLengthThree_of_gap
#print axioms triplingAgreement_of_phaseSixThreeHighGapCovered

end CollatzConjecture
