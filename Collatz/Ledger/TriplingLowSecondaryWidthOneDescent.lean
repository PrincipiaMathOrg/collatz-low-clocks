import Collatz.Ledger.TriplingLowSecondaryWidthOneEvenSix
import Collatz.Ledger.TriplingG2G4OddRun

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

private theorem widthOneDescent_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The phase-fifty-seven exit has a new width-one cofactor, necessarily a multiple of three. -/
theorem triplingLowSecondaryWidthOneRecursion_residues {h t : ℕ} (hh : 1 ≤ h)
    (hphase : (3 ^ h * t) % 64 = 57) :
    let u := (3 ^ h * t - 9) / 16
    u % 4 = 3 ∧ u % 3 = 0 := by
  let q := 3 ^ h * t
  let j := q / 64
  change q % 64 = 57 at hphase
  have he : q = 57 + 64 * j := by omega
  have h3 : (3 : ℕ) ∣ q := (pow_dvd_pow 3 hh).trans (dvd_mul_right _ _)
  have hm := Nat.mod_eq_zero_of_dvd h3
  have hj : j % 3 = 0 := by omega
  have hu : (q - 9) / 16 = 3 + 4 * j := by omega
  change ((q - 9) / 16) % 4 = 3 ∧ ((q - 9) / 16) % 3 = 0
  rw [hu]
  omega

/-- A gap-two comparison at the phase-fifty-seven exit returns to the same
width-one comparison with cofactor `(3^h*t-9)/16`. -/
theorem triplingAgreement_iff_lowSecondaryWidthOneRecursion {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t)
    (hw : w = 2 ^ h * t - 1) (hphase : (3 ^ h * t) % 64 = 57) :
    let u := (3 ^ h * t - 9) / 16
    (P (1 + 2 * w) ↔ P w) ↔ (P (1 + 2 * u) ↔ P u) := by
  let q := 3 ^ h * t
  let j := q / 64
  let z := (q - 1) / 4
  let u := (q - 9) / 16
  change q % 64 = 57 at hphase
  change (P (1 + 2 * w) ↔ P w) ↔ (P (1 + 2 * u) ↔ P u)
  have he : q = 57 + 64 * j := by omega
  have hz : z = 14 + 16 * j := by dsimp only [z]; omega
  have hu : u = 3 + 4 * j := by dsimp only [u]; omega
  have hphase4 : q % 4 = 1 := by rw [← Nat.mod_mod_of_dvd q (by decide : 4 ∣ 64), hphase]
  have hgap := triplingAgreement_iff_lowSecondaryWidthOneGapTwo hp hh ht hw hphase4
  change (P (1 + 2 * w) ↔ P w) ↔ (P z ↔ P (9 * z + 2)) at hgap
  have hleft : shortcutStep^[1] z = 1 + 2 * u := by
    rw [show z = 2 ^ 1 * (1 + 2 * u) by omega, shortcutFork_halvings]
  have hright : shortcutStep^[4] (9 * z + 2) = 8 + 9 * j := by
    rw [show 9 * z + 2 = 2 ^ 4 * (8 + 9 * j) by omega, shortcutFork_halvings]
  have hjoin : shortcutStep^[2] u = 8 + 9 * j := by
    rw [show u = 3 + 2 ^ 2 * j by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 3 = 8 by decide, show shortcutSlope 2 3 = 9 by decide]
  exact hgap.trans (iff_congr (widthOneDescent_label hp hleft)
    ((widthOneDescent_label hp hright).trans (widthOneDescent_label hp hjoin).symm))

/-- At the first six odd-run lengths, the recursive cofactor is strictly smaller. -/
theorem triplingLowSecondaryWidthOneRecursion_lt {h t w : ℕ} (hh : 1 ≤ h) (hs : h ≤ 6)
    (ht : 0 < t) (hw : w = 2 ^ h * t - 1) (hphase : (3 ^ h * t) % 64 = 57) :
    (3 ^ h * t - 9) / 16 < w := by
  have hpow : 3 ^ h + 8 ≤ (16 : ℕ) * 2 ^ h := by interval_cases h <;> decide
  have hbound := Nat.mul_le_mul_right t hpow
  rw [Nat.add_mul, mul_assoc] at hbound
  have hsmall : 8 ≤ 8 * t := Nat.le_mul_of_pos_right _ ht
  have hsize : 0 < 2 ^ h * t := Nat.mul_pos (Nat.two_pow_pos h) ht
  have he : w + 1 = 2 ^ h * t := by omega
  rw [← he] at hbound
  have hq : 57 + 64 * ((3 ^ h * t) / 64) = 3 ^ h * t := by
    conv_rhs => rw [← Nat.mod_add_div (3 ^ h * t) 64, hphase]
  omega

/-- Either of the checked negative phase price windows settles a sufficiently long odd run. -/
theorem triplingAgreement_of_lowSecondaryWidthOneNegativeWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t) (hw : w = 2 ^ h * t - 1)
    (hprice : (10 ≤ h ∧ 1458 * (w + 1) < b) ∨ (8 ≤ h ∧ 1048576 * (648 * (w + 1)) < W b))
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P w := by
  have hsize : 0 < 2 ^ h * t := Nat.mul_pos (Nat.two_pow_pos h) ht.pos
  have hw' : w + 1 = 2 ^ h * t := by omega
  have hpath : P (3 ^ h * t - 1) ↔ P (3 ^ (h + 1) * t - 1) := by
    rcases hprice with ⟨hdepth, hcost⟩ | ⟨hdepth, hcost⟩
    · exact triplingNegativePhase_adjacentLight hp hW hdepth ht.pos
        (by simpa only [hw', mul_assoc] using hcost) hbelow
    · exact triplingNegativePhase_adjacentCap hp hW ht.pos hdepth
        (by simpa only [hw', mul_assoc] using hcost) hbelow
  rw [show 3 ^ (h + 1) * t = 3 * (3 ^ h * t) by rw [pow_succ]; ring] at hpath
  obtain ⟨hl, hr⟩ := triplingLowSecondaryWidthOne_oddExit hh ht hw
  exact (widthOneDescent_label hp hl).trans (hpath.symm.trans (widthOneDescent_label hp hr).symm)

/-- These exits still need a direct comparison after the decreasing return,
free merger, and the three checked price mechanisms have been applied. -/
def TriplingLowSecondaryWidthOneRemaining (W : ℕ → ℕ) (b h t w : ℕ) : Prop :=
  let q := 3 ^ h * t
  q % 4 = 1 ∧ ¬ (h ≤ 6 ∧ q % 64 = 57) ∧
    ¬ ((10 ≤ h ∧ 1458 * (w + 1) < b) ∨ (8 ≤ h ∧ 1048576 * (648 * (w + 1)) < W b)) ∧
    ¬ (q % 32 = 9 ∧ W ((3 * q + 5) / 32) < W b) ∧
    ¬ (q % 1024 = 537 ∧ W ((9 * q + 31) / 256) < W b)

/-- Discharging only the terminal exits suffices for every width-one comparison
below the given cofactor, with the original parent and budget fixed. -/
theorem triplingAgreement_of_lowSecondaryWidthOneRemaining {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hw : Odd w) (hbelow : TriplingAgreementBelowWith W P b)
    (hterminal : ∀ x h t : ℕ, x ≤ w → 1 ≤ h → Odd t → x = 2 ^ h * t - 1 →
      TriplingLowSecondaryWidthOneRemaining W b h t x → (P (1 + 2 * x) ↔ P x)) :
    P (1 + 2 * w) ↔ P w := by
  have all (x : ℕ) : x ≤ w → Odd x → (P (1 + 2 * x) ↔ P x) := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro hle hodd
      obtain ⟨h, t, he, ht⟩ := adaptive_exists_odd_part (x + 1) (by omega)
      have hh : 1 ≤ h := by
        by_contra! h0
        have hh0 : h = 0 := by omega
        rw [hh0, pow_zero, one_mul] at he
        have hx := Nat.odd_iff.mp hodd
        have hto := Nat.odd_iff.mp ht
        omega
      have hshape : x = 2 ^ h * t - 1 := by omega
      let q := 3 ^ h * t
      by_cases hfree : q % 4 = 3
      · exact triplingAgreement_of_lowSecondaryWidthOneOddExit hp hh ht hshape hfree
      by_cases hrec : h ≤ 6 ∧ q % 64 = 57
      · let u := (q - 9) / 16
        have hlt : u < x := triplingLowSecondaryWidthOneRecursion_lt hh hrec.1 ht.pos hshape hrec.2
        have hres : u % 4 = 3 := (triplingLowSecondaryWidthOneRecursion_residues hh hrec.2).1
        have huo : Odd u := Nat.odd_iff.mpr (by omega)
        exact (triplingAgreement_iff_lowSecondaryWidthOneRecursion hp hh ht hshape hrec.2).mpr
          (ih u hlt (hlt.le.trans hle) huo)
      by_cases hwin : (10 ≤ h ∧ 1458 * (x + 1) < b) ∨ (8 ≤ h ∧ 1048576 * (648 * (x + 1)) < W b)
      · exact triplingAgreement_of_lowSecondaryWidthOneNegativeWindow hp hW hh ht hshape hwin hbelow
      by_cases hquarter : q % 32 = 9 ∧ W ((3 * q + 5) / 32) < W b
      · exact triplingAgreement_of_lowSecondaryWidthOneQuarter hp hh ht hshape hquarter.1 hquarter.2 hbelow
      by_cases hsix : q % 1024 = 537 ∧ W ((9 * q + 31) / 256) < W b
      · exact triplingAgreement_of_lowSecondaryWidthOneEvenSix hp hh ht hshape hsix.1 hsix.2 hbelow
      have hqOdd : Odd q := ((by decide : Odd (3 : ℕ)).pow).mul ht
      have hq2 := Nat.odd_iff.mp hqOdd
      exact hterminal x h t hle hh ht hshape ⟨by omega, hrec, hwin, hquarter, hsix⟩
  exact all w le_rfl hw

#print axioms triplingLowSecondaryWidthOneRecursion_residues
#print axioms triplingAgreement_iff_lowSecondaryWidthOneRecursion
#print axioms triplingLowSecondaryWidthOneRecursion_lt
#print axioms triplingAgreement_of_lowSecondaryWidthOneNegativeWindow
#print axioms triplingAgreement_of_lowSecondaryWidthOneRemaining

end CollatzConjecture
