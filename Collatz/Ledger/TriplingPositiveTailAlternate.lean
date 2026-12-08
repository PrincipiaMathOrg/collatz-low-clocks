import Collatz.Ledger.TriplingPositiveTailLowGap
import Collatz.Ledger.TriplingCofactorPartition

namespace CollatzConjecture

open Function

private theorem tailAlt_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem tailAlt_gapTwoResidue {i v w : ℕ} (hi : 3 ≤ i)
    (h : 3 ^ i * v = 4 * w + 1) : w % 27 = 20 := by
  have hi' : i = (i - 3) + 3 := by omega
  rw [hi', pow_add, show (3 : ℕ) ^ 3 = 27 by decide,
    mul_assoc, mul_left_comm (3 ^ (i - 3)) 27 v] at h
  omega

/-- When the first and third phase changes merge, a three-index shift
is equivalent to the middle gap-two comparison. -/
theorem triplingThreePhase_iff_gapTwo {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {Y z : ℕ} (hY : Y % 4 = 3) (hz : 3 * Y = 4 * z + 1) :
    (P (Y - 1) ↔ P (27 * Y - 1)) ↔ (P z ↔ P (9 * z + 2)) := by
  have hl := adaptive_free_phase hp hY
  have hr : P (9 * Y - 1) ↔ P (27 * Y - 1) := by
    simpa only [show 3 * (9 * Y) = 27 * Y by ring] using
      (adaptive_free_phase hp (x := 9 * Y) (by omega))
  have hL : shortcutStep^[2] (3 * Y - 1) = z := by
    rw [show 3 * Y - 1 = 2 ^ 2 * z by omega, shortcutFork_halvings]
  have hR : shortcutStep^[2] (9 * Y - 1) = 9 * z + 2 := by
    rw [show 9 * Y - 1 = 2 + 2 ^ 2 * (3 * z) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    ring
  exact (iff_congr hl hr.symm).trans (iff_congr (tailAlt_label hp hL) (tailAlt_label hp hR))

/-- An odd gap-two pair can pay for its dyadically raised admissible
comparison. The remaining obligation is one shifted gap-two pair. -/
theorem triplingGapTwo_iff_raiseOddBase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} {b w h t z : ℕ} (hw : Odd w) (ht : 0 < t) (h27 : w % 27 = 20)
    (hshape : 3 * w + 1 = 2 ^ (h + 1) * t) (hphase : (3 ^ (h + 2) * t) % 4 = 3)
    (hz : 3 ^ (h + 3) * t = 4 * z + 1) (hprice : W (12 * w + 4) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P w ↔ P (9 * w + 2)) ↔ (P z ↔ P (9 * z + 2)) := by
  let d := (3 * w + 1) / 2
  let Y := 3 ^ (h + 2) * t
  have htwo : 3 * w + 1 = 2 * (2 ^ h * t) := by rw [hshape, pow_succ]; ring
  have hd : d = 2 ^ h * t := by dsimp only [d]; omega
  have hdc : 12 * w + 4 = 2 ^ (h + 3) * t := by
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, mul_assoc, mul_left_comm (2 ^ h) 8 t]
    omega
  have hw2 := Nat.odd_iff.mp hw
  have hL : shortcutStep w = d := by
    simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hw), d]
  have hR : shortcutStep (9 * w + 2) = 9 * d - 1 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    dsimp only [d]
    omega
  have hpl := hp w
  have hpr := hp (9 * w + 2)
  rw [hL] at hpl
  rw [hR] at hpr
  have hpaid := (triplingCofactor_normalized hp hdc ht).mp
    (hbelow (12 * w + 4) (by omega) (by omega) hprice)
  rw [show 3 ^ (h + 3 + 2) * t = 27 * Y by
    dsimp only [Y]
    rw [show h + 3 + 2 = (h + 2) + 3 by omega, pow_add]
    ring] at hpaid
  have hz' : 3 * Y = 4 * z + 1 := by
    dsimp only [Y]
    rw [show (3 : ℕ) * (3 ^ (h + 2) * t) = 3 ^ (h + 3) * t by rw [pow_succ]; ring]
    exact hz
  exact (iff_congr hpl hpr).trans ((triplingCofactor_normalized hp hd ht).trans
    ((iff_congr hpaid Iff.rfl).trans (iff_comm.trans (triplingThreePhase_iff_gapTwo hp hphase hz'))))

/-- Another terminal parity gives a cheaper comparison and one free upper phase. -/
theorem triplingGapTwo_iff_evenSix {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {w c : ℕ} (hw : w % 256 = 134) (hc : 9 * w + 10 = 64 * c) :
    (P w ↔ P (9 * w + 2)) ↔ (P c ↔ P (9 * c - 1)) := by
  let k := w / 256
  have hw' : w = 134 + 256 * k := by
    simpa only [k, hw] using (Nat.mod_add_div w 256).symm
  have hc' : c = 19 + 36 * k := by omega
  have hL : shortcutStep^[6] w = c := by
    rw [hw', show 256 * k = 2 ^ 6 * (4 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[6] 134 = 19 by decide, show shortcutSlope 6 134 = 9 by decide, hc']
    ring
  have hR : shortcutStep^[6] (9 * w + 2) = 27 * c - 1 := by
    rw [show 9 * w + 2 = 1208 + 2 ^ 6 * (36 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[6] 1208 = 512 by decide, show shortcutSlope 6 1208 = 27 by decide, hc']
    omega
  have hfree : P (9 * c - 1) ↔ P (27 * c - 1) := by
    simpa only [show 3 * (9 * c) = 27 * c by ring] using
      (adaptive_free_phase hp (x := 9 * c) (by omega))
  exact iff_congr (tailAlt_label hp hL) ((tailAlt_label hp hR).trans hfree.symm)

/-- The high target charge makes the numerical prices sufficient for the
odd rise and the following even quarter, independently of the helper guards. -/
theorem triplingAgreement_of_G10RaisedOddGap {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} {b j v w h t z c : ℕ}
    (hcap : ∀ x, W x ≤ 1048576 * x) (htarget : W b = 1048576 * b)
    (hb : b % 18432 = 5221) (hj : 1 ≤ j) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hw : Odd w) (ht : Odd t) (hshape : 3 * w + 1 = 2 ^ (h + 1) * t)
    (hphase : (3 ^ (h + 2) * t) % 4 = 3) (hnew : 3 ^ (h + 3) * t = 4 * z + 1)
    (hz8 : z % 8 = 2) (hc : 3 * z + 2 = 8 * c) (hprice : 12 * w + 4 < b ∧ c < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have hcheap {x : ℕ} (hx : x < b) : W x < W b := by
    rw [htarget]
    exact (hcap x).trans_lt (Nat.mul_lt_mul_of_pos_left hx (by decide))
  have h27 := tailAlt_gapTwoResidue (by omega) hz
  have hc81 := triplingG10_evenQuarterResidue (j := h + 1) (v := t) (by omega)
    (by simpa only [show h + 1 + 2 = h + 3 by omega] using hnew) hc
  apply (triplingG10_gapTwo_iff hp hb hv hS hz).mpr
  apply (triplingGapTwo_iff_raiseOddBase hp hw ht.pos h27 hshape hphase hnew (hcheap hprice.1) hbelow).mpr
  exact (triplingGapTwo_iff_evenQuarter hp hz8 hc).mpr
    (hbelow c (by omega) (by omega) (hcheap hprice.2))

/-- Two exact rates guarantee the prices for every positive cofactor. -/
theorem triplingG10_raisedOddPrice {b j v w h t z c : ℕ} (hv : 0 < v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hshape : 3 * w + 1 = 2 ^ (h + 1) * t) (hnew : 3 ^ (h + 3) * t = 4 * z + 1)
    (hc : 3 * z + 2 = 8 * c) (hlift : 243 * 3 ^ j + 124 < 1024 * 2 ^ j)
    (hquarter : 243 * 3 ^ (h + 4) * 3 ^ j + (9 * 3 ^ (h + 4) + 3725 * 2 ^ (h + 3)) <
      32768 * 2 ^ (h + 3) * 2 ^ j) : 12 * w + 4 < b ∧ c < b := by
  let A := (2 : ℕ) ^ (h + 3)
  let B := (3 : ℕ) ^ (h + 4)
  change 243 * B * 3 ^ j + (9 * B + 3725 * A) < 32768 * A * 2 ^ j at hquarter
  rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide, mul_assoc, mul_left_comm (3 ^ j) 9 v] at hz
  have hv1 : 1 ≤ v := hv
  have hlift' : 243 * (3 ^ j * v) + 124 * v < 1024 * (2 ^ j * v) := by
    simpa only [add_mul, mul_assoc] using Nat.mul_lt_mul_of_pos_right hlift hv
  have hliftConst : 124 ≤ 124 * v := by
    simpa only [mul_one] using Nat.mul_le_mul_left 124 hv1
  refine ⟨by omega, ?_⟩
  have hscaleT : A * t = 27 * (3 ^ j * v) + 1 := by
    dsimp only [A]
    rw [show h + 3 = (h + 1) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by decide,
      mul_assoc, mul_left_comm (2 ^ (h + 1)) 4 t, ← hshape]
    omega
  have hscaleC : 32 * c = B * t + 5 := by
    dsimp only [B]
    rw [show (3 : ℕ) ^ (h + 4) * t = 3 * (3 ^ (h + 3) * t) by rw [pow_succ]; ring, hnew]
    omega
  have hLeft : (288 * A) * c + 3680 * A = 243 * B * (3 ^ j * v) + (9 * B + 3725 * A) := calc
    _ = 9 * (A * (32 * c)) + 3680 * A := by ring
    _ = 9 * (B * (A * t)) + 3725 * A := by rw [hscaleC]; ring
    _ = _ := by rw [hscaleT]; ring
  have hRight : (288 * A) * b + 3680 * A = 32768 * A * (2 ^ j * v) := calc
    _ = (32 * A) * (9 * b + 115) := by ring
    _ = _ := by rw [hS]; ring
  have hconst : 9 * B + 3725 * A ≤ (9 * B + 3725 * A) * v := by
    simpa only [mul_one] using Nat.mul_le_mul_left (9 * B + 3725 * A) hv1
  have hbound : 243 * B * (3 ^ j * v) + (9 * B + 3725 * A) * v <
      32768 * A * (2 ^ j * v) := by
    simpa only [add_mul, mul_assoc] using Nat.mul_lt_mul_of_pos_right hquarter hv
  have hlt := (Nat.add_le_add_left hconst (243 * B * (3 ^ j * v))).trans_lt hbound
  rw [← hLeft, ← hRight] at hlt
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hlt)

theorem triplingG10_raisedOddPrice_of_short {b j v w h t z c : ℕ}
    (hj : 1 ≤ j) (hj' : j ≤ 3) (hh : h ≤ 3) (hv : 0 < v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hshape : 3 * w + 1 = 2 ^ (h + 1) * t) (hnew : 3 ^ (h + 3) * t = 4 * z + 1)
    (hc : 3 * z + 2 = 8 * c) : 12 * w + 4 < b ∧ c < b := by
  apply triplingG10_raisedOddPrice hv hS hz hshape hnew hc
  · interval_cases j <;> decide
  · interval_cases j <;> interval_cases h <;> decide

theorem triplingG10_evenSixPrice_of_short {b j v w c : ℕ} (hj : 1 ≤ j) (hmax : j ≤ 14)
    (hv : 0 < v) (hS : 9 * b + 115 = 1024 * (2 ^ j * v))
    (hz : 3 ^ (j + 2) * v = 4 * w + 1) (hc : 9 * w + 10 = 64 * c) : c < b := by
  have hscaled : 256 * c = 81 * (3 ^ j * v) + 31 := by
    rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide, mul_assoc, mul_left_comm (3 ^ j) 9 v] at hz
    omega
  have hrate : 729 * 3 ^ j + 29719 < 262144 * 2 ^ j := by interval_cases j <;> decide
  have hbound : 729 * (3 ^ j * v) + 29719 * v < 262144 * (2 ^ j * v) := by
    simpa only [add_mul, mul_assoc] using Nat.mul_lt_mul_of_pos_right hrate hv
  have hv1 : 1 ≤ v := hv
  have hconst : 29719 ≤ 29719 * v := by
    simpa only [mul_one] using Nat.mul_le_mul_left 29719 hv1
  omega

/-- Two terminal choices on the normalized G=10 gap, with exact numerical prices. -/
def TriplingG10AlternateLowGapCovered (b : ℕ) : Prop :=
  b % 18432 = 5221 ∧ ∃ j v w, 1 ≤ j ∧ Odd v ∧
    9 * b + 115 = 1024 * (2 ^ j * v) ∧ 3 ^ (j + 2) * v = 4 * w + 1 ∧
    ((∃ c, w % 256 = 134 ∧ 9 * w + 10 = 64 * c ∧ c < b) ∨
      (∃ h t z c, Odd w ∧ Odd t ∧ 3 * w + 1 = 2 ^ (h + 1) * t ∧
        (3 ^ (h + 2) * t) % 4 = 3 ∧ 3 ^ (h + 3) * t = 4 * z + 1 ∧
        z % 8 = 2 ∧ 3 * z + 2 = 8 * c ∧ 12 * w + 4 < b ∧ c < b))

theorem triplingAgreement_of_G10AlternateLowGapCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (htarget : W b = 1048576 * b) (h : TriplingG10AlternateLowGapCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hb, j, v, w, hj, hv, hS, hz, halt⟩ := h
  rcases halt with ⟨c, hw, hc, hprice⟩ | ⟨h, t, z, c, hw, ht, hshape, hphase, hnew, hz8, hc, hprice⟩
  · have hbudget : W c < W b := by
      rw [htarget]
      exact (hW.2.1 _).trans_lt (Nat.mul_lt_mul_of_pos_left hprice (by decide))
    exact (triplingG10_gapTwo_iff hp hb hv hS hz).mpr
      ((triplingGapTwo_iff_evenSix hp hw hc).mpr (hbelow c (by omega) (by omega) hbudget))
  · exact triplingAgreement_of_G10RaisedOddGap hp hW.2.1 htarget hb hj hv hS hz hw ht hshape hphase
      hnew hz8 hc hprice hbelow

/-- A raised odd branch inside the previously unhandled residue one modulo eight. -/
theorem triplingG10AlternateLowGapCovered_mod254803968 {b : ℕ} (hb : b % 254803968 = 175920229) :
    TriplingG10AlternateLowGapCovered b := by
  let k := b / 254803968
  have hb' : b = 175920229 + 254803968 * k := by
    simpa only [k, hb] using (Nat.mod_add_div b 254803968).symm
  let v := 773087 + 1119744 * k
  let w := 5218337 + 7558272 * k
  let t := 3913753 + 5668704 * k
  let z := 79253498 + 114791256 * k
  let c := 29720062 + 43046721 * k
  have hv : Odd v := by rw [Nat.odd_iff]; dsimp only [v]; omega
  have hw : Odd w := by rw [Nat.odd_iff]; dsimp only [w]; omega
  have ht : Odd t := by rw [Nat.odd_iff]; dsimp only [t]; omega
  have hS : 9 * b + 115 = 1024 * (2 ^ (1 : ℕ) * v) := by rw [hb']; dsimp only [v]; omega
  have hz : 3 ^ (1 + 2 : ℕ) * v = 4 * w + 1 := by dsimp only [v, w]; omega
  have hshape : 3 * w + 1 = 2 ^ (1 + 1 : ℕ) * t := by dsimp only [w, t]; omega
  have hphase : (3 ^ (1 + 2 : ℕ) * t) % 4 = 3 := by dsimp only [t]; omega
  have hnew : 3 ^ (1 + 3 : ℕ) * t = 4 * z + 1 := by dsimp only [t, z]; omega
  have hz8 : z % 8 = 2 := by dsimp only [z]; omega
  have hc : 3 * z + 2 = 8 * c := by dsimp only [z, c]; omega
  have hprice := triplingG10_raisedOddPrice_of_short (by decide : 1 ≤ (1 : ℕ)) (by decide)
    (by decide) hv.pos hS hz hshape hnew hc
  exact ⟨by omega, 1, v, w, by decide, hv, hS, hz,
    Or.inr ⟨1, t, z, c, hw, ht, hshape, hphase, hnew, hz8, hc, hprice.1, hprice.2⟩⟩

#print axioms triplingThreePhase_iff_gapTwo
#print axioms triplingGapTwo_iff_raiseOddBase
#print axioms triplingGapTwo_iff_evenSix
#print axioms triplingAgreement_of_G10RaisedOddGap
#print axioms triplingG10_raisedOddPrice
#print axioms triplingG10_raisedOddPrice_of_short
#print axioms triplingG10_evenSixPrice_of_short
#print axioms triplingAgreement_of_G10AlternateLowGapCovered
#print axioms triplingG10AlternateLowGapCovered_mod254803968

end CollatzConjecture
