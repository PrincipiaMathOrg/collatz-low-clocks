import Collatz.Ledger.TriplingClockFortyFiveShallow
import Collatz.Ledger.TriplingG2G4MixedReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private theorem widthOneRetimed_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem widthOneRetimed_contact {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b H p r : ℕ} (hH : 11 ≤ H) (hp2 : 2 ≤ p)
    (hr : 0 < r) (hcost : 0 < 2 ^ H * 3 ^ p * r - 26 ∧ W (2 ^ H * 3 ^ p * r - 26) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((TriplingSignedLift.mk 5 (H - 7) (p + 3)).value r) ↔ P (3 ^ (H - 11 + (p + 4)) * r - 1) := by
  let a : TriplingSignedLift := ⟨26, H, p⟩
  have h2 : (2 : ℕ) ^ 11 ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hH
  have h3 : (3 : ℕ) ^ 2 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp2
  have hstride : 235 < a.stride := (by decide : 235 < 2 ^ 11 * 3 ^ 2).trans_le (Nat.mul_le_mul h2 h3)
  have hleft : TriplingSignedLanding a ⟨5, H - 7, p + 3⟩ 7 3 :=
    ⟨hstride.trans_le' (by decide : 26 ≤ 235), by change H = 7 + (H - 7); omega,
      rfl, (by decide : TriplingSignedClock 26 5 7 3)⟩
  have hright : TriplingSignedLanding a.upper ⟨1, H - 11, p + 4⟩ 11 2 := by
    refine ⟨?_, by change H = 11 + (H - 11); omega, by change p + 4 = (p + 2) + 2; omega,
      (by decide : TriplingSignedClock 235 1 11 2)⟩
    change 235 < 2 ^ H * 3 ^ (p + 2)
    exact hstride.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (show p ≤ p + 2 by omega)))
  have hs : 26 < a.stride * r := Nat.sub_pos_iff_lt.mp hcost.1
  have hsub : a.value r + 26 = a.stride * r := Nat.sub_add_cancel hs.le
  have hdvd : 9 ∣ a.stride * r :=
    (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hp2) (2 ^ H)).trans (dvd_mul_right _ _)
  rw [← hsub] at hdvd
  have h9 : a.value r % 9 = 1 := by omega
  exact triplingNegativePhase_of_signedComparison hp .minusFive hr hleft hright
    (by omega) (by omega) rfl hcost.1 h9 hcost.2 hbelow

/-- Keeping binary precisions 11 and 14 lets the ternary exponent set the two
adjacent phases. The caller may pay the exact weights under any rank. -/
theorem triplingNegativePhase_adjacentRetimedOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b p r : ℕ} (hp2 : 2 ≤ p) (hr : 0 < r)
    (hA : W (2048 * 3 ^ (p + 2) * r - 26) < W b)
    (hB : W (16384 * 3 ^ p * r - 26) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (p + 6) * r - 1) ↔ P (3 ^ (p + 7) * r - 1) := by
  have hpos (H p : ℕ) (hH : 11 ≤ H) (hp2 : 2 ≤ p) : 0 < 2 ^ H * 3 ^ p * r - 26 := by
    have hleft := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hH
    have hright := Nat.pow_le_pow_right (show 0 < (3 : ℕ) by decide) hp2
    have hs : 26 < 2 ^ H * 3 ^ p := (by decide : 26 < 2 ^ 11 * 3 ^ 2).trans_le (Nat.mul_le_mul hleft hright)
    exact Nat.sub_pos_of_lt (hs.trans_le (Nat.le_mul_of_pos_right _ hr))
  have ha := widthOneRetimed_contact hp (b := b) (H := 11) (p := p + 2) (by decide) (by omega) hr
    ⟨hpos 11 (p + 2) (by decide) (by omega), hA⟩ hbelow
  have hb := widthOneRetimed_contact hp (b := b) (H := 14) (p := p) (by decide) hp2 hr
    ⟨hpos 14 p (by decide) hp2, hB⟩ hbelow
  have hjoin := triplingSignedBasin_label hp .minusFive (h := 4) (h' := 7)
    (q := p + 5) (q' := p + 3) hr (by omega) (by omega)
    (by dsimp [TriplingSignedBasin.index, TriplingSignedBasin.odds, TriplingSignedBasin.clock]; omega)
  rw [show 11 - 11 + (p + 2 + 4) = p + 6 by omega] at ha
  rw [show 14 - 11 + (p + 4) = p + 7 by omega] at hb
  exact ha.symm.trans (hjoin.trans hb)

private theorem widthOneRetimed_B_badResidues (m : Fin 27) :
    ((198 * m.val + 172) % 243 = 1 → m.val = 20) ∧
    ((198 * m.val + 172) % 243 = 226 → m.val = 15) := by revert m; decide

private theorem widthOneRetimed_B_mod {r : ℕ} (hr : 0 < r) :
    (147456 * r - 26) % 243 = (198 * ((r - 1) % 27) + 172) % 243 := by
  let m := (r - 1) % 27
  let j := (r - 1) / 27
  have hr' : r = 1 + m + 27 * j := by dsimp [m, j]; omega
  calc
    _ = (147430 + 147456 * m + 243 * (16384 * j)) % 243 := by congr 1; omega
    _ = (147430 + 147456 * m) % 243 := Nat.add_mul_mod_self_left _ _ _
    _ = _ := by
      rw [show 147430 + 147456 * m = 198 * m + 172 + 243 * (606 * m + 606) by ring,
        Nat.add_mul_mod_self_left]

/-- A six-bit negative lift is sufficient when the common multiplier supplies
the two extra ternary factors and the smaller helper avoids the charged residues. -/
theorem triplingAgreement_of_lowSecondaryWidthOneRetimedSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w r : ℕ} (hshape : w + 1 = 576 * r) (hr16 : r % 27 ≠ 16) (hr21 : r % 27 ≠ 21)
    (hfund : 288 * (w + 1) - 26 < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 * w) ↔ P w := by
  let A := 165888 * r - 26
  let B := 147456 * r - 26
  have hr : 0 < r := by omega
  have hA16 : A % 16 = 6 := by
    rw [show A = 6 + 16 * (10368 * r - 2) by dsimp [A]; omega, Nat.add_mul_mod_self_left]
  have hA81 : A % 81 = 55 := by
    rw [show A = 55 + 81 * (2048 * r - 1) by dsimp [A]; omega, Nat.add_mul_mod_self_left]
  have hB16 : B % 16 = 6 := by
    rw [show B = 6 + 16 * (9216 * r - 2) by dsimp [B]; omega, Nat.add_mul_mod_self_left]
  have hA243 (m : ℕ) (hm : m % 81 ≠ 55) : A % 243 ≠ m := by
    intro he
    have hh := Nat.mod_mod_of_dvd A (by decide : 81 ∣ 243)
    rw [he, hA81] at hh
    exact hm hh
  have hBm : B % 243 = (198 * ((r - 1) % 27) + 172) % 243 := widthOneRetimed_B_mod hr
  have htable := widthOneRetimed_B_badResidues ⟨(r - 1) % 27, Nat.mod_lt _ (by decide)⟩
  have hB1 : B % 243 ≠ 1 := by
    intro hb
    have hh := htable.1 (hBm.symm.trans hb)
    change (r - 1) % 27 = 20 at hh
    exact hr21 (by omega)
  have hB17 : B % 243 ≠ 226 := by
    intro hb
    have hh := htable.2 (hBm.symm.trans hb)
    change (r - 1) % 27 = 15 at hh
    exact hr16 (by omega)
  have hWA := triplingEvenHelper_weight_of_residues hW (c := A)
    (by rw [← Nat.mod_mod_of_dvd A (by decide : 2 ∣ 16), hA16]) (by omega) (by omega)
    (hA243 1 (by decide)) (hA243 226 (by decide))
  have hWB := triplingEvenHelper_weight_of_residues hW (c := B)
    (by rw [← Nat.mod_mod_of_dvd B (by decide : 2 ∣ 16), hB16]) (by omega) (by omega) hB1 hB17
  have hAvalue : A = 288 * (w + 1) - 26 := by
    rw [hshape, ← mul_assoc]
    rfl
  have hBA : B ≤ A := Nat.sub_le_sub_right
    (Nat.mul_le_mul_right r (by decide : 147456 ≤ 165888)) 26
  have hAprice : A < W b := hAvalue.symm ▸ hfund
  have hpA : W A < W b := hWA.trans_lt hAprice
  have hpB : W B < W b := hWB.trans_lt (hBA.trans_lt hAprice)
  have hneg := triplingNegativePhase_adjacentRetimedOfPrices hp (p := 2) (by decide) hr hpA hpB hbelow
  have hl := adaptive_odd_shift 7 (9 * r) (by positivity)
  have hR := adaptive_odd_shift 6 (9 * r) (by positivity)
  rw [show 2 ^ 7 * (9 * r) - 1 = 1 + 2 * w by norm_num; omega,
    show 3 ^ 7 * (9 * r) = 3 ^ 9 * r by ring] at hl
  rw [show 2 ^ 6 * (9 * r) - 1 = w by norm_num; omega,
    show 3 ^ 6 * (9 * r) = 3 ^ 8 * r by ring] at hR
  exact (widthOneRetimed_label hp hl).trans (hneg.symm.trans (widthOneRetimed_label hp hR).symm)

/-- This is the entire at-least-six-bit sector of the effective-width-one
depth-zero, phase-two, clock-four comparison. -/
theorem triplingAgreement_of_clockFourPhaseTwoH1DepthSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hguard : b % 18432 = 17065) (hcharged : 1048576 * b ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let j := b / 18432
  let k := 29 + 32 * j
  let r := 25 + 27 * j
  let w := 14399 + 15552 * j
  have hb : b = 17065 + 18432 * j := by dsimp [j]; omega
  have hw : w + 1 = 576 * r := by dsimp [w, r]; omega
  have hr : r % 27 = 25 := by dsimp [r]; omega
  have hbudget : 288 * (w + 1) - 26 < W b := by dsimp [w]; omega
  have htarget := triplingAgreement_of_lowSecondaryWidthOneRetimedSix hp hW hw
    (by omega) (by omega) hbudget hbelow
  have hl : shortcutStep^[4] b = 1 + 2 * w := by
    rw [show b = 361 + 2 ^ 4 * (36 * k) by rw [hb]; dsimp [k]; ring, shortcutIterate_add_pow,
      show shortcutStep^[4] 361 = 611 by decide, show shortcutSlope 4 361 = 27 by decide]
    dsimp [w, k]
    ring
  have hr' : shortcutStep^[5] (9 * b - 1) = w := by
    rw [show 9 * b - 1 = 3248 + 2 ^ 5 * (162 * k) by rw [hb]; dsimp [k]; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 3248 = 305 by decide,
      show shortcutSlope 5 3248 = 3 by decide]
    dsimp [w, k]
    ring
  exact (widthOneRetimed_label hp hl).trans (htarget.trans (widthOneRetimed_label hp hr').symm)

#print axioms triplingNegativePhase_adjacentRetimedOfPrices
#print axioms triplingAgreement_of_lowSecondaryWidthOneRetimedSix
#print axioms triplingAgreement_of_clockFourPhaseTwoH1DepthSix

end CollatzConjecture
