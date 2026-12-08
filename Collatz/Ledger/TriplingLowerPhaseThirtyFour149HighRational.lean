import Collatz.Ledger.TriplingLowerPhaseThirtyFour149PhaseOne
import Collatz.Ledger.TriplingRationalSignedReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 700

private theorem highRational149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The rational entry at denominator `3^10`, written as an affine helper
over the original width-149 cofactor. -/
def triplingLowerPhaseThirtyFour149RationalHelper (δ : ℕ) : TriplingLowerAffineForm :=
  ⟨1277908660, 2 ^ 16 * 3 ^ (103 - δ)⟩

private theorem highRational149Paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((triplingLowerPhaseThirtyFour149RationalHelper δ).value t) ↔
      P (9 * (triplingLowerPhaseThirtyFour149RationalHelper δ).value t - 1) := by
  let a := triplingLowerPhaseThirtyFour149RationalHelper δ
  have hchart : triplingLowerAffineCheck (2 ^ (180 - δ)) a.upper 0 0 a
      [⟨a, false, 0, 0, false⟩] = true := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hQ : a.upper.value t = 9 * a.value t - 1 := by
    simp only [a, triplingLowerPhaseThirtyFour149RationalHelper, TriplingLowerAffineForm.upper,
      TriplingLowerAffineForm.value]
    rw [Nat.mul_add, Nat.mul_assoc]
    omega
  exact (triplingLowerAffinePath_labels hp hW hchart ht hbudget hbelow).trans (by rw [hQ])

private theorem highRational149Unit {δ t h w : ℕ} (hδ : δ ≤ 1)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w) : w % 3 ≠ 0 := by
  have hdvd : (3 : ℕ) ∣ 3 ^ (113 - δ) * t :=
    (show 3 ^ 1 ∣ 3 ^ (113 - δ) from pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have hmod : triplingLowerPhaseThirtyFour149Neighbor δ t % 3 = 2 := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
  intro he
  rw [hR, Nat.mul_mod, he, mul_zero] at hmod
  contradiction

/-- This rational pair uses arbitrary available prices for the positive
window and the original, explicitly checked unit-cofactor price at entry. -/
theorem triplingLowerPhaseThirtyFour149_highRationalOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 13 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hphase : (3 ^ h * w) % 4 = 1) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hnine : 2 ^ 33 * w ≤ b) (hprice : 1048576 * triplingPositiveSmallPhaseBase w (h - 10) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  let c := (triplingLowerPhaseThirtyFour149RationalHelper δ).value t
  have hscale : (3 : ℕ) ^ 10 * c + 68396 = 2 ^ (16 + h) * w := by
    rw [pow_add, mul_assoc, ← hR]
    simp only [c, triplingLowerPhaseThirtyFour149RationalHelper, TriplingLowerAffineForm.value,
      triplingLowerPhaseThirtyFour149Neighbor]
    rw [show 113 - δ = 10 + (103 - δ) by omega, pow_add]
    ring
  have hleft : (3 : ℤ) ^ 10 * (c : ℤ) + 68396 = 2 ^ (23 + (h - 7)) * (w : ℤ) := by
    rw [show 23 + (h - 7) = 16 + h by omega]
    exact_mod_cast hscale
  have hlift := shortcutRational_lift_to_integer (M := 10) (k := 23) (H := h - 7) (e := 0)
    (z := 1) hleft (by decide) (by decide)
  have hlow : shortcutStep^[23] c = 1 + 2 ^ (h - 7) * w := by
    simp only [pow_zero, one_mul] at hlift
    exact_mod_cast hlift
  have hpos : 0 < c := (by decide : (0 : ℕ) < 1277908660).trans_le (Nat.le_add_right _ _)
  have hQ : (3 : ℕ) ^ 8 * (9 * c - 1) + 74957 = 2 ^ (16 + h) * w := by
    rw [← hscale]
    calc
      _ = 6561 * ((9 * c - 1) + 1) + 68396 := by rw [show (3 : ℕ) ^ 8 = 6561 by decide]; ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 9 * c)]; ring
  have hright : (3 : ℤ) ^ 8 * ((9 * c - 1 : ℕ) : ℤ) + 74957 = 2 ^ (19 + (h - 3)) * (w : ℤ) := by
    rw [show 19 + (h - 3) = 16 + h by omega]
    exact_mod_cast hQ
  have hupper := shortcutRational_lift_to_signedBasin (M := 8) (k := 19) (H := h - 3)
    (e := 2) .minusOne hright (by decide) (by decide)
  change shortcutStep^[19] (9 * c - 1) = 2 ^ (h - 3) * 3 ^ 2 * w - 1 at hupper
  have hodd := adaptive_odd_shift (h - 3) (3 ^ 2 * w) (by have := hw.pos; positivity)
  have hscale3 : 3 ^ (h - 3) * (3 ^ 2 * w) = 3 ^ (h - 1) * w := by
    rw [← mul_assoc, ← pow_add, show h - 3 + 2 = h - 1 by omega]
  rw [hscale3] at hodd
  rw [mul_assoc] at hupper
  have hprev : 3 * (3 ^ (h - 1) * w) = 3 ^ h * w := by
    calc
      _ = (3 ^ 1 * 3 ^ (h - 1)) * w := by rw [pow_one, mul_assoc]
      _ = _ := by rw [← pow_add, show 1 + (h - 1) = h by omega]
  have hmerge : (3 ^ (h - 1) * w) % 4 = 3 := by
    have h := congrArg (fun x : ℕ => x % 4) hprev
    rw [hphase, Nat.mul_mod] at h
    omega
  have hjoin := adaptive_free_phase hp hmerge
  rw [hprev] at hjoin
  have hpaid := highRational149Paid hp hW hδ ht hbudget hbelow
  have hcap := triplingAgreement_of_pricedPositiveHalvingTail hp hW (n := h - 7) (by omega) hw
    (highRational149Unit hδ hR) hnine (by rwa [show h - 7 - 3 = h - 10 by omega]) hbelow
  have hsource : P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (3 ^ h * w - 1) := by
    rw [hR]
    exact highRational149Label hp (adaptive_odd_shift h w hw.pos)
  have htarget : P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P w := by
    rw [hR]
    exact highRational149Label hp (shortcutFork_halvings h w)
  exact hsource.trans (hjoin.symm.trans ((highRational149Label hp hodd).symm.trans
    ((highRational149Label hp hupper).symm.trans (hpaid.symm.trans
      ((highRational149Label hp hlow).trans (hcap.symm.trans htarget.symm))))))

private theorem highRational149RawRoom {δ t b : ℕ} (hδ : δ ≤ 1) (ht : 0 < t)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) : 7 * triplingLowerPhaseThirtyFour149Neighbor δ t ≤ 4 * b := by
  have hcoef : 7 * (1151416451 + 3 ^ (113 - δ)) ≤ 4 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hR : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
  exact (Nat.mul_le_mul_left _ hR).trans (by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right t hcoef).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget))

private theorem highRational149Window {h : ℕ} (hh : 64 ≤ h) :
    4 * (1048576 * triplingPositiveSmallPhaseBase 1 (h - 10)) < 7 * 2 ^ h := by
  let k := (h - 64) / 2
  let e := (h - 64) % 2
  let C := if e = 0 then 12 else 24
  have he : e = 0 ∨ e = 1 := by dsimp [e]; omega
  have hp : (h - 10) / 2 - 1 = 26 + k := by dsimp [k]; omega
  have hm : (h - 10) % 2 = e := by dsimp [e]; omega
  have hpow : (2 : ℕ) ^ h = 2 ^ (64 + e) * 4 ^ k := by
    rw [show h = 64 + e + 2 * k by dsimp [e, k]; omega, pow_add, pow_mul (2 : ℕ) 2 k,
      show (2 : ℕ) ^ 2 = 4 by decide]
  have hstart : 4 * (1048576 * (1 + C * 3 ^ 26)) < 7 * 2 ^ (64 + e) := by
    rcases he with he | he <;> simp only [C, he, ite_true, one_ne_zero, ite_false] <;> decide
  have hg : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
  have h1 : (1 : ℕ) ≤ 4 ^ k := Nat.succ_le_of_lt (by positivity)
  calc
    _ = 4 * (1048576 * (1 + C * (3 ^ 26 * 3 ^ k))) := by
      rw [triplingPositiveSmallPhaseBase, hp, hm, pow_add, mul_one]
    _ ≤ 4 * (1048576 * (4 ^ k + C * (3 ^ 26 * 4 ^ k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add h1
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg))))
    _ = (4 * (1048576 * (1 + C * 3 ^ 26))) * 4 ^ k := by ring
    _ < (7 * 2 ^ (64 + e)) * 4 ^ k := Nat.mul_lt_mul_of_pos_right hstart (by positivity)
    _ = _ := by rw [hpow, mul_assoc]

/-- For any width-149 branch with at least 64 leading odd shortcuts, the
rational entry closes the phase with two or more terminal halvings. -/
def TriplingLowerPhaseThirtyFour149HighRationalCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 64 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ (3 ^ h * w) % 4 = 1

theorem triplingAgreement_of_lowerPhaseThirtyFour149HighRationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149HighRationalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hm⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hroom := highRational149RawRoom hδ ht.pos hbudget
  rw [hR] at hroom
  have hb : 2 ^ h * w ≤ 2 ^ d * u := by omega
  have hnine : 2 ^ 33 * w ≤ 2 ^ d * u :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : 33 ≤ h))).trans hb
  have hwindow : triplingPositiveSmallPhaseBase w (h - 10) ≤ triplingPositiveSmallPhaseBase 1 (h - 10) * w := by
    unfold triplingPositiveSmallPhaseBase
    rw [add_mul, one_mul, mul_one, mul_assoc]
    exact Nat.add_le_add_right hw.pos _
  have hp' : 4 * (1048576 * triplingPositiveSmallPhaseBase w (h - 10)) < 4 * (2 ^ d * u) := calc
    _ ≤ (4 * (1048576 * triplingPositiveSmallPhaseBase 1 (h - 10))) * w := by
      simp only [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwindow)
    _ < (7 * 2 ^ h) * w := Nat.mul_lt_mul_of_pos_right (highRational149Window hh) hw.pos
    _ ≤ _ := by rw [mul_assoc]; exact hroom
  have hprice : 1048576 * triplingPositiveSmallPhaseBase w (h - 10) < W (2 ^ d * u) :=
    (Nat.lt_of_mul_lt_mul_left hp').trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))
  exact triplingLowerPhaseThirtyFour149_highRationalOfPrices hp hW hδ ht.pos (by omega) hw hR hm
    hbudget hnine hprice hbelow

#print axioms triplingLowerPhaseThirtyFour149_highRationalOfPrices
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149HighRationalCovered

end CollatzConjecture
