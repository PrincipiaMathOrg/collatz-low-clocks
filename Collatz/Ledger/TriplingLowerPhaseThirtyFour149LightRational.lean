import Collatz.Ledger.TriplingLowerPhaseThirtyFour149HighRational
import Collatz.Ledger.TriplingClockThirtyOneEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 700

private theorem lightRational149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lightRational149Paid {P : ℕ → Prop} {W : ℕ → ℕ}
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

private theorem lightRational149Unit {δ t h w : ℕ} (hδ : δ ≤ 1)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w) : w % 3 ≠ 0 := by
  have hdvd : (3 : ℕ) ∣ 3 ^ (113 - δ) * t :=
    (show 3 ^ 1 ∣ 3 ^ (113 - δ) from pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have hmod : triplingLowerPhaseThirtyFour149Neighbor δ t % 3 = 2 := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
  intro he
  rw [hR, Nat.mul_mod, he, mul_zero] at hmod
  contradiction


/-- The large 19/170 anchors have price one for every compatible rank. -/
theorem triplingPositive_nineteenLightWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {m e v : ℕ} (hm : 3 ≤ m) : W (triplingPositiveNineteenBase m e v) = triplingPositiveNineteenBase m e v := by
  let c := triplingPositiveNineteenBase m e v
  have h16 : c % 16 = 3 := by
    obtain ⟨k, hk⟩ :=
      (show 16 ∣ (2 : ℕ) ^ (14 + e) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ 14 + e))
    dsimp only [c, triplingPositiveNineteenBase]
    rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
  have h27 : c % 27 = 19 := by
    obtain ⟨k, hk⟩ := (show 27 ∣ (3 : ℕ) ^ m from Nat.pow_dvd_pow 3 hm)
    dsimp only [c, triplingPositiveNineteenBase]
    rw [hk, show 19 + 2 ^ (14 + e) * (27 * k * v) =
      19 + 27 * (2 ^ (14 + e) * (k * v)) by ring, Nat.add_mul_mod_self_left]
  have avoid16 (n r : ℕ) (hd : 16 ∣ n) (hr : r % 16 ≠ 3) : c % n ≠ r := by
    intro he
    have h := congrArg (fun x : ℕ => x % 16) he
    rw [Nat.mod_mod_of_dvd _ hd, h16] at h
    exact hr h.symm
  have avoid27 (r : ℕ) (hr : r % 27 ≠ 19) : c % 4782969 ≠ r := by
    intro he
    have h := congrArg (fun x : ℕ => x % 27) he
    rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 4782969), h27] at h
    exact hr h.symm
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]
    decide
  have hlight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid16 8192 2031 (by decide) (by decide),
      avoid16 16 1 (by decide) (by decide), avoid27 1 (by decide), avoid27 4782952 (by decide),
      avoid16 1099511627776 1099511627759 (by decide) (by decide),
      avoid16 1099511627776 1099511627768 (by decide) (by decide),
      avoid16 1099511627776 1099511627775 (by decide) (by decide),
      avoid16 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hlight (Or.inl h4) (avoid16 262144 194543 (by decide) (by decide)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

def triplingPositiveLightTailEnd (n : ℕ) : ℕ := n / 2 - 1 + n % 2

/-- Use the capped phase comparisons only to reach pure phase seven, then
fund the rest with the protected 19/170 anchors. -/
theorem triplingAgreement_of_lightPositiveHalvingTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w n : ℕ} (hn : 16 ≤ n) (hw : Odd w) (ha : P w ↔ P (9 * w))
    (hcap : 1048576 * triplingPositiveSmallPhaseBase w 13 < W b)
    (hwindow : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd n) * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P w ↔ P (1 + 2 ^ n * w) := by
  let i := n / 2 - 1
  let e := n % 2
  let j := triplingPositiveLightTailEnd n
  have hpart : P (9 * w) ↔ P (3 ^ 7 * w) := by
    have hl := triplingPositive_smallPhaseCapWindow hp hW.2.1 (b := b) (a := 4) (z := 14) hw
      (by decide) (by decide) hcap hbelow
    simpa only [triplingMixedPhaseLabel, show (4 : ℕ) / 2 = 2 by decide,
      show (14 : ℕ) / 2 = 7 by decide, show (4 : ℕ) % 2 = 0 by decide,
      show (14 : ℕ) % 2 = 0 by decide, ite_true, show (3 : ℕ) ^ 2 = 9 by decide] using hl
  have hz : 7 ≤ j := by dsimp [j, triplingPositiveLightTailEnd]; omega
  have hpath := ha.trans (hpart.trans (triplingPositive_pureWindowFromSeven hp hW hw hz hwindow hbelow))
  have hlabel : P (1 + 2 ^ n * w) ↔ P (triplingMixedPhaseLabel w i e) := by
    have h := triplingRationalBridgePhase hp (X := w) (n := n) (E := 0) (i := i) hw (by dsimp [i]; omega)
    simpa only [pow_zero, one_mul, e] using h
  apply hpath.trans
  apply Iff.trans _ hlabel.symm
  by_cases he : e = 0
  · rw [show j = i + e from rfl, he, Nat.add_zero]
    simp only [triplingMixedPhaseLabel, ite_true]
  have he2 : e < 2 := Nat.mod_lt _ (by decide)
  have he1 : e = 1 := by omega
  let m := i - 4
  have hm : 3 ≤ m := by dsimp [m, i]; omega
  have hj : j = m + 5 := by
    change i + e = m + 5
    dsimp [m, i]
    omega
  let c := triplingPositiveNineteenBase m 0 w
  have hsize : c ≤ (19 + 2 ^ 14 * 3 ^ m) * w := by
    dsimp only [c, triplingPositiveNineteenBase, Nat.add_zero]
    rw [add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hw.pos) le_rfl
  have hcost : W c < W b := by
    rw [show W c = c from triplingPositive_nineteenLightWeight hW hm]
    have hlt : c < (20 + 2 ^ 14 * 3 ^ m) * w :=
      hsize.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hw.pos)
    have heq : triplingPositiveNineteenWindowPrice j = 20 + 2 ^ 14 * 3 ^ m := by
      rw [triplingPositiveNineteenWindowPrice, hj, show m + 5 - 5 = m by omega]
    have hbudget : triplingPositiveNineteenWindowPrice j * w ≤ b := hwindow
    rw [heq] at hbudget
    exact hlt.trans_le (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have edge := triplingPositive_nineteenBridge hp (e := 0) (by omega : 2 ≤ m) (by decide) hw hcost hbelow
  simpa only [hj, he1, triplingMixedPhaseLabel, Nat.add_zero, one_ne_zero, ite_true, ite_false,
    show (1 : ℕ) - 0 = 1 by decide, show m + 4 = i by dsimp [m]; omega] using edge

/-- The negative upper replay is already available at depth three. -/
theorem triplingLowerPhaseThirtyFour149_highRationalUpper {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {δ t h w : ℕ} (hδ : δ ≤ 1)
    (hh : 3 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hphase : (3 ^ h * w) % 4 = 1) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔
      P (9 * (triplingLowerPhaseThirtyFour149RationalHelper δ).value t - 1) := by
  let c := (triplingLowerPhaseThirtyFour149RationalHelper δ).value t
  have hscale : (3 : ℕ) ^ 10 * c + 68396 = 2 ^ (16 + h) * w := by
    rw [pow_add, mul_assoc, ← hR]
    simp only [c, triplingLowerPhaseThirtyFour149RationalHelper, TriplingLowerAffineForm.value,
      triplingLowerPhaseThirtyFour149Neighbor]
    rw [show 113 - δ = 10 + (103 - δ) by omega, pow_add]
    ring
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
  have hsource : P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (3 ^ h * w - 1) := by
    rw [hR]
    exact lightRational149Label hp (adaptive_odd_shift h w hw.pos)
  exact hsource.trans (hjoin.symm.trans ((lightRational149Label hp hodd).symm.trans
    (lightRational149Label hp hupper).symm))

/-- The rational helper reaches the positive lift without spending any of
the later positive phase budget. -/
theorem triplingLowerPhaseThirtyFour149_highRationalEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 7 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hphase : (3 ^ h * w) % 4 = 1) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (1 + 2 ^ (h - 7) * w) := by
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
  have hpaid := lightRational149Paid hp hW hδ ht hbudget hbelow
  exact (triplingLowerPhaseThirtyFour149_highRationalUpper hp hδ (by omega) hw hR hphase).trans
    (hpaid.symm.trans (lightRational149Label hp hlow))

/-- This protected helper has a zero reference on its upper arm and a
different reference clock on its lower arm. The odd cofactor and the
lift `1 + 2 ^ (h - 7) * w` therefore have the same label. -/
theorem triplingLowerPhaseThirtyFour149_zeroRationalEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 7 ≤ h)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 ^ (h - 7) * w) ↔ P w := by
  let a : TriplingLowerAffineForm := ⟨404338276, 2 ^ 8 * 3 ^ (107 - δ)⟩
  let c := a.value t
  have hchart : triplingLowerAffineCheck (2 ^ (180 - δ)) a.upper 0 0 a
      [⟨a, false, 0, 0, false⟩] = true := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hQ : a.upper.value t = 9 * c - 1 := by
    simp only [a, c, TriplingLowerAffineForm.upper, TriplingLowerAffineForm.value]
    rw [Nat.mul_assoc, Nat.mul_add]
    omega
  have hpaid : P c ↔ P (9 * c - 1) := by
    rw [← hQ]
    exact triplingLowerAffinePath_labels hp hW hchart ht hbudget hbelow
  have hscale : (3 : ℕ) ^ 6 * c + 8252 = 2 ^ (8 + h) * w := by
    rw [pow_add, mul_assoc, ← hR]
    simp only [a, c, TriplingLowerAffineForm.value, triplingLowerPhaseThirtyFour149Neighbor]
    rw [show 113 - δ = 6 + (107 - δ) by omega, pow_add (3 : ℕ)]
    ring
  have hleft : (3 : ℤ) ^ 6 * (c : ℤ) + 8252 = 2 ^ (15 + (h - 7)) * (w : ℤ) := by
    rw [show 15 + (h - 7) = 8 + h by omega]
    exact_mod_cast hscale
  have hlow := shortcutRational_lift_to_integer (M := 6) (k := 15) (H := h - 7) (e := 0)
    (z := 1) hleft (by decide) (by decide)
  have hlow' : shortcutStep^[15] c = 1 + 2 ^ (h - 7) * w := by
    simp only [pow_zero, one_mul] at hlow
    exact_mod_cast hlow
  have hpos : 0 < c := (by decide : (0 : ℕ) < 404338276).trans_le (Nat.le_add_right _ _)
  have hscaleQ : (3 : ℕ) ^ 4 * (9 * c - 1) + 8333 = 2 ^ (8 + h) * w := by
    rw [← hscale]
    calc
      _ = 81 * ((9 * c - 1) + 1) + 8252 := by rw [show (3 : ℕ) ^ 4 = 81 by decide]; ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 9 * c)]; ring
  have hright : (3 : ℤ) ^ 4 * ((9 * c - 1 : ℕ) : ℤ) + 8333 = 2 ^ (14 + (h - 6)) * (w : ℤ) := by
    rw [show 14 + (h - 6) = 8 + h by omega]
    exact_mod_cast hscaleQ
  have hhigh := shortcutRational_lift_to_integer (M := 4) (k := 14) (H := h - 6) (e := 0)
    (z := 0) hright (by decide) (by decide)
  have hhigh' : shortcutStep^[14] (9 * c - 1) = 2 ^ (h - 6) * w := by
    simp only [pow_zero, one_mul, zero_add] at hhigh
    exact_mod_cast hhigh
  exact (lightRational149Label hp hlow').symm.trans (hpaid.trans
    ((lightRational149Label hp hhigh').trans (lightRational149Label hp (shortcutFork_halvings (h - 6) w))))

theorem triplingLowerPhaseThirtyFour149_lightRationalOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 23 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hphase : (3 ^ h * w) % 4 = 1) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hnine : 2 ^ 33 * w ≤ b)
    (hwindow : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h - 7)) * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  have hleft := triplingLowerPhaseThirtyFour149_highRationalEntry hp hW hδ ht (by omega : 7 ≤ h)
    hw hR hphase hbudget hbelow
  have hstart := triplingOddNine_of_unitWithBudget hp hW hw (lightRational149Unit hδ hR) hnine hbelow
  have hcap : 1048576 * triplingPositiveSmallPhaseBase w 13 < W b := by
    have hsmall : 1048576 * triplingPositiveSmallPhaseBase w 13 < 2 ^ 33 * w := by
      have hwpos := hw.pos
      norm_num [triplingPositiveSmallPhaseBase, Nat.mul_add, Nat.mul_assoc]
      omega
    exact hsmall.trans_le (hnine.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hright := triplingAgreement_of_lightPositiveHalvingTail hp hW (by omega : 16 ≤ h - 7) hw
    hstart.symm hcap hwindow hbelow
  have htarget : P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P w := by
    rw [hR]
    exact lightRational149Label hp (shortcutFork_halvings h w)
  exact hleft.trans (hright.symm.trans htarget.symm)

private theorem lightRational149Window {h : ℕ} (hh : 33 ≤ h) :
    triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (h - 7)) ≤ 2 ^ h := by
  let k := (h - 33) / 2
  let e := (h - 33) % 2
  have he : e = 0 ∨ e = 1 := by dsimp [e]; omega
  have hj : triplingPositiveLightTailEnd (h - 7) - 5 = 7 + e + k := by
    unfold triplingPositiveLightTailEnd
    have hm : (h - 7) % 2 = e := by dsimp [e]; omega
    rw [hm]
    dsimp [k, e]
    omega
  have hpow : (2 : ℕ) ^ h = 2 ^ (33 + e) * 4 ^ k := by
    rw [show h = 33 + e + 2 * k by dsimp [e, k]; omega, pow_add, pow_mul (2 : ℕ) 2 k,
      show (2 : ℕ) ^ 2 = 4 by decide]
  have hstart : 20 + 2 ^ 14 * 3 ^ (7 + e) ≤ (2 : ℕ) ^ (33 + e) := by
    rcases he with he | he <;> rw [he] <;> decide
  have hscale : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
  have hone : (1 : ℕ) ≤ 4 ^ k := Nat.succ_le_of_lt (by positivity)
  calc
    _ = 20 + 2 ^ 14 * (3 ^ (7 + e) * 3 ^ k) := by rw [triplingPositiveNineteenWindowPrice, hj, pow_add]
    _ ≤ 20 * 4 ^ k + 2 ^ 14 * (3 ^ (7 + e) * 4 ^ k) := by
      exact Nat.add_le_add (by simpa only [mul_one] using Nat.mul_le_mul_left 20 hone)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hscale))
    _ = (20 + 2 ^ 14 * 3 ^ (7 + e)) * 4 ^ k := by ring
    _ ≤ (2 ^ (33 + e)) * 4 ^ k := Nat.mul_le_mul_right _ hstart
    _ = _ := hpow.symm

/-- The protected positive continuation covers every primary phase-one
branch starting at depth 33, with no extra condition on the terminal run. -/
def TriplingLowerPhaseThirtyFour149LightRationalCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 33 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ (3 ^ h * w) % 4 = 1

theorem triplingAgreement_of_lowerPhaseThirtyFour149LightRationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149LightRationalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hm⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRle : 2 ^ h * w ≤ 2 ^ d * u := calc
    _ = triplingLowerPhaseThirtyFour149Neighbor δ t := hR.symm
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  have hnine := (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh)).trans hRle
  have hwindow := (Nat.mul_le_mul_right w (lightRational149Window hh)).trans hRle
  exact triplingLowerPhaseThirtyFour149_lightRationalOfPrices hp hW hδ ht.pos (by omega : 23 ≤ h)
    hw hR hm hbudget hnine hwindow hbelow

/-- The support helper and the negative rational helper share their earlier
lower landing. This reaches the latter upper arm at every cofactor. -/
theorem triplingLowerPhaseThirtyFour149_neighborHighRationalUpper {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔
      P (9 * (triplingLowerPhaseThirtyFour149RationalHelper δ).value t - 1) := by
  let a := triplingLowerPhaseThirtyFour149RationalHelper δ
  let c : TriplingLowerAffineForm := ⟨1795032190, 2 ^ 26 * 3 ^ (97 - δ)⟩
  let R : TriplingLowerAffineForm := ⟨1151416451, 3 ^ (113 - δ)⟩
  have hcheck : triplingLowerAffineCheck (2 ^ (180 - δ)) a.upper 0 0 R
      [⟨c, true, 0, 26, false⟩, ⟨a, false, 26, 16, false⟩] = true := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hupper : a.upper.value t = 9 * a.value t - 1 := by
    simp only [a, triplingLowerPhaseThirtyFour149RationalHelper, TriplingLowerAffineForm.upper,
      TriplingLowerAffineForm.value]
    rw [Nat.mul_assoc, Nat.mul_add]
    omega
  have result := triplingLowerAffinePath_labels hp hW hcheck ht hbudget hbelow
  rw [hupper] at result
  exact result

/-- A common landing of two rational helpers replaces the positive
phase window throughout the primary phase-one branch from depth three. -/
def TriplingLowerPhaseThirtyFour149PairedRationalCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 3 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ (3 ^ h * w) % 4 = 1

theorem triplingAgreement_of_lowerPhaseThirtyFour149PairedRationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149PairedRationalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hm⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hleft := triplingLowerPhaseThirtyFour149_highRationalUpper hp hδ hh hw hR hm
  have hright := triplingLowerPhaseThirtyFour149_neighborHighRationalUpper hp hW hδ ht.pos hbudget hbelow
  exact hleft.trans hright.symm

#print axioms triplingPositive_nineteenLightWeight
#print axioms triplingAgreement_of_lightPositiveHalvingTail
#print axioms triplingLowerPhaseThirtyFour149_highRationalUpper
#print axioms triplingLowerPhaseThirtyFour149_highRationalEntry
#print axioms triplingLowerPhaseThirtyFour149_lightRationalOfPrices
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149LightRationalCovered
#print axioms triplingLowerPhaseThirtyFour149_zeroRationalEntry
#print axioms triplingLowerPhaseThirtyFour149_neighborHighRationalUpper
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149PairedRationalCovered

end CollatzConjecture
