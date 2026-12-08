import Collatz.Ledger.TriplingG2G4OddRun
import Collatz.Ledger.TriplingPositiveClockOffset

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000

private theorem sixtyFiveSignedLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {l x y : ℕ}
    (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Shifting by two gives two negative-one lifts at clock 65. A single
consecutive phase window covers every multiple of `2^48` in the shift. -/
theorem triplingLateClock65_shiftTwoTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hbits : 2 ^ 48 ∣ w + 2) (hbudget : 2 ^ 30 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 3) ↔ P (118098 * w + 71611) := by
  have hwlarge := Nat.le_of_dvd (by omega : 0 < w + 2) hbits
  have hw : 4 ≤ w := by norm_num at hwlarge; omega
  obtain ⟨t, ht⟩ := hbits
  have htpos : 0 < t := by rw [eq_comm] at ht; norm_num at ht; omega
  have hscale : 2 ^ 49 * t = 2 * (w + 2) := by
    rw [ht, show (2 : ℕ) ^ 49 = 2 * 2 ^ 48 by decide, mul_assoc]
  have hleft : shortcutStep^[49] (2 * w + 3) = 3 ^ 49 * t - 1 := by
    rw [show 2 * w + 3 = 2 ^ 49 * t - 1 by rw [hscale]; omega]
    exact adaptive_odd_shift 49 t htpos
  let start : TriplingSignedLift := ⟨164585, 49, 10⟩
  have hstart : start.value t = 118098 * w + 71611 := by
    change 2 ^ 49 * 3 ^ 10 * t - 164585 = _
    rw [show 2 ^ 49 * 3 ^ 10 * t = 3 ^ 10 * (2 ^ 49 * t) by ring, hscale]
    norm_num
    omega
  have hright : shortcutStep^[49] (118098 * w + 71611) = 3 ^ 30 * t - 1 := by
    rw [← hstart]
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_zero, one_mul] using
      triplingSignedLanding_replay
        (by decide : TriplingSignedLanding start ⟨1, 0, 30⟩ 49 20) htpos
  have hprice : 1048576 * (648 * 2 ^ (49 - 1) * t) < W b := by
    have hraw : 1048576 * (648 * 2 ^ 48 * t) < 2 ^ 30 * w := by
      rw [mul_assoc 648 (2 ^ 48) t, ← ht]
      norm_num
      omega
    exact hraw.trans_le (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hwindow := triplingNegativePhase_capWindow hp hW htpos
    (i := 30) (j := 49) (by decide) (Or.inr ⟨by decide, hprice⟩) hbelow
  exact (sixtyFiveSignedLabel hp hleft).trans (hwindow.symm.trans (sixtyFiveSignedLabel hp hright).symm)

private theorem sixtyFiveShiftOnePositive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w e u : ℕ} (hw : 0 < w) (he : 45 ≤ e) (hu : Odd u)
    (hshape : w + 1 = 3 * (2 ^ e * u)) (hbudget : 2 ^ 30 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 3) ↔ P (9 * u) := by
  have hpow : (3 : ℕ) ^ (e / 2 - 1) ≤ 2 ^ e := by
    calc
      _ ≤ (4 : ℕ) ^ (e / 2 - 1) := Nat.pow_le_pow_left (by decide) _
      _ = (2 : ℕ) ^ (2 * (e / 2 - 1)) := by rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hbase : triplingPositiveSmallPhaseBase u e ≤ 1 + 24 * (2 ^ e * u) := by
    have hf : (if e % 2 = 0 then 12 else 24 : ℕ) ≤ 24 := by split_ifs <;> decide
    exact Nat.add_le_add_left (Nat.mul_le_mul hf (Nat.mul_le_mul_right u hpow)) 1
  have hprice : 1048576 * triplingPositiveSmallPhaseBase u (e + 1 - 1) < W b := by
    rw [Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_left _ hbase).trans_lt
      ((show 1048576 * (1 + 24 * (2 ^ e * u)) < 2 ^ 30 * w by norm_num; omega).trans_le hbudget)
  have hwindow := triplingPositive_smallPhaseCapWindow hp hW.2.1 hu
    (a := 4) (z := e + 1) (by decide) (by omega) hprice hbelow
  change P (9 * u) ↔ P (triplingMixedPhaseLabel u ((e + 1) / 2) ((e + 1) % 2)) at hwindow
  have hlabel := triplingRationalBridgePhase hp (n := e + 1) (E := 1) (i := (e + 1) / 2)
    hu rfl
  rw [show 1 + 2 ^ (e + 1) * (3 ^ 1 * u) = 2 * w + 3 by
    rw [pow_succ, pow_one, show (2 ^ e * 2) * (3 * u) = 2 * (3 * (2 ^ e * u)) by ring,
      ← hshape]
    omega] at hlabel
  exact hlabel.trans hwindow.symm

private theorem sixtyFiveShiftOneUpper {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w e u : ℕ} (he : 45 ≤ e) (hu : 0 < u) (hscale : 2 ^ e * u ≤ w)
    (hshape : w + 1 = 3 * (2 ^ e * u)) (hbudget : 2 ^ 30 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (118098 * w + 71611) ↔ P (3 ^ (e - 13) * u - 1) := by
  let a : TriplingSignedLift := ⟨46487, e + 1, 11⟩
  let z : TriplingSignedLift := ⟨61, e - 45, 34⟩
  let earlier : TriplingSignedLift := ⟨17, e - 28, 22⟩
  have ha : a.value u = 118098 * w + 71611 := by
    change 2 ^ (e + 1) * 3 ^ 11 * u - 46487 = _
    rw [pow_succ, show (2 ^ e * 2) * 3 ^ 11 * u = 118098 * (3 * (2 ^ e * u)) by ring,
      ← hshape]
    omega
  have hmin : a.offset < a.stride := by
    change 46487 < 2 ^ (e + 1) * 3 ^ 11
    exact (by decide : 46487 < 3 ^ 11).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hland : TriplingSignedLanding a z 46 23 :=
    ⟨hmin, by dsimp [a, z]; omega, rfl, by exact (by decide : TriplingSignedClock 46487 61 46 23)⟩
  have hperiodMin : earlier.offset < earlier.stride := by
    change 17 < 2 ^ (e - 28) * 3 ^ 22
    exact (by decide : 17 < 3 ^ 22).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hperiod : TriplingSignedLanding earlier z 17 12 :=
    ⟨hperiodMin, by dsimp [earlier, z]; omega, rfl, by exact (by decide : TriplingSignedClock 17 61 17 12)⟩
  have hprice : 2 ^ (e - 23) * 3 ^ 20 * u < b := by
    calc
      _ ≤ 2 ^ (e - 23) * 2 ^ 32 * u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
      _ = 2 ^ 9 * (2 ^ e * u) := by
        rw [← pow_add, show e - 23 + 32 = 9 + e by omega, pow_add]
        ring
      _ ≤ 2 ^ 9 * w := Nat.mul_le_mul_left _ hscale
      _ < 2 ^ 30 * w := Nat.mul_lt_mul_of_pos_right (by decide) (by omega)
      _ ≤ b := hbudget
  have hbridge := triplingOddRunMixer_link hp hW triplingOddRunMixerSeventeen
    (h := e - 23) (p := 20) (by omega) (by decide) hu
    (by change 5 ≤ e - 23; omega) (by change 17 ≤ e - 23; omega) hprice hbelow
  change P ((TriplingSignedLift.mk 17 (e - 23 - 5) 22).value u) ↔
    P (3 ^ (e - 23 - 17 + 27) * u - 1) at hbridge
  rw [show e - 23 - 5 = e - 28 by omega, show e - 23 - 17 + 27 = e - 13 by omega] at hbridge
  have hright := triplingSignedLanding_replay hland hu
  rw [ha] at hright
  have hjoint := sixtyFiveSignedLabel hp (triplingSignedLanding_replay hperiod hu)
  exact (sixtyFiveSignedLabel hp hright).trans (hjoint.symm.trans hbridge)

private theorem sixtyFiveShiftOneUnit (u : ℕ) (hunit : u % 3 ≠ 0) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ 11 ∧ (2 ^ k * u) % 9 = 1 := by
  have h : ∀ r : Fin 9, r.val % 3 ≠ 0 →
      ∃ k : Fin 12, 6 ≤ k.val ∧ (2 ^ k.val * r.val) % 9 = 1 := by decide
  have hr : (u % 9) % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
  obtain ⟨k, hk, hm⟩ := h ⟨u % 9, Nat.mod_lt _ (by decide)⟩ hr
  exact ⟨k.val, hk, by omega, by rw [← Nat.mul_mod_mod]; exact hm⟩

private theorem sixtyFiveShiftOneNegative {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w e u : ℕ} (hw : 0 < w) (he : 45 ≤ e) (hu : 0 < u) (hunit : u % 3 ≠ 0)
    (hscale : 2 ^ e * u ≤ w) (hshape : w + 1 = 3 * (2 ^ e * u))
    (hbudget : 2 ^ 30 * w ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P u ↔ P (3 ^ (e - 13) * u - 1) := by
  obtain ⟨k, hk, hkmax, hmod⟩ := sixtyFiveShiftOneUnit u hunit
  have hc : W (2 ^ k * u) < W b := by
    calc
      _ ≤ 1048576 * (2 ^ k * u) := hW.2.1 _
      _ = 2 ^ (20 + k) * u := by rw [pow_add]; ring
      _ ≤ 2 ^ e * u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ w := hscale
      _ < 2 ^ 30 * w := by norm_num; omega
      _ ≤ W b := hbudget
  have hpaid := hbelow (2 ^ k * u) (by positivity) hmod hc
  have hrun := adaptive_odd_shift k (9 * u) (by positivity)
  rw [show 2 ^ k * (9 * u) = 9 * (2 ^ k * u) by ring,
    show 3 ^ k * (9 * u) = 3 ^ (k + 2) * u by rw [pow_add]; ring] at hrun
  have hentry : P u ↔ P (3 ^ (k + 2) * u - 1) :=
    (sixtyFiveSignedLabel hp (shortcutFork_halvings k u)).symm.trans
      (hpaid.trans (sixtyFiveSignedLabel hp hrun))
  have hprice : 1048576 * (648 * 2 ^ (e - 13 - 1) * u) < W b := by
    calc
      _ = 41472 * ((2 ^ 14 * 2 ^ (e - 13 - 1)) * u) := by ring
      _ = 13824 * (w + 1) := by
        rw [← pow_add, show 14 + (e - 13 - 1) = e by omega, hshape]
        ring
      _ < 2 ^ 30 * w := by norm_num; omega
      _ ≤ W b := hbudget
  have hwindow := triplingNegativePhase_capWindow hp hW (i := k + 2) (j := e - 13)
    hu (by omega) (Or.inr ⟨by omega, hprice⟩) hbelow
  exact hentry.trans hwindow

set_option maxHeartbeats 800000 in
/-- The shift by one joins an ordinary positive reference to the negative
seventeen cycle using a pure comparison at its odd ternary unit. -/
theorem triplingLateClock65_shiftOneTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hbits : 2 ^ 45 ∣ w + 1) (hres : w % 2187 = 626) (hbudget : 2 ^ 30 * w ≤ b)
    (hPure : ∀ u, Odd u → u % 3 ≠ 0 → 2 ^ 33 * u ≤ b → (P (9 * u) ↔ P u))
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 3) ↔ P (118098 * w + 71611) := by
  have hw : 0 < w := by omega
  have hw9 : w % 9 = 5 := by rw [← Nat.mod_mod_of_dvd w (by decide : 9 ∣ 2187), hres]
  have hs9 : (w + 1) % 9 = 6 := by omega
  have hs3 : (w + 1) % 3 = 0 := by rw [← Nat.mod_mod_of_dvd (w + 1) (by decide : 3 ∣ 9), hs9]
  obtain ⟨e, t, ht, hodd⟩ := adaptive_exists_odd_part (w + 1) (by omega)
  have he : 45 ≤ e := le_of_not_gt fun he => adaptive_not_dvd_of_short he hodd (ht ▸ hbits)
  have hmod : Nat.ModEq 3 (2 ^ e * t) (2 ^ e * 0) := by
    rw [← ht, mul_zero]
    exact hs3
  have ht3 : 3 ∣ t := Nat.dvd_of_mod_eq_zero
    (hmod.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_right e))
  obtain ⟨u, hu⟩ := ht3
  have hoddU : Odd u := by
    have htodd := Nat.odd_iff.mp hodd
    rw [hu] at htodd
    exact Nat.odd_iff.mpr (by omega)
  have hshape : w + 1 = 3 * (2 ^ e * u) := by rw [ht, hu]; ring
  have hunit : u % 3 ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero h
    have hdiv : 9 ∣ w + 1 := by
      exact ⟨2 ^ e * v, by rw [hshape, hv]; ring⟩
    exact (by decide : (6 : ℕ) ≠ 0) (hs9.symm.trans (Nat.mod_eq_zero_of_dvd hdiv))
  have hscale : 2 ^ e * u ≤ w := by
    have hpos : 0 < 2 ^ e * u := by have := hoddU.pos; positivity
    have hx : 1 ≤ 2 ^ e * u := hpos
    have hle : 2 ^ e * u + 1 ≤ w + 1 := by
      rw [hshape]
      calc
        _ ≤ 2 ^ e * u + 2 ^ e * u := Nat.add_le_add_left hx _
        _ = 2 * (2 ^ e * u) := (two_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_of_add_le_add_right hle
  have hpurePrice : 2 ^ 33 * u ≤ b := by
    calc
      _ ≤ 2 ^ e * u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ w := hscale
      _ ≤ 2 ^ 30 * w := by
        simpa only [one_mul] using Nat.mul_le_mul_right w (by decide : (1 : ℕ) ≤ 2 ^ 30)
      _ ≤ b := hbudget
  have hbudgetW := hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hL := sixtyFiveShiftOnePositive hp hW hw he hoddU hshape hbudgetW hbelow
  have hR := sixtyFiveShiftOneUpper hp hW he hoddU.pos hscale hshape hbudget hbelow
  have hnegative := sixtyFiveShiftOneNegative hp hW hw he hoddU.pos hunit hscale hshape hbudgetW hbelow
  exact hL.trans ((hPure u hoddU hunit hpurePrice).trans (hnegative.trans hR.symm))

private theorem sixtyFiveSignedMinusOne {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (h q : ℕ) {t : ℕ} (ht : 0 < t) :
    P ((TriplingSignedLift.mk 1 h q).value t) ↔ P (3 ^ (h + q) * t - 1) := by
  have hr := adaptive_odd_shift h (3 ^ q * t) (by positivity)
  exact sixtyFiveSignedLabel hp (by
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_add, mul_assoc] using hr)

private theorem sixtyFiveShiftThreeLowerClock :
    TriplingSignedLanding ⟨3, 33, 0⟩ ⟨1, 30, 1⟩ 3 1 := by decide

private theorem sixtyFiveShiftThreeUpperClock :
    TriplingSignedLanding ⟨282683, 33, 10⟩ ⟨17, 0, 22⟩ 33 12 := by decide

private theorem sixtyFiveShiftThreeHelperLowerClock :
    TriplingSignedLanding ⟨62, 27, 6⟩ ⟨17, 0, 22⟩ 27 16 := by decide

private theorem sixtyFiveShiftThreeHelperUpperClock :
    TriplingSignedLanding (TriplingSignedLift.mk 62 27 6).upper ⟨1, 10, 13⟩ 17 5 := by decide

private theorem sixtyFiveShiftThreeAdmissible {x : ℕ} (hx : 7 ≤ x) : (9 * x - 62) % 9 = 1 := by
  omega

private theorem sixtyFiveShiftThreeCap {w : ℕ} (hw : 3 ≤ w) :
    1048576 * (162 * (w + 3)) < 2 ^ 30 * w := by norm_num; omega

set_option maxRecDepth 24000 in
/-- At the shift by three, the upper arm and the protected `-62` helper
reach the same lift of `-17`, and the other arms reach negative-one phases. -/
theorem triplingLateClock65_shiftThreeTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hbits : 2 ^ 32 ∣ w + 3) (hbudget : 2 ^ 30 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 3) ↔ P (118098 * w + 71611) := by
  have hwlarge := Nat.le_of_dvd (by omega : 0 < w + 3) hbits
  have hw : 3 ≤ w := by norm_num at hwlarge; omega
  obtain ⟨t, ht⟩ := hbits
  have htpos : 0 < t := by norm_num at ht; omega
  let left : TriplingSignedLift := ⟨3, 33, 0⟩
  let right : TriplingSignedLift := ⟨282683, 33, 10⟩
  let helper : TriplingSignedLift := ⟨62, 27, 6⟩
  have hleftValue : left.value t = 2 * w + 3 := by
    change 2 ^ 33 * 3 ^ 0 * t - 3 = _
    rw [show 2 ^ 33 * 3 ^ 0 * t = 2 * (2 ^ 32 * t) by ring, ← ht]
    omega
  have hrightValue : right.value t = 118098 * w + 71611 := by
    change 2 ^ 33 * 3 ^ 10 * t - 282683 = _
    rw [show 2 ^ 33 * 3 ^ 10 * t = 118098 * (2 ^ 32 * t) by ring, ← ht]
    omega
  have hleft := triplingSignedLanding_replay sixtyFiveShiftThreeLowerClock htpos
  rw [hleftValue] at hleft
  have hleftLabel : P (2 * w + 3) ↔ P (3 ^ 31 * t - 1) :=
    (sixtyFiveSignedLabel hp hleft).trans (sixtyFiveSignedMinusOne hp 30 1 htpos)
  have hright := triplingSignedLanding_replay sixtyFiveShiftThreeUpperClock htpos
  rw [hrightValue] at hright
  have hhelperPos : 0 < helper.value t := Nat.sub_pos_of_lt
    ((by decide : 62 < helper.stride).trans_le (Nat.le_mul_of_pos_right _ htpos))
  have hhelperMod : helper.value t % 9 = 1 := by
    have hx : 7 ≤ (2 ^ 27 * 3 ^ 4) * t :=
      (by decide : 7 ≤ 2 ^ 27 * 3 ^ 4).trans (Nat.le_mul_of_pos_right _ htpos)
    change ((2 ^ 27 * 3 ^ 6) * t - 62) % 9 = 1
    rw [show (2 ^ 27 * 3 ^ 6) * t = 9 * ((2 ^ 27 * 3 ^ 4) * t) by ring]
    exact sixtyFiveShiftThreeAdmissible hx
  have hhelperBound : helper.value t ≤ 23 * (w + 3) := by
    calc
      _ ≤ (2 ^ 27 * 3 ^ 6) * t := Nat.sub_le _ _
      _ ≤ (23 * 2 ^ 32) * t := Nat.mul_le_mul_right t (by decide)
      _ = _ := by rw [ht]; ring
  have hbudgetW := hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hprice : 1048576 * (162 * (w + 3)) < W b :=
    (sixtyFiveShiftThreeCap hw).trans_le hbudgetW
  have hhelperPrice : W (helper.value t) < W b :=
    (hW.2.1 _).trans_lt
      ((Nat.mul_le_mul_left _ (hhelperBound.trans (Nat.mul_le_mul_right _ (by decide)))).trans_lt hprice)
  have hpaid := hbelow (helper.value t) hhelperPos hhelperMod hhelperPrice
  rw [← helper.upper_value] at hpaid
  have hhelperLeft := sixtyFiveSignedLabel hp
    (triplingSignedLanding_replay sixtyFiveShiftThreeHelperLowerClock htpos)
  have hhelperRight : P (helper.upper.value t) ↔ P (3 ^ 23 * t - 1) :=
    (sixtyFiveSignedLabel hp (triplingSignedLanding_replay
      sixtyFiveShiftThreeHelperUpperClock htpos)).trans
      (sixtyFiveSignedMinusOne hp 10 13 htpos)
  have hwindowPrice : 1048576 * (648 * 2 ^ (31 - 1) * t) < W b := by
    calc
      _ = 1048576 * (162 * (w + 3)) := by rw [ht]; ring
      _ < W b := hprice
  have hwindow := triplingNegativePhase_capWindow hp hW htpos
    (i := 23) (j := 31) (by decide) (Or.inr ⟨by decide, hwindowPrice⟩) hbelow
  exact hleftLabel.trans (hwindow.symm.trans (hhelperRight.symm.trans
    (hpaid.symm.trans (hhelperLeft.trans (sixtyFiveSignedLabel hp hright).symm))))

#print axioms triplingLateClock65_shiftTwoTail
#print axioms triplingLateClock65_shiftOneTail
#print axioms triplingLateClock65_shiftThreeTail

end CollatzConjecture
