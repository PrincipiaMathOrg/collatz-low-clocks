import Collatz.Ledger.TriplingClockFiftyNineReturn
import Collatz.Ledger.TriplingClockPositiveShallowBand

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

private theorem clock54Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k u v : ℕ} (h : shortcutStep^[k] u = v) : P u ↔ P v := by
  subst v
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock54PositiveWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t j : ℕ} (ht : Odd t) (hunit : t % 3 ≠ 0) (hj : 4 ≤ j) (hraw : 2 ^ 33 * t ≤ b)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase t (j - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P t ↔ P (triplingMixedPhaseLabel t (j / 2) (j % 2)) := by
  have hnine := (triplingOddNine_of_unitWithBudget hp hW ht hunit hraw hbelow).symm
  by_cases he : j = 4
  · subst j
    exact hnine
  · exact hnine.trans (triplingPositive_smallPhaseCapWindow hp hW.2.1 ht
      (a := 4) (by decide) (by omega) hprice hbelow)

/-- For an even-unit input with two initial halvings, the positive reference
enters the small phase window within the budget of its odd part. -/
theorem triplingAgreement_of_evenPositiveGap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b z : ℕ} (hzpos : 0 < z) (hunit : z % 3 ≠ 0) (hfour : 4 ∣ z) (hraw : 2 ^ 33 * z ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P z ↔ P (9 * z + 1) := by
  obtain ⟨n, t, hzt, ht⟩ := adaptive_exists_odd_part z hzpos
  have hn : 2 ≤ n := by
    by_contra! hs
    exact (adaptive_not_dvd_of_short hs ht) (by rwa [← hzt])
  have htunit : t % 3 ≠ 0 := by
    intro he
    apply hunit
    rw [hzt, Nat.mul_mod, he, mul_zero, Nat.zero_mod]
  have htle : t ≤ z := by rw [hzt]; exact Nat.le_mul_of_pos_left _ (by positivity)
  let k := (n + 1) / 2 - 1
  have hk : 2 * k ≤ n := by dsimp [k]; omega
  have hscale : 3 ^ k * t ≤ z := by
    rw [hzt]
    apply Nat.mul_le_mul_right
    calc
      3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
  have hbase : triplingPositiveSmallPhaseBase t (n + 2 - 1) ≤ 25 * z := by
    change 1 + (if (n + 2 - 1) % 2 = 0 then 12 else 24) *
      (3 ^ k * t) ≤ 25 * z
    split_ifs <;> omega
  have hcost : 1048576 * triplingPositiveSmallPhaseBase t (n + 2 - 1) < W b := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hbase)
    exact (show 1048576 * (25 * z) < 2 ^ 33 * z by norm_num; omega).trans_le
      (hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hphase := clock54PositiveWindow hp hW ht htunit (j := n + 2) (by omega)
    ((Nat.mul_le_mul_left _ htle).trans hraw) hcost hbelow
  rw [show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 2) % 2 = n % 2 by omega] at hphase
  have hu := triplingRationalBridgePhase hp (n := n) (E := 2) (i := n / 2 + 1) ht (by omega)
  have hleft := clock54Label hp (shortcutFork_halvings n t)
  rw [← hzt] at hleft
  have hr : 9 * z + 1 = 1 + 2 ^ n * (3 ^ 2 * t) := by rw [hzt]; ring
  rw [hr]
  exact hleft.trans (hphase.trans hu.symm)

private theorem clock54OddChecked :
    earlySignedCheck ⟨2 ^ 33 * 1709, 2 ^ 33 * 13122⟩ ⟨138430, 1062882⟩ 0 (18, 0)
      ⟨15383, 118098⟩ [⟨49778388, 19, 0, 4, false, 0, 18, true⟩] = true := by decide

private theorem clock54OneChecked :
    earlySignedCheck ⟨2 ^ 33 * 1219, 2 ^ 33 * 1458⟩ ⟨32914, 39366⟩ 0 (16, 0)
      ⟨10972, 13122⟩ [⟨79889733, 17, 0, 4, false, 0, 16, true⟩] = true := by decide

private theorem clock54TwoChecked :
    earlySignedCheck ⟨2 ^ 33 * 245, 2 ^ 33 * 1458⟩ ⟨6616, 39366⟩ 0 (12, 0)
      ⟨6617, 39366⟩ [⟨1003617, 13, 0, 3, false, 0, 12, true⟩] = true := by decide

private theorem clock54OddGap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (hres : t % 13122 = 1709) (hraw : 2 ^ 33 * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P (9 * t + 2) := by
  let k := t / 13122
  have ht : t = 1709 + 13122 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have ho : Odd t := Nat.odd_iff.mpr (by dsimp [k] at ht; omega)
  have hcost : (⟨2 ^ 33 * 1709, 2 ^ 33 * 13122⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 33 * 1709 + (2 ^ 33 * 13122) * k ≤ b
    rw [mul_assoc, ← mul_add, ← ht]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW clock54OddChecked k hcost hbelow
  change P (15383 + 118098 * k) ↔ P (138430 + 1062882 * k) at hcore
  have hc : P (9 * t + 2) ↔ P (1 + 3 ^ 4 * t) := by
    convert hcore using 2 <;> rw [ht] <;> ring
  have hprice : 1048576 * triplingPositiveSmallPhaseBase t (6 - 1) < W b := by
    rw [show triplingPositiveSmallPhaseBase t (6 - 1) = 1 + 72 * t by
      norm_num [triplingPositiveSmallPhaseBase]; ring]
    exact (show 1048576 * (1 + 72 * t) < 2 ^ 33 * t by have := ho.pos; norm_num; omega).trans_le
      (hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hwin := clock54PositiveWindow hp hW ho (j := 6) (by dsimp [k] at ht; omega) (by decide)
    hraw hprice hbelow
  have hl := triplingRationalBridgePhase hp (n := 0) (E := 4) (i := 3) ho (by decide)
  have htarget : P t ↔ P (1 + 3 ^ 4 * t) :=
    hwin.trans (by simpa only [pow_zero, one_mul, Nat.zero_mod] using hl.symm)
  exact htarget.trans hc.symm

private theorem clock54OneGap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (hres : t % 1458 = 1219) (hraw : 2 ^ 33 * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P (1 + 9 * t) := by
  let k := t / 1458
  have ht : t = 1219 + 1458 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have ho : Odd t := Nat.odd_iff.mpr (by dsimp [k] at ht; omega)
  have hcost : (⟨2 ^ 33 * 1219, 2 ^ 33 * 1458⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 33 * 1219 + (2 ^ 33 * 1458) * k ≤ b
    rw [mul_assoc, ← mul_add, ← ht]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW clock54OneChecked k hcost hbelow
  change P (10972 + 13122 * k) ↔ P (32914 + 39366 * k) at hcore
  have hc : P (1 + 9 * t) ↔ P (1 + 27 * t) := by
    convert hcore using 2 <;> rw [ht] <;> ring
  have hnine := (triplingOddNine_of_unitWithBudget hp hW ho (by dsimp [k] at ht; omega) hraw hbelow).symm
  have hl := triplingRationalBridgePhase hp (n := 0) (E := 3) (i := 2) ho (by decide)
  have hpos : P (1 + 27 * t) ↔ P (9 * t) := by simpa [triplingMixedPhaseLabel] using hl
  exact hnine.trans (hpos.symm.trans hc.symm)

private theorem clock54TwoGap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (hres : t % 1458 = 245) (hraw : 2 ^ 33 * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P (2 + 27 * t) := by
  let k := t / 1458
  have ht : t = 245 + 1458 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have ho : Odd t := Nat.odd_iff.mpr (by dsimp [k] at ht; omega)
  have hcost : (⟨2 ^ 33 * 245, 2 ^ 33 * 1458⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 33 * 245 + (2 ^ 33 * 1458) * k ≤ b
    rw [mul_assoc, ← mul_add, ← ht]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW clock54TwoChecked k hcost hbelow
  change P (6617 + 39366 * k) ↔ P (6616 + 39366 * k) at hcore
  have hc : P (2 + 27 * t) ↔ P (1 + 27 * t) := by
    convert hcore using 2 <;> rw [ht] <;> ring
  have hnine := (triplingOddNine_of_unitWithBudget hp hW ho (by dsimp [k] at ht; omega) hraw hbelow).symm
  have hl := triplingRationalBridgePhase hp (n := 0) (E := 3) (i := 2) ho (by decide)
  have hpos : P (1 + 27 * t) ↔ P (9 * t) := by simpa [triplingMixedPhaseLabel] using hl
  exact hnine.trans (hpos.symm.trans hc.symm)

private theorem clock54HalfResidue {q t : ℕ} (hres : q % 729 = 251) (hfour : q % 4 = 2)
    (hq : q = 2 * t) : t % 1458 = 1219 := by
  let j := q / 729
  have hj : q = 251 + 729 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hjmod : j % 4 = 3 := by omega
  have hj' : j = 3 + 4 * (j / 4) := by rw [← hjmod]; exact (Nat.mod_add_div _ _).symm
  rw [hj'] at hj
  have ht : t = 1219 + 1458 * (j / 4) := by omega
  rw [ht, Nat.add_mul_mod_self_left]

private theorem clock54QuarterResidue {q t : ℕ} (hres : q % 729 = 251) (height : q % 8 = 4)
    (hq : q = 4 * t) : t % 1458 = 245 := by
  let j := q / 729
  have hj : q = 251 + 729 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hjmod : j % 8 = 1 := by omega
  have hj' : j = 1 + 8 * (j / 8) := by rw [← hjmod]; exact (Nat.mod_add_div _ _).symm
  rw [hj'] at hj
  have ht : t = 245 + 1458 * (j / 8) := by omega
  rw [ht, Nat.add_mul_mod_self_left]

private theorem clock54EvenStep (t : ℕ) : shortcutStep (9 * (2 * t) + 2) = 1 + 9 * t := by
  rw [show 9 * (2 * t) + 2 = 2 ^ 1 * (1 + 9 * t) by ring]
  exact shortcutFork_halvings 1 (1 + 9 * t)

private theorem clock54QuarterSteps (t : ℕ) : shortcutStep^[2] (9 * (4 * t) + 2) = 2 + 27 * t := by
  rw [show 4 * t = 2 * (2 * t) by ring, iterate_succ_apply', iterate_one, clock54EvenStep]
  have ho : ¬ Even (1 + 9 * (2 * t)) := by rw [Nat.even_iff]; omega
  rw [shortcutStep, ite_eq_right ho]
  omega

private theorem clock54FourDivides {q z : ℕ} (hq : q = 2 * z)
    (hlo : q % 4 ≠ 2) (hmid : q % 8 ≠ 4) : 4 ∣ z := by
  have he : q % 2 = 0 := by rw [hq]; omega
  have h8 : q % 8 = 0 := by omega
  obtain ⟨k, hk⟩ : 8 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr h8
  exact ⟨k, by omega⟩

private theorem clock54LargeEvenFacts {q z : ℕ} (hq : q = 2 * z) (hres : q % 729 = 251)
    (hlo : q % 4 ≠ 2) (hmid : q % 8 ≠ 4) : 0 < z ∧ z % 3 ≠ 0 ∧ 4 ∣ z := by
  have hpos : 0 < z := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [hq, he, mul_zero] at hres
    contradiction
  have hres3 : q % 3 = 2 := by rw [← Nat.mod_mod_of_dvd q (by decide : 3 ∣ 729), hres]
  have hunit : z % 3 ≠ 0 := by
    intro he
    rw [hq, Nat.mul_mod, he, mul_zero, Nat.zero_mod] at hres3
    contradiction
  exact ⟨hpos, hunit, clock54FourDivides hq hlo hmid⟩

/-- The shallow positive window supplies a common endpoint for all three low
binary widths. The unrestricted high widths use the same phase window directly. -/
theorem triplingClock54_gap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b q : ℕ} (hres : q % 6561 = 1709) (hraw : 2 ^ 33 * q ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P q ↔ P (9 * q + 2) := by
  by_cases ho : Odd q
  · have h2 := Nat.odd_iff.mp ho
    exact clock54OddGap hp hW (by omega) hraw hbelow
  have he := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
  have hres9 : q % 729 = 251 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 729 ∣ 6561), hres]
  clear hres
  by_cases hlow : q % 4 = 2
  · obtain ⟨t, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr he
    have htres := clock54HalfResidue hres9 hlow rfl
    have htle : t ≤ 2 * t := by omega
    have htprice : 2 ^ 33 * t ≤ b := (Nat.mul_le_mul_left _ htle).trans hraw
    have hleft : P (2 * t) ↔ P t := clock54Label hp (shortcutFork_halvings 1 t)
    have hright : P (9 * (2 * t) + 2) ↔ P (1 + 9 * t) :=
      clock54Label hp (k := 1) (by simpa only [iterate_one] using clock54EvenStep t)
    exact hleft.trans ((clock54OneGap hp hW htres htprice hbelow).trans hright.symm)
  by_cases hmid : q % 8 = 4
  · obtain ⟨t, rfl⟩ : 4 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have htres := clock54QuarterResidue hres9 hmid rfl
    have htle : t ≤ 4 * t := by omega
    have htprice : 2 ^ 33 * t ≤ b := (Nat.mul_le_mul_left _ htle).trans hraw
    have hleft : P (4 * t) ↔ P t := clock54Label hp (shortcutFork_halvings 2 t)
    exact hleft.trans ((clock54TwoGap hp hW htres htprice hbelow).trans (clock54Label hp (clock54QuarterSteps t)).symm)
  · obtain ⟨z, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr he
    have hleft : P (2 * z) ↔ P z := clock54Label hp (shortcutFork_halvings 1 z)
    have hright : P (9 * (2 * z) + 2) ↔ P (9 * z + 1) :=
      clock54Label hp (k := 1) (by simpa only [iterate_one, Nat.add_comm 1] using clock54EvenStep z)
    obtain ⟨hzpos, hzunit, hfour⟩ := clock54LargeEvenFacts rfl hres9 hlow hmid
    have hzle : z ≤ 2 * z := by omega
    have hzprice : 2 ^ 33 * z ≤ b := (Nat.mul_le_mul_left _ hzle).trans hraw
    exact hleft.trans ((triplingAgreement_of_evenPositiveGap hp hW hzpos hzunit hfour hzprice hbelow).trans hright.symm)

#print axioms triplingAgreement_of_evenPositiveGap
#print axioms triplingClock54_gap

end CollatzConjecture
