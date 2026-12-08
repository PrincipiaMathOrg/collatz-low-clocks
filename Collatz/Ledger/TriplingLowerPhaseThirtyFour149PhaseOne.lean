import Collatz.Ledger.TriplingLowerPhaseThirtyFour149
import Collatz.Ledger.TriplingClockSixtyOneReturn
import Collatz.Ledger.TriplingOddNineBudget
import Collatz.Ledger.TriplingPositiveClockOffset

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 700

private theorem phaseOne149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A lift of the positive reference can join its odd cofactor with an exact
price for the ninefold comparison and the last phase edge. -/
theorem triplingAgreement_of_pricedPositiveHalvingTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b n z : ℕ} (hn : 6 ≤ n) (hz : Odd z) (hunit : z % 3 ≠ 0)
    (hnine : 2 ^ 33 * z ≤ b) (hprice : 1048576 * triplingPositiveSmallPhaseBase z (n - 3) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P z ↔ P (1 + 2 ^ n * z) := by
  let j := n - 2
  have hshift : j / 2 + 1 = n / 2 := by dsimp [j]; omega
  have he : j % 2 = n % 2 := by dsimp [j]; omega
  have hlay := triplingRationalBridgePhase hp (n := n) (E := 0) (i := j / 2) hz (by omega)
  rw [pow_zero, one_mul, ← he] at hlay
  have hstart := (triplingOddNine_of_unitWithBudget hp hW hz hunit hnine hbelow).symm
  have hwindow : P (9 * z) ↔ P (triplingMixedPhaseLabel z (j / 2) (j % 2)) := by
    by_cases h4 : j = 4
    · rw [h4]
      rfl
    have hlast : j - 1 = n - 3 := by dsimp [j]; omega
    exact triplingPositive_smallPhaseCapWindow hp hW.2.1 hz (a := 4) (by decide)
      (by dsimp [j] at h4 ⊢; omega) (by rwa [hlast]) hbelow
  exact hstart.trans (hwindow.trans hlay.symm)

/-- The surviving binary precision of the positive lift. At depth one the
known odd part itself supplies the positive reference. -/
def triplingLowerPhaseThirtyFour149PositivePrecision (h r : ℕ) : ℕ :=
  r - (if h = 1 then 1 else 5)

private def phaseOne149Witness (δ : ℕ) : TriplingLowerAffineForm := ⟨383805482, 3 ^ (112 - δ)⟩

private def phaseOne149Path (δ : ℕ) : List TriplingLowerAffineStep :=
  [⟨⟨1795032190, 2 ^ 26 * 3 ^ (97 - δ)⟩, true, 0, 26, false⟩,
   ⟨⟨2019411208, 2 ^ 23 * 3 ^ (99 - δ)⟩, false, 26, 23, false⟩]

private theorem phaseOne149PathChecked {δ : ℕ} (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (180 - δ)) (phaseOne149Witness δ) 23 0
      ⟨1151416451, 3 ^ (113 - δ)⟩ (phaseOne149Path δ) = true := by
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

private theorem phaseOne149TwoSteps {x y : ℕ} (hxy : 3 * x + 5 = 4 * y) :
    shortcutStep^[2] x = y - 1 := by
  have he : ¬ Even x := by rw [Nat.even_iff]; omega
  have hf : shortcutStep x = 2 * (y - 1) := by rw [shortcutStep, ite_eq_right he]; omega
  rw [iterate_succ_apply', iterate_one, hf]
  exact shortcutFork_halvings 1 _

private theorem phaseOne149FiveSteps {r z x : ℕ} (hr : 5 ≤ r) (hx : 9 * x + 9 = 1 + 2 ^ r * z) :
    shortcutStep^[5] x = 1 + 2 ^ (r - 5) * z := by
  have hc : (9 : ℤ) * (x : ℤ) + 9 = 1 + 2 ^ r * (z : ℤ) := by exact_mod_cast hx
  have hshape : (3 : ℤ) ^ 2 * (x : ℤ) = -8 + 2 ^ (5 + 0 : ℕ) * ((2 ^ (r - 5) * z : ℕ) : ℤ) := by
    rw [show (3 : ℤ) ^ 2 = 9 by decide, Nat.add_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
    omega
  simpa only [pow_zero, one_mul] using
    (triplingRationalReplay_scaled (m := 2) (k := 0) (g := 5) (E := 0) (A := 1) (a := -8)
      (by decide) hshape (by decide) (by decide))

private theorem phaseOne149KnownLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w r z : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 1 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ h * w = 1 + 2 ^ r * z) (hr : (if h = 1 then 1 else 5) ≤ r)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔
      P (1 + 2 ^ triplingLowerPhaseThirtyFour149PositivePrecision h r * z) := by
  by_cases hzero : h = 1
  · unfold triplingLowerPhaseThirtyFour149PositivePrecision
    rw [ite_eq_left hzero] at hr ⊢
    rw [hzero, pow_one] at hshape hR
    have he : ¬ Even w := by
      rw [Nat.even_iff, Nat.odd_iff.mp hw]
      decide
    have hpow : (2 : ℕ) ^ r = 2 * 2 ^ (r - 1) := calc
      _ = 2 ^ 1 * 2 ^ (r - 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega : 1 ≤ r)]
      _ = _ := by rw [pow_one]
    have hstep : shortcutStep w = 1 + 2 ^ (r - 1) * z := by
      rw [shortcutStep, ite_eq_right he, hshape, hpow, mul_assoc]
      omega
    rw [hR]
    exact (phaseOne149Label hp (shortcutFork_halvings 1 w)).trans (phaseOne149Label hp (k := 1) hstep)
  have htwo : 2 ≤ h := by omega
  unfold triplingLowerPhaseThirtyFour149PositivePrecision
  rw [ite_eq_right hzero] at hr ⊢
  let U := (phaseOne149Witness δ).value t
  have hknown : P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P U :=
    triplingLowerAffinePath_labels hp hW (phaseOne149PathChecked hδ) ht hbudget hbelow
  have hU : 3 * U + 5 = triplingLowerPhaseThirtyFour149Neighbor δ t := by
    dsimp [U, phaseOne149Witness, TriplingLowerAffineForm.value, triplingLowerPhaseThirtyFour149Neighbor]
    rw [show 113 - δ = (112 - δ) + 1 by omega, pow_succ]
    ring
  have hpow₂ : (2 : ℕ) ^ h = 4 * 2 ^ (h - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le htwo]
  have hpow₃ : (3 : ℕ) ^ h = 9 * 3 ^ (h - 2) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le htwo]
  have htwoSteps := phaseOne149TwoSteps (x := U) (y := 2 ^ (h - 2) * w) (by
    rw [hU, hR, hpow₂, mul_assoc])
  have hnegative := adaptive_odd_shift (h - 2) w hw.pos
  have hfiveSteps := phaseOne149FiveSteps (x := 3 ^ (h - 2) * w - 1) hr (by
    have hpos : 1 ≤ 3 ^ (h - 2) * w := Nat.succ_le_of_lt (by have := hw.pos; positivity)
    calc
      _ = 9 * ((3 ^ (h - 2) * w - 1) + 1) := by ring
      _ = 3 ^ h * w := by rw [Nat.sub_add_cancel hpos, hpow₃]; ring
      _ = _ := hshape)
  exact hknown.trans ((phaseOne149Label hp htwoSteps).trans
    ((phaseOne149Label hp hnegative).trans (phaseOne149Label hp hfiveSteps)))

private theorem phaseOne149SourceLift {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {δ t h w r z : ℕ} (hw : 0 < w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ h * w = 1 + 2 ^ r * z) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P z := by
  rw [hR]
  refine (phaseOne149Label hp (adaptive_odd_shift h w hw)).trans ?_
  rw [hshape, Nat.add_comm 1, Nat.add_sub_cancel]
  exact phaseOne149Label hp (shortcutFork_halvings r z)

/-- An arbitrary funded positive window closes the phase-one attachment. No
price assumption on half of the neighboring checkpoint is required. -/
theorem triplingLowerPhaseThirtyFour149_phaseOneOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w r z : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 1 ≤ h) (hw : Odd w) (hz : Odd z)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ h * w = 1 + 2 ^ r * z) (hr : 6 ≤ triplingLowerPhaseThirtyFour149PositivePrecision h r)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hnine : 2 ^ 33 * z ≤ b)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase z (triplingLowerPhaseThirtyFour149PositivePrecision h r - 3) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  have hmod : (1 + 2 ^ r * z) % 3 = 0 := by
    rw [← hshape]
    exact Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 3 hh : 3 ^ 1 ∣ 3 ^ h).trans (dvd_mul_right _ _))
  have hunit : z % 3 ≠ 0 := by
    intro he
    have hzmul : (2 ^ r * z) % 3 = 0 := by rw [Nat.mul_mod, he, mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, hzmul] at hmod
    exact (by decide : ((1 : ℕ) % 3 + 0) % 3 ≠ 0) hmod
  have hclock : (if h = 1 then 1 else 5) ≤ r := by
    unfold triplingLowerPhaseThirtyFour149PositivePrecision at hr
    omega
  have hknown := phaseOne149KnownLift hp hW hδ ht hh hw hR hshape hclock hbudget hbelow
  exact (phaseOne149SourceLift hp hw.pos hR hshape).trans
    ((triplingAgreement_of_pricedPositiveHalvingTail hp hW hr hz hunit hnine hprice hbelow).trans hknown.symm)

private theorem phaseOne149OddFourfold {z : ℕ} (hz : Odd z) :
    shortcutStep^[3] (1 + 4 * z) = shortcutStep z := by
  have ht : shortcutStep^[2] (1 + 4 * z) = 1 + 3 * z := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow,
      show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
  have hodd : ¬ Even z := by rw [Nat.even_iff, Nat.odd_iff.mp hz]; decide
  have heven : Even (1 + 3 * z) := by
    rw [Nat.even_iff]
    have hm := Nat.odd_iff.mp hz
    omega
  rw [show (3 : ℕ) = 2 + 1 by decide, iterate_succ_apply', ht]
  simp only [shortcutStep, heven, hodd, ite_eq_left, ite_false]
  rw [Nat.add_comm 1]

/-- Exactly seven terminal halvings yield a free merger for every odd
terminal cofactor, independently of the depth of the neighboring checkpoint. -/
theorem triplingLowerPhaseThirtyFour149_freeAtSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w z : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w) (hz : Odd z)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ h * w = 1 + 2 ^ 7 * z) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  have hnot : h ≠ 1 := by omega
  have hknown := phaseOne149KnownLift hp hW hδ ht (by omega : 1 ≤ h) hw hR hshape
    (by rw [ite_eq_right hnot]; decide) hbudget hbelow
  have hprecision : triplingLowerPhaseThirtyFour149PositivePrecision h 7 = 2 := by
    simp [triplingLowerPhaseThirtyFour149PositivePrecision, hnot]
  rw [hprecision] at hknown
  have hfree : P z ↔ P (1 + 2 ^ 2 * z) :=
    (hp z).trans (phaseOne149Label hp (phaseOne149OddFourfold hz)).symm
  exact (phaseOne149SourceLift hp hw.pos hR hshape).trans (hfree.trans hknown.symm)

/-- Sufficient terminal binary depth for the affordable positive window. -/
def triplingLowerPhaseThirtyFour149PhaseOneThreshold (h : ℕ) : ℕ :=
  4 * h + (if h = 1 then 98 else 84)

private theorem phaseOne149Cost_le {h r w z price : ℕ} (hs : 3 ^ h * w = 1 + 2 ^ r * z)
    (hcoeff : price * 3 ^ h ≤ 2 ^ (r + h)) : price * z ≤ 2 ^ h * w := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ r)
  have hz : 2 ^ r * z ≤ 3 ^ h * w := by rw [hs]; exact Nat.le_add_left _ _
  calc
    _ = price * (2 ^ r * z) := by ring
    _ ≤ price * (3 ^ h * w) := Nat.mul_le_mul_left _ hz
    _ = (price * 3 ^ h) * w := by ring
    _ ≤ 2 ^ (r + h) * w := Nat.mul_le_mul_right _ hcoeff
    _ = _ := by rw [pow_add]; ring

private theorem phaseOne149BasePrice {z p : ℕ} (hz : 0 < z) {j : ℕ} (hj : p = j / 2 - 1) :
    1048576 * triplingPositiveSmallPhaseBase z j < (2 ^ 25 * 3 ^ p) * z := by
  have hcoeff : (if j % 2 = 0 then 12 else 24) ≤ 24 := by split_ifs <;> decide
  have hv : 0 < 3 ^ p * z := by positivity
  calc
    _ ≤ 1048576 * (1 + 24 * (3 ^ p * z)) := by
      unfold triplingPositiveSmallPhaseBase
      rw [← hj]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoeff) _)
    _ ≤ 1048576 * (25 * (3 ^ p * z)) := by
      apply Nat.mul_le_mul_left
      omega
    _ = (1048576 * 25) * (3 ^ p * z) := by ring
    _ < 2 ^ 25 * (3 ^ p * z) := Nat.mul_lt_mul_of_pos_right (by decide) hv
    _ = _ := by ring

private theorem phaseOne149SufficientPrices {h r w z : ℕ} (hz : 0 < z)
    (hshape : 3 ^ h * w = 1 + 2 ^ r * z) (hr : triplingLowerPhaseThirtyFour149PhaseOneThreshold h ≤ r) :
    2 ^ 33 * z ≤ 2 ^ h * w ∧
      1048576 * triplingPositiveSmallPhaseBase z (triplingLowerPhaseThirtyFour149PositivePrecision h r - 3) < 2 ^ h * w := by
  let p := (triplingLowerPhaseThirtyFour149PositivePrecision h r - 3) / 2 - 1
  let C := if h = 1 then 98 else 84
  let m := if h = 1 then 46 else 37
  let k := r - (4 * h + C)
  have hr' : r = 4 * h + C + k := (Nat.add_sub_of_le hr).symm
  have hC : 84 ≤ C := by dsimp [C]; split_ifs <;> decide
  have hpow (n : ℕ) : (3 : ℕ) ^ n ≤ 2 ^ (2 * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hnine : (2 : ℕ) ^ 33 * 3 ^ h ≤ 2 ^ (r + h) := calc
    _ ≤ 2 ^ 33 * 2 ^ (2 * h) := Nat.mul_le_mul_left _ (hpow h)
    _ = 2 ^ (33 + 2 * h) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hexp : p + h = 3 * h + m + k / 2 := by
    by_cases hh : h = 1 <;>
      simp [p, triplingLowerPhaseThirtyFour149PositivePrecision, C, m, hh] at hr' ⊢ <;> omega
  have hcost : (2 : ℕ) ^ 25 * 3 ^ m ≤ 2 ^ C := by
    by_cases hh : h = 1 <;> simp [C, m, hh]
  have hslack : (3 : ℕ) ^ (k / 2) ≤ 2 ^ k :=
    (hpow (k / 2)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hphase : (2 ^ 25 * 3 ^ p) * 3 ^ h ≤ 2 ^ (r + h) := calc
    _ = 27 ^ h * ((2 ^ 25 * 3 ^ m) * 3 ^ (k / 2)) := by
      rw [mul_assoc, ← pow_add, hexp, pow_add, pow_add, pow_mul, show (3 : ℕ) ^ 3 = 27 by decide]
      ring
    _ ≤ 32 ^ h * (2 ^ C * 2 ^ k) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.mul_le_mul hcost hslack)
    _ = _ := by rw [show r + h = 5 * h + C + k by omega, pow_add, pow_add, pow_mul]; ring
  exact ⟨phaseOne149Cost_le hshape hnine,
    (phaseOne149BasePrice hz (rfl : p = _)).trans_le (phaseOne149Cost_le hshape hphase)⟩

/-- Every sufficiently long phase-one terminal run is covered at the same
rank, for arbitrary neighboring binary depth. -/
theorem triplingLowerPhaseThirtyFour149_longPhaseOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w r z : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 1 ≤ h) (hw : Odd w) (hz : Odd z)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ h * w = 1 + 2 ^ r * z) (hr : triplingLowerPhaseThirtyFour149PhaseOneThreshold h ≤ r)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hbudget' : 2 ^ h * w ≤ b := calc
    _ = triplingLowerPhaseThirtyFour149Neighbor δ t := hR.symm
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
    _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  have hprecision : 6 ≤ triplingLowerPhaseThirtyFour149PositivePrecision h r := by
    by_cases he : h = 1 <;>
      simp [triplingLowerPhaseThirtyFour149PositivePrecision,
        triplingLowerPhaseThirtyFour149PhaseOneThreshold, he] at hr ⊢ <;> omega
  obtain ⟨hnine, hprice⟩ := phaseOne149SufficientPrices hz.pos hshape hr
  exact triplingLowerPhaseThirtyFour149_phaseOneOfPrices hp hW hδ ht hh hw hz hR hshape hprecision
    hbudget (hnine.trans hbudget')
    (hprice.trans_le (hbudget'.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))) hbelow

/-- The long terminal-halving guard in the neighboring checkpoint. -/
def TriplingLowerPhaseThirtyFour149LongPhaseOneGuard (δ t : ℕ) : Prop :=
  ∃ h w r z : ℕ, 1 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧ Odd w ∧
    3 ^ h * w = 1 + 2 ^ r * z ∧ Odd z ∧ triplingLowerPhaseThirtyFour149PhaseOneThreshold h ≤ r

/-- The phase-one return at width 149 in raw base coordinates. -/
def TriplingLowerPhaseThirtyFour149LongPhaseOneCovered (b : ℕ) : Prop :=
  ∃ d D δ u t : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ TriplingLowerPhaseThirtyFour149LongPhaseOneGuard δ t

theorem triplingAgreement_of_lowerPhaseThirtyFour149LongPhaseOneCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149LongPhaseOneCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, hδ, hM, hd, rfl, hu, ht, hguard⟩ := hc
  obtain ⟨h, w, r, z, hh, hR, hw, hshape, hz, hr⟩ := hguard
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun hbudget => triplingLowerPhaseThirtyFour149_longPhaseOne hp hW hδ ht.pos hh hw hz
      hR hshape hr hbudget hbelow) hbelow

/-- The raw phase-34 width-149 slice with seven terminal halvings. -/
def TriplingLowerPhaseThirtyFour149FreeAtSevenCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w z : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ 3 ^ h * w = 1 + 2 ^ 7 * z ∧ Odd z

theorem triplingAgreement_of_lowerPhaseThirtyFour149FreeAtSevenCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149FreeAtSevenCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, z, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hshape, hz⟩ := hc
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun hbudget => triplingLowerPhaseThirtyFour149_freeAtSeven hp hW hδ ht.pos hh hw hz
      hR hshape hbudget hbelow) hbelow

#print axioms triplingAgreement_of_pricedPositiveHalvingTail
#print axioms triplingLowerPhaseThirtyFour149_phaseOneOfPrices
#print axioms triplingLowerPhaseThirtyFour149_longPhaseOne
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149LongPhaseOneCovered
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149FreeAtSevenCovered

end CollatzConjecture
