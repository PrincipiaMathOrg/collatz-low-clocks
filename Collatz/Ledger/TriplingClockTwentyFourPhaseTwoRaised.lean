import Collatz.Ledger.TriplingClockTwentyFourLowReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private structure RawAffineComparison where
  helper : EarlySignedAffine
  reverse : Bool
  leftClock : ℕ
  rightClock : ℕ

private def RawAffineComparison.upper (step : RawAffineComparison) : EarlySignedAffine :=
  ⟨9 * step.helper.seed - 1, 9 * step.helper.stride⟩

private def RawAffineComparison.entry (step : RawAffineComparison) : EarlySignedAffine :=
  if step.reverse then step.upper else step.helper

private def RawAffineComparison.exit (step : RawAffineComparison) : EarlySignedAffine :=
  if step.reverse then step.helper else step.upper

private def RawAffineComparison.Payable (step : RawAffineComparison) (budget : EarlySignedAffine) : Prop :=
  let c := step.helper
  0 < c.seed ∧ c.seed % 9 = 1 ∧ 9 ∣ c.stride ∧ c.seed < budget.seed ∧ c.stride ≤ budget.stride

private instance (step : RawAffineComparison) (budget : EarlySignedAffine) :
    Decidable (step.Payable budget) := by
  unfold RawAffineComparison.Payable
  infer_instance

private theorem rawAffineComparison_sound {P : ℕ → Prop} {W : ℕ → ℕ} {b j : ℕ}
    (hW : TriplingRaisedWeightCompatible W) (hcap : 1048576 * b ≤ W b)
    {step : RawAffineComparison} {budget : EarlySignedAffine} (hpaid : step.Payable budget)
    (hbudget : budget.value j ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (step.entry.value j) ↔ P (step.exit.value j) := by
  let c := step.helper
  obtain ⟨hpos, hmod, hstride, hseed, hbound⟩ := hpaid
  have hc : 0 < c.value j := Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)
  have hc9 : c.value j % 9 = 1 := by
    obtain ⟨t, ht⟩ := hstride
    change c.stride = 9 * t at ht
    change c.seed % 9 = 1 at hmod
    rw [EarlySignedAffine.value, ht, mul_assoc, Nat.add_mul_mod_self_left, hmod]
  have hlt : c.value j < budget.value j := by
    exact Nat.add_lt_add_of_lt_of_le hseed (Nat.mul_le_mul_right j hbound)
  have hp : W (c.value j) < W b := (hW.2.1 _).trans_lt
    ((Nat.mul_lt_mul_of_pos_left (hlt.trans_le hbudget) (by decide)).trans_le hcap)
  have h := hbelow _ hc hc9 hp
  have hupper : step.upper.value j = 9 * c.value j - 1 := by
    change 9 * c.seed - 1 + (9 * c.stride) * j = 9 * (c.seed + c.stride * j) - 1
    change 0 < c.seed at hpos
    rw [Nat.mul_add, mul_assoc]
    omega
  rw [← hupper] at h
  cases hr : step.reverse
  · simpa only [RawAffineComparison.entry, RawAffineComparison.exit, hr, Bool.false_eq_true, ite_false, c] using h
  · simpa only [RawAffineComparison.entry, RawAffineComparison.exit, hr, ite_true, c] using h.symm

private def rawAffineComparisonCheck (budget target : EarlySignedAffine) (finish : ℕ × ℕ) :
    EarlySignedAffine → List RawAffineComparison → Bool
  | start, [] => earlySignedCheck budget target 0 finish start []
  | start, step :: rest =>
      (earlySignedCheck budget step.entry 0 (step.leftClock, step.rightClock) start [] &&
        decide (step.Payable budget)) && rawAffineComparisonCheck budget target finish step.exit rest

private theorem rawAffineComparisonCheck_sound {P : ℕ → Prop} {W : ℕ → ℕ} {b j : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (hcap : 1048576 * b ≤ W b) {budget target start : EarlySignedAffine} {finish : ℕ × ℕ}
    {rows : List RawAffineComparison} (h : rawAffineComparisonCheck budget target finish start rows = true)
    (hbudget : budget.value j ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (start.value j) ↔ P (target.value j) := by
  induction rows generalizing start with
  | nil => exact earlySignedCheck_sound hp hW h j hbudget hbelow
  | cons step rest ih =>
    change ((_ && _) && _) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hjoin, hpaid⟩, hrest⟩ := h
    exact (earlySignedCheck_sound hp hW hjoin j hbudget hbelow).trans
      ((rawAffineComparison_sound hW hcap (of_decide_eq_true hpaid) hbudget hbelow).trans (ih hrest))

private theorem clock24PhaseTwoRaisedChecked :
    rawAffineComparisonCheck ⟨1679618 * 17, 1679618 * 162⟩ ⟨177147 * 17 + 2, 177147 * 162⟩
      (8, 0) ⟨17, 162⟩
      [⟨⟨136, 1296⟩, false, 0, 3⟩,
       ⟨⟨2899, 27648⟩, true, 0, 6⟩,
       ⟨⟨185662, 1769472⟩, true, 8, 14⟩,
       ⟨⟨15472, 147456⟩, true, 2, 0⟩,
       ⟨⟨23221, 221184⟩, false, 6, 5⟩,
       ⟨⟨34822, 331776⟩, false, 12, 11⟩,
       ⟨⟨52228, 497664⟩, false, 8, 7⟩,
       ⟨⟨208900, 1990656⟩, false, 9, 11⟩,
       ⟨⟨835588, 7962624⟩, false, 9, 11⟩,
       ⟨⟨3342340, 31850496⟩, false, 9, 11⟩,
       ⟨⟨15040522, 143327232⟩, false, 9, 8⟩,
       ⟨⟨28553491, 272097792⟩, false, 7, 0⟩] = true := by decide

private theorem clock24RaisedLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- At a full-cap target the twelve comparisons for phase two at clock 24
are all strictly funded, regardless of which charges the helpers meet. -/
theorem triplingAgreement_of_clockTwentyFourPhaseTwoFullBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hshape : 3 ^ 2 * b = 1 + 2 ^ 24 * v) (hv : Odd v) (hadm : b % 9 = 1)
    (hcap : 1048576 * b ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  have hb : 0 < b := by norm_num at hshape; omega
  have hadm' : (2 ^ (0 : ℕ) * b) % 9 = 1 := by simpa only [pow_zero, one_mul] using hadm
  have hres : v % 162 = 17 :=
    triplingUpperCofactorResidue_of_admissibleBase (d := 0) hshape hadm' hv
      (by decide) (by decide) (by decide)
  let j := v / 162
  have hvj : v = 17 + 162 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hbudget : 1679618 * v ≤ b := by norm_num at hshape; omega
  have hs : (⟨1679618 * 17, 1679618 * 162⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hvj]
    exact hbudget
  have hterm := rawAffineComparisonCheck_sound hp hW hcap clock24PhaseTwoRaisedChecked hs hbelow
  change P (17 + 162 * j) ↔ P (177147 * 17 + 2 + (177147 * 162) * j) at hterm
  have hterm' : P v ↔ P (2 + 3 ^ 11 * v) := by rw [hvj]; convert hterm using 2 <;> ring
  have hl := clock24RaisedLabel hp (triplingClockTwentyFourLowLanding (by decide) (by decide) hshape)
  have hu : P (9 * b - 1) ↔ P v := by
    simpa only [pow_zero, one_mul] using
      triplingUpperHalving_upperLabel hp (h := 0) (d := 2) hb (by decide : 2 ≤ 24) (Or.inl rfl) hshape
  exact hl.trans (hterm'.symm.trans hu.symm)

def TriplingClockTwentyFourProtectedHelperResidue (b : ℕ) : Prop :=
  b % 81 = 37 ∨ b % 81 = 46 ∨ b % 243 = 82

instance (b : ℕ) : Decidable (TriplingClockTwentyFourProtectedHelperResidue b) := by
  unfold TriplingClockTwentyFourProtectedHelperResidue
  infer_instance

def TriplingClockTwentyFourPhaseTwoCharge (b : ℕ) : Prop :=
  b % 9 = 1 ∧ (9 * b - 1) % 33554432 = 16777216 ∧ ¬ TriplingClockTwentyFourProtectedHelperResidue b

instance (b : ℕ) : Decidable (TriplingClockTwentyFourPhaseTwoCharge b) := by
  unfold TriplingClockTwentyFourPhaseTwoCharge
  infer_instance

def triplingClockTwentyFourPhaseTwoRaisedWeight (W : ℕ → ℕ) (b : ℕ) : ℕ :=
  if TriplingClockTwentyFourPhaseTwoCharge b then 1048576 * b else W b

theorem triplingClockTwentyFourPhaseTwoRaisedWeight_of_protectedResidue {W : ℕ → ℕ} {b : ℕ}
    (h : TriplingClockTwentyFourProtectedHelperResidue b) : triplingClockTwentyFourPhaseTwoRaisedWeight W b = W b := by
  have hguard : ¬ TriplingClockTwentyFourPhaseTwoCharge b := fun hc => hc.2.2 h
  simp only [triplingClockTwentyFourPhaseTwoRaisedWeight, hguard, ite_false]

theorem triplingClockTwentyFourPhaseTwoCharge_mod512 {b : ℕ}
    (h : TriplingClockTwentyFourPhaseTwoCharge b) : b % 512 = 57 := by
  have hb : 0 < b := by have := h.1; omega
  have hz : (9 * b - 1) % 512 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 512 ∣ 33554432), h.2.1]
  have hm : Nat.ModEq 512 (9 * b) (9 * 57) := by
    change (9 * b) % 512 = (9 * 57) % 512
    rw [← show 9 * b - 1 + 1 = 9 * b by omega, Nat.add_mod, hz]
  exact hm.cancel_left_of_coprime (by decide : Nat.Coprime 512 9)

theorem triplingClockTwentyFourPhaseTwoRaisedWeight_ge {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) (b : ℕ) : W b ≤ triplingClockTwentyFourPhaseTwoRaisedWeight W b := by
  unfold triplingClockTwentyFourPhaseTwoRaisedWeight
  split_ifs
  · exact hW.2.1 b
  · exact le_rfl

theorem triplingClockTwentyFourPhaseTwoRaisedWeight_compatible {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) :
    TriplingRaisedWeightCompatible (triplingClockTwentyFourPhaseTwoRaisedWeight W) := by
  refine ⟨fun b => (hW.1 b).trans (triplingClockTwentyFourPhaseTwoRaisedWeight_ge hW b), ?_, ?_⟩
  · intro b
    unfold triplingClockTwentyFourPhaseTwoRaisedWeight
    split_ifs
    · exact le_rfl
    · exact hW.2.1 b
  · intro b he hclass hreserve
    by_cases h : TriplingClockTwentyFourPhaseTwoCharge b
    · have hr := triplingClockTwentyFourPhaseTwoCharge_mod512 h
      have h4 : b % 4 = 1 := by rw [← Nat.mod_mod_of_dvd b (by decide : 4 ∣ 512), hr]
      have h512 : (3 * b + 1) % 512 = 172 := by rw [Nat.add_mod, Nat.mul_mod, hr]
      rcases hclass with hn | hn
      · exact (hn h4).elim
      · exact (by rw [h512] at hn; omega : False).elim
    · simpa only [triplingClockTwentyFourPhaseTwoRaisedWeight, h, ite_false] using hW.2.2 b he hclass hreserve

theorem triplingClockTwentyFourPhaseTwoCharge_of_shape {b v : ℕ}
    (hshape : 3 ^ 2 * b = 1 + 2 ^ 24 * v) (hv : Odd v) (hadm : b % 9 = 1)
    (hres : ¬ TriplingClockTwentyFourProtectedHelperResidue b) :
    TriplingClockTwentyFourPhaseTwoCharge b := by
  refine ⟨hadm, ?_, hres⟩
  obtain ⟨k, hk⟩ := hv
  have heq : 9 * b - 1 = 16777216 + 33554432 * k := by norm_num at hshape; omega
  rw [heq, Nat.add_mul_mod_self_left]

#print axioms triplingAgreement_of_clockTwentyFourPhaseTwoFullBudget
#print axioms triplingClockTwentyFourPhaseTwoRaisedWeight_compatible
#print axioms triplingClockTwentyFourPhaseTwoRaisedWeight_of_protectedResidue
#print axioms triplingClockTwentyFourPhaseTwoCharge_of_shape

end CollatzConjecture
