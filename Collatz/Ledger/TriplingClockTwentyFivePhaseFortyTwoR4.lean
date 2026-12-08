import Collatz.Ledger.TriplingClockTwentyFivePhaseFortyTwoR3
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneAdjacentDescent
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneFold

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

private theorem clock25Phase42R4Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y k : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def TriplingClockTwentyFiveR4FreeAdjacent (t : ℕ) : Prop :=
  ∃ j a : ℕ, 0 < a ∧ t = 1 + 4 ^ j * a ∧ (3 ^ j * a) % 8 = 3

/-- Any number of free positive folds may precede the three-shortcut merger. -/
theorem triplingClockTwentyFiveR4_adjacentOfFree {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ} (h : TriplingClockTwentyFiveR4FreeAdjacent t) :
    P t ↔ P (t + 1) := by
  obtain ⟨j, a, ha, rfl, hphase⟩ := h
  have hc : (1 + 3 ^ j * a) % 8 = 4 := by omega
  obtain ⟨hL, hR⟩ := triplingAdjacentPositiveFoldLabels hp j a ha
  have hjoin := triplingAdjacentFree_of_modEightFour hp hc
  rw [show 1 + 3 ^ j * a + 1 = 2 + 3 ^ j * a by ring] at hjoin
  rw [show 1 + 4 ^ j * a + 1 = 2 + 4 ^ j * a by ring]
  exact hL.trans (hjoin.trans hR.symm)

theorem triplingClockTwentyFiveR4_freeOfMod32 {t : ℕ} (ht : t % 32 = 5) :
    TriplingClockTwentyFiveR4FreeAdjacent t := by
  let j := t / 32
  have ht' : t = 5 + 32 * j := by rw [← ht]; exact (Nat.mod_add_div _ _).symm
  refine ⟨1, 1 + 8 * j, by positivity, ?_, ?_⟩
  · rw [ht']; ring
  · norm_num; omega

def TriplingClockTwentyFiveR4ProtectedQuarter (t : ℕ) : Prop :=
  ∃ k y : ℕ, Odd y ∧ t + 1 = 8 * (2 ^ k * y) ∧ (3 ^ k * y) % 4 = 3 ∧
    TriplingClockTwentyFiveReverseEntryProtected (2 ^ k * y)

/-- A funded half of the quarter compares into the freely adjacent negative phase. -/
theorem triplingClockTwentyFiveR4_adjacentOfProtectedQuarter
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b v t : ℕ} (hv : 3 * v + 1 = 16 * t)
    (hv27 : v % 27 = 4) (hraw : v ≤ 6 * b) (hguard : TriplingClockTwentyFiveR4ProtectedQuarter t)
    (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P (t + 1) := by
  obtain ⟨k, y, hy, ht, hphase, hguard⟩ := hguard
  let c := 2 ^ k * y
  change t + 1 = 8 * c at ht
  have hc : 0 < c := by dsimp only [c]; exact Nat.mul_pos (by positivity) hy.pos
  have hvt : 128 * c = 3 * v + 17 := by omega
  have hv' : v = 4 + 27 * (v / 27) := by rw [← hv27]; exact (Nat.mod_add_div _ _).symm
  have hmod : Nat.ModEq 81 (128 * c) (128 * 73) := by
    change (128 * c) % 81 = (128 * 73) % 81
    rw [hvt, hv', show 3 * (4 + 27 * (v / 27)) + 17 = 29 + 81 * (v / 27) by ring,
      Nat.add_mul_mod_self_left]
  have hc81 : c % 81 = 73 := hmod.cancel_left_of_coprime (by decide)
  have hc9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), hc81]
  have hunit : W c = c := triplingClockTwentyFiveReverseEntry_weight hW
    (by rw [hc81]; decide) (by rw [hc81]; decide) hguard
  have hcost : W c < W b := by
    rw [hunit]
    exact (show c < b by omega).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hpaid := hbelow c hc hc9 hcost
  have hleft : P t ↔ P (18 * c - 1) := by
    apply clock25Phase42R4Label hp (k := 2)
    rw [show t = 2 ^ 2 * (2 * c) - 1 by omega, adaptive_odd_shift _ _ (by positivity)]
    omega
  have hy9 : 0 < 9 * y := Nat.mul_pos (by decide) hy.pos
  have hR := adaptive_odd_shift (k + 1) (9 * y) hy9
  rw [show 2 ^ (k + 1) * (9 * y) = 18 * c by dsimp only [c]; rw [pow_succ]; ring,
    show 3 ^ (k + 1) * (9 * y) = 3 * (9 * (3 ^ k * y)) by rw [pow_succ]; ring] at hR
  have hL := adaptive_odd_shift k (9 * y) hy9
  rw [show 2 ^ k * (9 * y) = 9 * c by dsimp only [c]; ring,
    show 3 ^ k * (9 * y) = 9 * (3 ^ k * y) by ring] at hL
  have hfree := adaptive_free_phase hp (x := 9 * (3 ^ k * y)) (by rw [Nat.mul_mod, hphase])
  have hend : P (t + 1) ↔ P c := by
    rw [ht]
    exact clock25Phase42R4Label hp (shortcutFork_halvings 3 c)
  exact hleft.trans ((clock25Phase42R4Label hp hR).trans
    (hfree.symm.trans ((clock25Phase42R4Label hp hL).symm.trans (hpaid.symm.trans hend.symm))))

private def clock25Phase42R4Budget : EarlySignedAffine := ⟨1526078327743497244838, 5252111478312593242032⟩

private theorem clock25Phase42R4RightChecked :
    triplingFundedAffineCheck clock25Phase42R4Budget ⟨158787197846805992860, 546477889934674132992⟩ (12, 11)
      ⟨3052156655486994489677, 10504222956625186484064⟩
      [⟨⟨1205790283649183008267, 4149816476691431697408⟩, true, false, 5, 10⟩,
       ⟨⟨1270297582774447942864, 4371823119477393063936⟩, true, false, 10, 18⟩,
       ⟨⟨105858131897870661907, 364318593289782755328⟩, true, false, 18, 16⟩] = true := by decide

private theorem clock25Phase42R4LeftChecked :
    earlySignedCheck ⟨0, 0⟩ ⟨1716838118711434400443, 5908625413101667397286⟩ 0 (4, 0)
      ⟨9156469966460983469029, 31512668869875559452192⟩ [] = true := by decide

private theorem clock25Phase42R4AdjacentChecked :
    earlySignedCheck ⟨0, 0⟩ ⟨1716838118711434400444, 5908625413101667397286⟩ 0 (4, 0)
      ⟨3052156655486994489677, 10504222956625186484064⟩ [] = true := by decide

theorem triplingAgreement_of_clockTwentyFivePhaseFortyTwoR4Cofactor
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v t : ℕ} (hres : v % 31512668869875559452192 = 9156469966460983469029)
    (hvt : 3 * v + 1 = 16 * t) (hraw : v ≤ 6 * b)
    (hguard : TriplingClockTwentyFiveR4FreeAdjacent t ∨ TriplingClockTwentyFiveR4ProtectedQuarter t)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 31512668869875559452192
  have hv : v = 9156469966460983469029 + 31512668869875559452192 * j := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  have hv27 : v % 27 = 4 := by rw [hv, Nat.add_mod, Nat.mul_mod]; norm_num
  have ht : t = 1716838118711434400443 + 5908625413101667397286 * j := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (16 : ℕ))
    rw [← hvt, hv]
    ring
  have hpair : P t ↔ P (t + 1) := by
    rcases hguard with hfree | hquarter
    · exact triplingClockTwentyFiveR4_adjacentOfFree hp hfree
    · exact triplingClockTwentyFiveR4_adjacentOfProtectedQuarter hp hW hvt hv27 hraw hquarter hbelow
  have hzero : (⟨0, 0⟩ : EarlySignedAffine).value j ≤ b := by
    simpa only [EarlySignedAffine.value, zero_mul, zero_add] using Nat.zero_le b
  have hleft := earlySignedCheck_sound hp hW clock25Phase42R4LeftChecked j hzero hbelow
  change P (9156469966460983469029 + 31512668869875559452192 * j) ↔
    P (1716838118711434400443 + 5908625413101667397286 * j) at hleft
  rw [← hv, ← ht] at hleft
  have hentry := earlySignedCheck_sound hp hW clock25Phase42R4AdjacentChecked j hzero hbelow
  change P (3052156655486994489677 + 10504222956625186484064 * j) ↔
    P (1716838118711434400444 + 5908625413101667397286 * j) at hentry
  rw [show 1716838118711434400444 + 5908625413101667397286 * j = t + 1 by rw [ht]; ring] at hentry
  have hbudget : 6 * clock25Phase42R4Budget.value j + 1 = v := by
    rw [hv]
    simp only [clock25Phase42R4Budget, EarlySignedAffine.value]
    ring
  have hfund : clock25Phase42R4Budget.value j ≤ b := by omega
  have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 = 158787197846805992860 + 546477889934674132992 * j := by
    rw [show 104444 + 2 ^ 10 * v = 3 ^ 10 * (158787197846805992860 + 546477889934674132992 * j) by
      rw [hv]; ring, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hright := triplingAgreement_of_fundedAffineCheck hp hW clock25Phase42R4RightChecked hfund hbelow
  change P (3052156655486994489677 + 10504222956625186484064 * j) ↔
    P (158787197846805992860 + 546477889934674132992 * j) at hright
  rw [← hF] at hright
  exact (hleft.trans (hpair.trans (hentry.symm.trans hright))).symm

theorem triplingAgreement_of_clockTwentyFivePhaseFortyTwoR4Return
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {u v t : ℕ} (hshape : 3 ^ 42 * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ 39 * u) % 9 = 1)
    (hr : v % 32 = 5) (hvt : 3 * v + 1 = 16 * t)
    (hguard : TriplingClockTwentyFiveR4FreeAdjacent t ∨ TriplingClockTwentyFiveR4ProtectedQuarter t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 39 * u)) :
    P (2 ^ 39 * u) ↔ P (9 * (2 ^ 39 * u) - 1) := by
  have hres : v % 31512668869875559452192 = 9156469966460983469029 :=
    triplingClockTwentyFivePhaseFortyTwoResidue (width := 5) (seed := 9156469966460983469029)
      hshape hadm hr (by decide) (by decide)
  have hraw : v ≤ 6 * (2 ^ 39 * u) := by
    simpa only [one_mul] using (triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6)
      (d := 39) (D := 42) (g := 25) (by decide) (Or.inr rfl) hshape (by decide))
  have h := triplingAgreement_of_clockTwentyFivePhaseFortyTwoR4Cofactor hp hW hres hvt hraw hguard hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW (d := 39) (D := 42) (by decide)
    (by decide) (by decide) (by decide) hshape hadm h hbelow

#print axioms triplingClockTwentyFiveR4_adjacentOfFree
#print axioms triplingClockTwentyFiveR4_adjacentOfProtectedQuarter
#print axioms triplingAgreement_of_clockTwentyFivePhaseFortyTwoR4Return

end CollatzConjecture
