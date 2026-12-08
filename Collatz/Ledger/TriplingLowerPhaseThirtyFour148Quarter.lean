import Collatz.Ledger.TriplingLowerPositiveCofactor
import Collatz.Ledger.TriplingPositiveTailLowGap

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 700

private theorem width148Label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A paid power-of-two quotient connects the original labels whenever
the two exact negative phases agree. -/
theorem triplingAgreement_of_pricedNegativePhaseConnection {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b h k e w : ℕ} (hw : 0 < w)
    (hmod : (2 ^ (h - k) * w) % 9 = 1) (hprice : W (2 ^ (h - k) * w) < W b)
    (hphase : P (3 ^ (h + e) * w - 1) ↔ P (3 ^ (h - k + 2) * w - 1))
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ e * (2 ^ h * w) - 1) ↔ P (2 ^ h * w) := by
  let c := (2 : ℕ) ^ (h - k) * w
  have hpaid := hbelow c (by dsimp [c]; positivity) hmod hprice
  have hleft := width148Label hp (adaptive_odd_shift h (3 ^ e * w) (by positivity))
  rw [show 2 ^ h * (3 ^ e * w) = 3 ^ e * (2 ^ h * w) by ring,
    show 3 ^ h * (3 ^ e * w) = 3 ^ (h + e) * w by rw [pow_add]; ring] at hleft
  have hright := width148Label hp (adaptive_odd_shift (h - k) (9 * w) (by positivity))
  rw [show 2 ^ (h - k) * (9 * w) = 9 * c by dsimp [c]; ring,
    show 3 ^ (h - k) * (9 * w) = 3 ^ (h - k + 2) * w by
      rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
      ring] at hright
  exact hleft.trans (hphase.trans (hright.symm.trans (hpaid.symm.trans
    ((width148Label hp (shortcutFork_halvings (h - k) w)).trans
      (width148Label hp (shortcutFork_halvings h w)).symm))))

/-- When the right phase is exactly one below the source, a phase-three
ordinary merger supplies the last comparison. -/
theorem triplingAgreement_of_pricedNegativeSuccessor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b h k e w : ℕ} (hw : 0 < w)
    (hk : k ≤ h) (he : e + k = 3)
    (hmod : (2 ^ (h - k) * w) % 9 = 1) (hprice : W (2 ^ (h - k) * w) < W b)
    (hphase : (3 ^ (h - k + 2) * w) % 4 = 3) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ e * (2 ^ h * w) - 1) ↔ P (2 ^ h * w) := by
  apply triplingAgreement_of_pricedNegativePhaseConnection hp hw hmod hprice _ hbelow
  have hfree := adaptive_free_phase hp hphase
  rw [show 3 * (3 ^ (h - k + 2) * w) = 3 ^ (h + e) * w by
    rw [show h + e = h - k + 2 + 1 by omega, pow_succ]
    ring] at hfree
  exact hfree.symm

def triplingLowerPhaseThirtyFour148Support (δ t : ℕ) : ℕ :=
  767610967 + 3 ^ (112 - δ) * t

private def width148Start (δ : ℕ) : TriplingLowerAffineForm := ⟨767610967, 3 ^ (112 - δ)⟩
private def width148Finish (δ : ℕ) : TriplingLowerAffineForm := ⟨1, 2 ^ 80 * 3 ^ (43 - δ)⟩

private def width148Path (δ : ℕ) : List TriplingLowerAffineStep :=
  let step (seed precision exponent currentClock entryClock : ℕ) : TriplingLowerAffineStep :=
    ⟨⟨seed, 2 ^ (148 - precision) * 3 ^ (exponent - δ)⟩, true, currentClock, entryClock, false⟩
  [step 1795032190 123 97 0 25, step 64705051 85 70 18 56,
    step 107720119 70 61 0 15, step 447821938 41 44 0 29,
    step 3935935 51 46 15 5, step 1166203 48 43 0 3,
    step 38785780 16 26 0 32, step 8181379 23 29 14 7]

private theorem width148Path_valid {δ : ℕ} (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (179 - δ)) (width148Finish δ) 46 1
      (width148Start δ) (width148Path δ) = true := by
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

/-- One earlier upper clock and the retimed support give the exact
width-148 checkpoint, with the existing eight paid comparisons. -/
theorem triplingAgreement_of_lowerPhaseThirtyFour148OfCheckpoint {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D δ u t : ℕ} (hδ : δ ≤ 1) (hM : D + δ = 34) (hd : D = d + 2 ∨ D = d + 3)
    (hu : u = 3 ^ δ + 2 ^ 148 * t) (ht : Odd t)
    (hcheckpoint : 2 ^ (179 - δ) * t ≤ 2 ^ d * u →
      (P (3 * triplingLowerPhaseThirtyFour148Support δ t - 1) ↔ P (triplingLowerPhaseThirtyFour148Support δ t)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let r : ℕ := (3 ^ 34 - 1) / 8
  let v := r + 2 ^ 145 * (3 ^ D * t)
  have href : (3 : ℕ) ^ 34 = 1 + 2 ^ 3 * r := by decide
  have hshape : 3 ^ D * u = 1 + 2 ^ 3 * v := by
    rw [hu, mul_add, ← pow_add, hM, href, show (2 : ℕ) ^ 148 = 2 ^ 3 * 2 ^ 145 by decide]
    dsimp only [v]
    ring
  have hupper := triplingUpperHalving_upperLabel hp (by rw [hu]; positivity)
    (by decide : 2 ≤ 3) hd hshape
  have hclock : shortcutStep^[145] r = 2302832900 := by decide
  have hslope : shortcutSlope 145 r = 3 ^ 79 := by decide
  have hlanding : shortcutStep^[145] v = 3 * triplingLowerPhaseThirtyFour148Support δ t - 1 := by
    dsimp only [v]
    rw [shortcutIterate_add_pow, hclock, hslope, ← mul_assoc, ← pow_add,
      show 79 + D = (112 - δ) + 1 by omega, pow_succ]
    rw [show (3 : ℕ) ^ (112 - δ) * 3 * t = 3 * (3 ^ (112 - δ) * t) by ring]
    unfold triplingLowerPhaseThirtyFour148Support
    omega
  have hbudget := triplingLowerCofactor_precisionBudget (M := 34) (d := d) (by omega) hu
  rw [show 148 + (34 - (3 + δ)) = 179 - δ by omega] at hbudget
  let x := 148 - 5 * δ
  let i := 73 - δ
  let j := 82 - δ
  have hr : shortcutStep^[5 * δ] (3 ^ δ) = 1 ∧ shortcutSlope (5 * δ) (3 ^ δ) = 3 ^ (2 * δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hleft : shortcutStep^[5 * δ] u = 1 + 2 ^ x * (3 ^ (2 * δ) * t) := by
    rw [hu, show (148 : ℕ) = 5 * δ + x by dsimp [x]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, hr.1, hr.2]
    ring
  have hphaseL := (width148Label hp hleft).trans
    (triplingRationalBridgePhase hp (i := i) ht (by dsimp [x, i]; omega))
  have hsuffix := triplingLowerAffinePath_labels hp hW (width148Path_valid hδ) ht.pos hbudget hbelow
  change P (triplingLowerPhaseThirtyFour148Support δ t) ↔ P (1 + (2 ^ 80 * 3 ^ (43 - δ)) * t) at hsuffix
  rw [mul_assoc] at hsuffix
  have hphaseR := hsuffix.trans (triplingRationalBridgePhase hp (i := j) ht (by dsimp [j]; omega))
  have hproxyBase : 172 + 2 ^ 24 * 3 ^ (max i j - 9) < 2 ^ (179 - δ) := by
    dsimp [i, j]
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hprice : triplingPositiveMixedProxy (max i j) t < 2 ^ d * u := by
    apply lt_of_lt_of_le _ hbudget
    calc
      _ = 172 + (2 ^ 24 * 3 ^ (max i j - 9)) * t := by unfold triplingPositiveMixedProxy; ring
      _ ≤ (172 + 2 ^ 24 * 3 ^ (max i j - 9)) * t := by
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
      _ < _ := Nat.mul_lt_mul_of_pos_right hproxyBase ht.pos
  have hwindow := triplingPositive_protectedPhaseWindow hp hW (i := i) (j := j)
    (e := x % 2) (f := 80 % 2) (by dsimp [i]; omega) (by dsimp [j]; omega)
    (by omega) (by decide) ht hprice hbelow
  exact (width148Label hp (shortcutFork_halvings d u)).trans
    (hphaseL.trans (hwindow.trans (hphaseR.symm.trans
      ((hcheckpoint hbudget).symm.trans ((width148Label hp hlanding).symm.trans hupper.symm)))))

private theorem width148QuarterTimesFour {δ t h w : ℕ} (hh : 2 ≤ h)
    (hU : triplingLowerPhaseThirtyFour148Support δ t = 2 ^ h * w) :
    4 * (2 ^ (h - 2) * w) = triplingLowerPhaseThirtyFour148Support δ t := by
  calc
    _ = 2 ^ (2 + (h - 2)) * w := by rw [pow_add]; ring
    _ = _ := by rw [show 2 + (h - 2) = h by omega, hU]

theorem triplingLowerPhaseThirtyFour148Quarter_residue {δ t h w : ℕ} (hδ : δ ≤ 1) (hh : 2 ≤ h)
    (hU : triplingLowerPhaseThirtyFour148Support δ t = 2 ^ h * w) :
    (2 ^ (h - 2) * w) % 4782969 = 1779724 := by
  have hpow : (4782969 : ℕ) ∣ 3 ^ (112 - δ) := by
    exact pow_dvd_pow 3 (by omega : 14 ≤ 112 - δ)
  have hUmod : triplingLowerPhaseThirtyFour148Support δ t % 4782969 = 767610967 % 4782969 := by
    unfold triplingLowerPhaseThirtyFour148Support
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hpow.trans (dvd_mul_right _ _)), add_zero, Nat.mod_mod]
  have hm : Nat.ModEq 4782969 (4 * (2 ^ (h - 2) * w)) (4 * 1779724) := by
    change (4 * (2 ^ (h - 2) * w)) % 4782969 = (4 * 1779724) % 4782969
    rw [width148QuarterTimesFour hh hU, hUmod]
  exact hm.cancel_left_of_coprime (by decide)

private theorem width148QuarterAvoid {x m r g : ℕ} (hd : g ∣ m) (he : x % g ≠ r % g) :
    x % m ≠ r := by
  intro h
  apply he
  rw [← Nat.mod_mod_of_dvd x hd, h]

/-- A protected quarter has unit price. A charged quarter may instead use
the full cap when the target weight funds it. -/
def TriplingLowerPhaseThirtyFour148QuarterCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 148 * t ∧ Odd t ∧
    triplingLowerPhaseThirtyFour148Support δ t = 2 ^ h * w ∧ Odd w ∧ 2 ≤ h ∧ (3 ^ h * w) % 4 = 3 ∧
    (TriplingG10LowGapHelperProtected (2 ^ (h - 2) * w) ∨
      1048576 * (2 ^ (h - 2) * w) < extendedTriplingWeight b)

theorem triplingAgreement_of_lowerPhaseThirtyFour148QuarterCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour148QuarterCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, hδ, hM, hd, rfl, hu, ht, hU, hw, hh, hphase, hguard⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour148OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  let c := (2 : ℕ) ^ (h - 2) * w
  have hc4 : 4 * c = triplingLowerPhaseThirtyFour148Support δ t := width148QuarterTimesFour hh hU
  have htri : c % 4782969 = 1779724 := triplingLowerPhaseThirtyFour148Quarter_residue hδ hh hU
  have hc9 : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 4782969), htri]
  have hcoef : 767610967 + 3 ^ (112 - δ) ≤ 2 ^ (179 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hle : 4 * c ≤ 2 ^ d * u := by
    rw [hc4]
    calc
      _ ≤ (767610967 + 3 ^ (112 - δ)) * t := by
        unfold triplingLowerPhaseThirtyFour148Support
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
      _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  have hcpos : 0 < c := by have := hw.pos; dsimp [c]; positivity
  have hprice : W c < W (2 ^ d * u) := by
    rcases hguard with ⟨hL, hclass, hreserve⟩ | hcap
    · exact (hW.2.2 c hL hclass hreserve).trans_lt
        ((by omega : c < 2 ^ d * u).trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _)))
    · exact (hW.2.1 c).trans_lt (hcap.trans_le (hW.1 _))
  rw [hU]
  have h := triplingAgreement_of_pricedNegativeSuccessor hp (k := 2) (e := 1) hw.pos hh
    (by decide) hc9 hprice (by rwa [show h - 2 + 2 = h by omega]) hbelow
  simpa only [pow_one] using h

#print axioms triplingAgreement_of_pricedNegativePhaseConnection
#print axioms triplingAgreement_of_pricedNegativeSuccessor
#print axioms triplingAgreement_of_lowerPhaseThirtyFour148OfCheckpoint

#print axioms triplingAgreement_of_lowerPhaseThirtyFour148QuarterCovered

end CollatzConjecture
