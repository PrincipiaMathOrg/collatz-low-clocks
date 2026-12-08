import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingSixGapEvenMixed

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1400000

private theorem evenSixGapPowerThree_label {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {n a y : ℕ} (h : shortcutStep^[n] a = y) : P a ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingPowerThreeHelper (a : ℕ) : ℕ := (8192 * a - 902) / 729

def triplingPowerThreeVisitor (a : ℕ) : ℕ := (512 * a - 26) / 243

/-- The upper arm of the helper reaches the power-three label directly.
Its lower arm has a four-step interval visitor. -/
theorem triplingPowerThreeReturn_landings {a : ℕ} (ha : a % 729 = 1) :
    let c := triplingPowerThreeHelper a
    shortcutStep^[13] (9 * c - 1) = 27 * a - 1 ∧
      shortcutStep^[4] c = triplingPowerThreeVisitor a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 1 + 729 * j := ⟨a / 729, by omega⟩
  dsimp only [triplingPowerThreeHelper, triplingPowerThreeVisitor]
  rw [show (8192 * (1 + 729 * j) - 902) / 729 = 10 + 8192 * j by omega]
  constructor
  · rw [show 9 * (10 + 8192 * j) - 1 = 89 + 2 ^ 13 * (9 * j) by omega,
      shortcutIterate_add_pow, show shortcutStep^[13] 89 = 26 by decide,
      show shortcutSlope 13 89 = 2187 by decide]
    omega
  · rw [show 10 + 8192 * j = 10 + 2 ^ 4 * (512 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 10 = 2 by decide,
      show shortcutSlope 4 10 = 3 by decide]
    omega

private theorem powerThreeHelper_admissible {a : ℕ} (ha : a % 6561 = 1) :
    0 < triplingPowerThreeHelper a ∧ triplingPowerThreeHelper a % 9 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 1 + 6561 * j := ⟨a / 6561, by omega⟩
  unfold triplingPowerThreeHelper
  rw [show (8192 * (1 + 6561 * j) - 902) / 729 = 10 + 73728 * j by omega]
  omega

private theorem powerThreeVisitor_ge {a : ℕ} (ha : 0 < a) : a ≤ triplingPowerThreeVisitor a := by
  unfold triplingPowerThreeVisitor
  omega

/-- A single protected comparison joins every funded power-three pair at
this ternary residue. The same original rank pays its lower interval. -/
theorem triplingAgreement_of_powerThreeIntervalReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b a : ℕ} (ha : a % 6561 = 1) (hcost : 38 * triplingPowerThreeVisitor a < W b)
    (hprice : W (triplingPowerThreeHelper a) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P a ↔ P (27 * a - 1) := by
  have ha729 : a % 729 = 1 := (Nat.mod_mod_of_dvd a (by decide : 729 ∣ 6561)).symm.trans
    (congrArg (fun n : ℕ => n % 729) ha)
  obtain ⟨hQ, hc⟩ := triplingPowerThreeReturn_landings ha729
  obtain ⟨hcpos, hc9⟩ := powerThreeHelper_admissible ha
  have hpaid := hbelow _ hcpos hc9 hprice
  have hapos : 0 < a := by omega
  have hle := powerThreeVisitor_ge hapos
  have hleft := TriplingInitialInterval38.initial_interval hp hW hbelow hapos
    ((Nat.mul_le_mul_left 38 hle).trans_lt hcost)
  have hright := TriplingInitialInterval38.initial_interval hp hW hbelow (hapos.trans_le hle) hcost
  exact hleft.trans ((evenSixGapPowerThree_label hp hQ).symm.trans
    (hpaid.symm.trans ((evenSixGapPowerThree_label hp hc).trans hright))).symm

def triplingEvenSixGapReferenceHelper (r : ℕ) : ℕ := (81 * r - 1) / 8

/-- Truncating both upper replays at their first common label removes any
dependence on the final parity of the lower arm. -/
theorem triplingEvenSixGapReference_landings {r : ℕ} (hr : r % 2048 = 1) :
    let c := triplingEvenSixGapReferenceHelper r
    let q := (59049 * r + 343) / 2048
    shortcutStep^[11] (2187 * r - 1) = q ∧ shortcutStep^[8] (9 * c - 1) = q ∧
      shortcutStep^[4] c = (243 * r + 13) / 128 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 1 + 2048 * k := ⟨r / 2048, by omega⟩
  dsimp only [triplingEvenSixGapReferenceHelper]
  rw [show (81 * (1 + 2048 * k) - 1) / 8 = 10 + 20736 * k by omega]
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2187 * (1 + 2048 * k) - 1 = 2186 + 2 ^ 11 * (2187 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[11] 2186 = 29 by decide,
      show shortcutSlope 11 2186 = 27 by decide]
    omega
  · rw [show 9 * (10 + 20736 * k) - 1 = 89 + 2 ^ 8 * (729 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[8] 89 = 29 by decide,
      show shortcutSlope 8 89 = 81 by decide]
    omega
  · rw [show 10 + 20736 * k = 10 + 2 ^ 4 * (1296 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 10 = 2 by decide,
      show shortcutSlope 4 10 = 3 by decide]
    omega

/-- The comparison funds the upper arm uniformly. Any ordinary interval
visitor for the lower arm can use the same original induction parent. -/
theorem triplingAgreement_of_evenSixGapReferenceVisitor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b r n y : ℕ} (hr : r % 2048 = 1) (hraw : 128 * r - 1 ≤ b)
    (hvisit : shortcutStep^[n] (729 * r - 5) = y) (hy : 0 < y) (hcost : 38 * y < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * (4 * r) - 7) ↔ P (243 * (4 * r) - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, r = 1 + 2048 * k := ⟨r / 2048, by omega⟩
  let c := triplingEvenSixGapReferenceHelper r
  have hc : c = 10 + 20736 * k := by dsimp [c, triplingEvenSixGapReferenceHelper]; rw [hk]; omega
  have hn : (243 * r + 13) / 128 = 2 + 3888 * k := by rw [hk]; omega
  have hbudget : 128 * r - 1 ≤ W b := hraw.trans ((extendedTriplingWeight_ge _).trans (hW.1 _))
  have hlight : W c ≤ c := by
    have hcheck : TriplingAffineRoute.light (10, 20736) = true := by decide
    rw [hc]
    exact TriplingAffineRoute.light_sound hW hcheck k
  have hprice : W c < W b := hlight.trans_lt ((show c < 128 * r - 1 by rw [hc, hk]; omega).trans_le hbudget)
  have hpaid := hbelow c (show 0 < c by rw [hc]; omega) (show c % 9 = 1 by rw [hc]; omega) hprice
  have hlow := (evenSixGapPowerThree_label hp hvisit).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hy hcost)
  obtain ⟨hupper, hQ, hC⟩ := triplingEvenSixGapReference_landings hr
  have hrightCost : 38 * ((243 * r + 13) / 128) < W b :=
    (show 38 * ((243 * r + 13) / 128) < 128 * r - 1 by rw [hn, hk]; omega).trans_le hbudget
  have hright := (evenSixGapPowerThree_label hp hupper).trans ((evenSixGapPowerThree_label hp hQ).symm.trans
    (hpaid.symm.trans ((evenSixGapPowerThree_label hp hC).trans
      (TriplingInitialInterval38.initial_interval hp hW hbelow (by rw [hn]; omega) hrightCost))))
  exact (triplingSixGapEvenMixed_coordinates hp (show 0 < r by omega)).mpr (hlow.trans hright.symm)

def TriplingEvenSixGapPowerThreeCovered (t : ℕ) : Prop := t % 131072 = 4

/-- Both ordinary interval visitors and the comparison fit the original raw
price on the whole `t ≡ 4` progression, independently of the emitting clock. -/
theorem triplingAgreement_of_evenSixGapPowerThreeCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapPowerThreeCovered t) (hraw : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 4 * (1 + 32768 * k) := ⟨t / 131072, by
    change t % 131072 = 4 at h; omega⟩
  let r := 1 + 32768 * k
  let y := 2 + 59049 * k
  have hscaled : 128 * r - 1 ≤ b := by dsimp only [r]; omega
  have hprice : 38 * y < W b := (show 38 * y < 128 * r - 1 by dsimp [y, r]; omega).trans_le
    (hscaled.trans ((extendedTriplingWeight_ge _).trans (hW.1 _)))
  have hvisit : shortcutStep^[15] (729 * r - 5) = y := by
    rw [show 729 * r - 5 = 724 + 2 ^ 15 * (729 * k) by dsimp only [r]; omega,
      shortcutIterate_add_pow, show shortcutStep^[15] 724 = 2 by decide,
      show shortcutSlope 15 724 = 81 by decide]
    dsimp only [y]
    ring
  have hr : r % 2048 = 1 := by dsimp [r]; omega
  have hy : 0 < y := by dsimp [y]; omega
  exact triplingAgreement_of_evenSixGapReferenceVisitor hp hW hr hscaled hvisit hy hprice hbelow

#print axioms triplingPowerThreeReturn_landings
#print axioms triplingAgreement_of_powerThreeIntervalReturn
#print axioms triplingEvenSixGapReference_landings
#print axioms triplingAgreement_of_evenSixGapReferenceVisitor
#print axioms triplingAgreement_of_evenSixGapPowerThreeCovered

end CollatzConjecture
