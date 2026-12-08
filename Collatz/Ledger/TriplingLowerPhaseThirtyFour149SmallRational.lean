import Collatz.Ledger.TriplingLowerPhaseThirtyFour149LightRational
import Collatz.Ledger.TriplingClockTwentyNineAffineCovered

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem smallRational149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The fixed negative reference before its last three halvings. -/
theorem triplingLowerPhaseThirtyFour149_rationalUpperAtSixteen {δ t : ℕ} (hδ : δ ≤ 1) :
    shortcutStep^[16] (9 * (triplingLowerPhaseThirtyFour149RationalHelper δ).value t - 1) =
      9 * triplingLowerPhaseThirtyFour149Neighbor δ t - 8 := by
  let a := (triplingLowerPhaseThirtyFour149RationalHelper δ).value t
  let R := triplingLowerPhaseThirtyFour149Neighbor δ t
  have ha : 1 ≤ 9 * a := by simp [a, triplingLowerPhaseThirtyFour149RationalHelper, TriplingLowerAffineForm.value]; omega
  have hscale : (3 : ℕ) ^ 10 * a + 68396 = 2 ^ 16 * R := by
    simp only [a, R, triplingLowerPhaseThirtyFour149RationalHelper, TriplingLowerAffineForm.value,
      triplingLowerPhaseThirtyFour149Neighbor]
    rw [show 113 - δ = 10 + (103 - δ) by omega, pow_add (3 : ℕ)]
    ring
  have hs : (3 : ℕ) ^ 8 * (9 * a - 1) + 74957 = 2 ^ 16 * R := by
    rw [← hscale]
    calc
      _ = 6561 * ((9 * a - 1) + 1) + 68396 := by rw [show (3 : ℕ) ^ 8 = 6561 by decide]; ring
      _ = _ := by rw [Nat.sub_add_cancel ha]; ring
  have hcast : (3 : ℤ) ^ 8 * ((9 * a - 1 : ℕ) : ℤ) + 74957 = 2 ^ (16 + 0 : ℕ) * (R : ℤ) := by
    rw [Nat.add_zero]
    exact_mod_cast hs
  have hr := shortcutRational_lift_to_integer (M := 8) (k := 16) (H := 0) (e := 2)
    (z := -8) hcast (by decide) (by decide)
  simp only [pow_zero, one_mul, show (3 : ℤ) ^ 2 = 9 by decide] at hr
  have hbound : 8 ≤ 9 * R := by
    have hpos : 0 < R := (by decide : (0 : ℕ) < 1151416451).trans_le (Nat.le_add_right _ _)
    omega
  have hNat : (shortcutStep^[16] (9 * a - 1) : ℤ) = ((9 * R - 8 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hbound]
    push_cast
    linarith only [hr]
  change shortcutStep^[16] (9 * a - 1) = 9 * R - 8
  exact_mod_cast hNat

/-- A strict comparison for one of the two short continuations of the
earlier rational splice. -/
theorem triplingAgreement_of_smallRationalNeighbor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w c : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hc : 0 < c) (hc9 : c % 9 = 1) (hprice : W c < W b)
    (hcase : (h = 1 ∧ 2 * c + 1 = 3 * w) ∨ (h = 2 ∧ 8 * c + 1 = 9 * w ∧ c % 4 = 3))
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  let R := triplingLowerPhaseThirtyFour149Neighbor δ t
  let a := (triplingLowerPhaseThirtyFour149RationalHelper δ).value t
  have htop : P (9 * R - 8) ↔ P R :=
    (smallRational149Label hp (triplingLowerPhaseThirtyFour149_rationalUpperAtSixteen (t := t) hδ)).symm.trans
      (triplingLowerPhaseThirtyFour149_neighborHighRationalUpper hp hW (t := t) hδ ht hbudget hbelow).symm
  have hpaid := hbelow c hc hc9 hprice
  have hsource : P (R - 1) ↔ P (3 ^ h * w - 1) := by
    change P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (3 ^ h * w - 1)
    rw [hR]
    exact smallRational149Label hp (adaptive_odd_shift h w hw.pos)
  have hWodd := Nat.odd_iff.mp hw
  rcases hcase with ⟨rfl, hcshape⟩ | ⟨rfl, hcshape, hc4⟩
  · have hleft : P (3 ^ (1 : ℕ) * w - 1) ↔ P c := by
      rw [pow_one, show 3 * w - 1 = 2 ^ (1 : ℕ) * c by omega]
      exact smallRational149Label hp (shortcutFork_halvings 1 c)
    have hright : P (9 * R - 8) ↔ P (9 * c - 1) := by
      have hR' : R = 2 * w := by simpa only [R, pow_one] using hR
      have he : 9 * R - 8 = 2 ^ (1 : ℕ) * (9 * w - 4) := by rw [hR', pow_one]; omega
      have hodd : ¬ Even (9 * w - 4) := by rw [Nat.even_iff]; omega
      have hs : shortcutStep (9 * w - 4) = 9 * c - 1 := by rw [shortcutStep, ite_eq_right hodd]; omega
      rw [he]
      exact (smallRational149Label hp (shortcutFork_halvings 1 _)).trans ((hp _).trans (by rw [hs]))
    exact hsource.trans (hleft.trans (hpaid.trans (hright.symm.trans htop)))
  · have hleft : P (3 ^ (2 : ℕ) * w - 1) ↔ P c := by
      rw [show 3 ^ (2 : ℕ) * w - 1 = 2 ^ (3 : ℕ) * c by norm_num; omega]
      exact smallRational149Label hp (shortcutFork_halvings 3 c)
    have hright : P (9 * R - 8) ↔ P (3 ^ (3 : ℕ) * c - 1) := by
      have hR' : R = 4 * w := by simpa only [R, show (2 : ℕ) ^ 2 = 4 by decide] using hR
      have he : 9 * R - 8 = 2 ^ (2 : ℕ) * (2 ^ (3 : ℕ) * c - 1) := by rw [hR']; norm_num; omega
      rw [he]
      exact (smallRational149Label hp (shortcutFork_halvings 2 _)).trans
        (smallRational149Label hp (adaptive_odd_shift 3 c hc))
    have hfree := adaptive_free_phase hp (x := 9 * c) (by omega : 9 * c % 4 = 3)
    rw [show 3 * (9 * c) = 3 ^ (3 : ℕ) * c by ring] at hfree
    exact hsource.trans (hleft.trans (hpaid.trans (hfree.trans (hright.symm.trans htop))))

def TriplingLowerPhaseThirtyFour149SmallRationalCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w c : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧ Odd w ∧
    c % 9 = 1 ∧ TriplingG10LowGapHelperProtected c ∧
    ((h = 1 ∧ 2 * c + 1 = 3 * w) ∨ (h = 2 ∧ 8 * c + 1 = 9 * w ∧ c % 4 = 3))

theorem triplingAgreement_of_lowerPhaseThirtyFour149SmallRationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcovered : TriplingLowerPhaseThirtyFour149SmallRationalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, c, hδ, hM, hd, rfl, hu, ht, hR, hw, hc9, hprotect, hcase⟩ := hcovered
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRle : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ 2 ^ d * u := calc
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  have hclt : c < triplingLowerPhaseThirtyFour149Neighbor δ t := by
    rw [hR]
    rcases hcase with ⟨rfl, hc⟩ | ⟨rfl, hc, _⟩ <;> norm_num <;> omega
  have hprice := triplingClockTwentyNineAffineTerminalBudget_lt hW
    (Or.inr ⟨hprotect, hclt.trans_le hRle⟩)
  exact triplingAgreement_of_smallRationalNeighbor hp hW hδ ht.pos hw hR (by omega) hc9 hprice hcase hbudget hbelow

#print axioms triplingLowerPhaseThirtyFour149_rationalUpperAtSixteen
#print axioms triplingAgreement_of_smallRationalNeighbor
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149SmallRationalCovered

end CollatzConjecture
