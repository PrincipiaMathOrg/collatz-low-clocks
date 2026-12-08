import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneFold

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700

private theorem depthOneHalfOddPart {h q c : ℕ} (hh : 1 ≤ h) (hc : 2 * c = 2 ^ h * q) :
    c = 2 ^ (h - 1) * q := by
  have hs : h - 1 + 1 = h := by omega
  rw [← hs, pow_succ] at hc
  have he : (2 : ℕ) ^ (h - 1) * 2 * q = 2 * (2 ^ (h - 1) * q) := by ring
  rw [he] at hc
  omega

/-- A positive fold of an adjacent pair can use the half of its even label.
The price and phase requirements apply to the new half, after the fold. -/
theorem triplingDepthOneNeighbor_of_foldedHalf {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b w j a h q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (hshape : 3 * w = 1 + 2 * (1 + 4 ^ j * (2 * a)))
    (hh : 1 ≤ h) (hhalf : 2 * (1 + 3 ^ j * a) = 2 ^ h * q)
    (hmod : (1 + 3 ^ j * a) % 9 = 1) (hphase : (3 ^ h * q) % 4 = 3)
    (hprice : W (1 + 3 ^ j * a) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w - 1) ↔ P (2 * w) := by
  have hc := depthOneHalfOddPart hh hhalf
  have hret := triplingAgreement_of_pricedNegativeHalf hp hh hq
    (by rw [← hc]; exact hmod) (by rw [← hc]; exact hprice) hphase hbelow
  have hleft : 2 * (1 + 3 ^ j * a) - 1 = 1 + 3 ^ j * (2 * a) := by
    rw [show (3 : ℕ) ^ j * (2 * a) = 2 * (3 ^ j * a) by ring]
    omega
  rw [← hhalf, hleft,
    show 2 * (1 + 3 ^ j * a) = 2 + 3 ^ j * (2 * a) by ring] at hret
  exact triplingDepthOneNeighbor_of_foldedAdjacent hp (by positivity) hshape hret

private theorem depthOneHalfResidue {δ t w : ℕ} (hδ : δ ≤ 1)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w) : w % 27 = 10 := by
  have hd : (27 : ℕ) ∣ 3 ^ (113 - δ) := pow_dvd_pow 3 (by omega : 3 ≤ 113 - δ)
  have hbase : triplingLowerPhaseThirtyFour149Neighbor δ t % 27 = 20 := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hd.trans (dvd_mul_right _ _)), add_zero]
  have hm : Nat.ModEq 27 (2 * w) (2 * 10) := by
    change (2 * w) % 27 = 20
    rw [← hR, hbase]
  exact hm.cancel_left_of_coprime (by decide)

private theorem depthOneHalfAdmissible {w j a : ℕ} (hw : w % 27 = 10)
    (hshape : 3 * w = 1 + 2 * (1 + 4 ^ j * (2 * a))) : (1 + 3 ^ j * a) % 9 = 1 := by
  have hdiv : (27 : ℕ) ∣ 4 ^ (j + 1) * a := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hp : (4 : ℕ) ^ (j + 1) * a = 4 ^ j * (2 * a) * 2 := by rw [pow_succ]; ring
    rw [hp, show 4 ^ j * (2 * a) * 2 = 3 * w - 3 by omega]
    omega
  have ha := ((by decide : Nat.Coprime 27 4).pow_right (j + 1)).dvd_of_dvd_mul_left hdiv
  obtain ⟨v, rfl⟩ := ha
  rw [show 1 + 3 ^ j * (27 * v) = 1 + 9 * (3 * (3 ^ j * v)) by ring]
  omega

private theorem depthOneHalfRawBound {b δ t w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) : w < b := by
  have hcoef : 1151416451 + 3 ^ (113 - δ) < 2 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRlt : 2 * w < 2 * b := calc
    _ = triplingLowerPhaseThirtyFour149Neighbor δ t := hR.symm
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
    _ < (2 * 2 ^ (180 - δ)) * t := Nat.mul_lt_mul_of_pos_right hcoef ht
    _ ≤ 2 * b := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  omega

private theorem depthOneFoldedHalf_le {w j a : ℕ}
    (hshape : 3 * w = 1 + 2 * (1 + 4 ^ j * (2 * a))) : 1 + 3 ^ j * a ≤ w := by
  have hpower : (3 : ℕ) ^ (j + 1) ≤ 4 ^ (j + 1) := Nat.pow_le_pow_left (by decide) _
  have hs : 3 ^ (j + 1) * a ≤ 4 ^ (j + 1) * a := Nat.mul_le_mul_right a hpower
  have hr : 3 ^ (j + 1) * a = 3 * (3 ^ j * a) := by rw [pow_succ]; ring
  have hq : 4 ^ (j + 1) * a = 4 ^ j * (2 * a) * 2 := by rw [pow_succ]; ring
  rw [hr, hq] at hs
  omega

/-- The fold count is arbitrary and the new half can use either its unit
price under the existing protected guards or its full cap. -/
def TriplingLowerPhaseThirtyFour149DepthOneHalfGuard (δ t : ℕ) : Prop :=
  ∃ w j a h q : ℕ, triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧ Odd w ∧ 0 < a ∧
    3 * w = 1 + 2 * (1 + 4 ^ j * (2 * a)) ∧ 1 ≤ h ∧ 2 * (1 + 3 ^ j * a) = 2 ^ h * q ∧
    Odd q ∧ (3 ^ h * q) % 4 = 3 ∧
    (let c := 1 + 3 ^ j * a
     (extendedTriplingWeight c = c ∧ (c % 4 ≠ 1 ∨ (3 * c + 1) % 512 = 128) ∧ c % 262144 ≠ 194543) ∨
       1048576 * c < 2 ^ (180 - δ) * t)

theorem triplingLowerPhaseThirtyFour149_depthOneHalf {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hguard : TriplingLowerPhaseThirtyFour149DepthOneHalfGuard δ t)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  obtain ⟨w, j, a, h, q, hR, _, ha, hshape, hh, hhalf, hq, hphase, hcost⟩ := hguard
  have hWb : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hprice : W (1 + 3 ^ j * a) < W b := by
    rcases hcost with ⟨hlight, hfour, h18⟩ | hfull
    · exact (hW.2.2 _ hlight hfour h18).trans_lt ((depthOneFoldedHalf_le hshape).trans_lt
        ((depthOneHalfRawBound hδ ht hR hbudget).trans_le hWb))
    · exact (hW.2.1 _).trans_lt (hfull.trans_le (hbudget.trans hWb))
  rw [hR]
  exact triplingDepthOneNeighbor_of_foldedHalf hp ha hq.pos hshape hh hhalf
    (depthOneHalfAdmissible (depthOneHalfResidue hδ hR) hshape) hphase hprice hbelow

def TriplingLowerPhaseThirtyFour149DepthOneHalfCovered (b : ℕ) : Prop :=
  ∃ d D δ u t : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ TriplingLowerPhaseThirtyFour149DepthOneHalfGuard δ t

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneHalfCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149DepthOneHalfCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, hδ, hM, hd, rfl, hu, ht, hguard⟩ := hc
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun hprice => triplingLowerPhaseThirtyFour149_depthOneHalf hp hW hδ ht.pos hprice hguard hbelow) hbelow

#print axioms triplingDepthOneNeighbor_of_foldedHalf
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneHalfCovered

end CollatzConjecture
