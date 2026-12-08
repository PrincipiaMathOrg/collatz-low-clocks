import Collatz.Ledger.TriplingLowerPhaseThirtyFour149SingleHalving

namespace CollatzConjecture

open Function

/-- The lift starts with `p` extra binary bits. Its reference clock
is therefore longer by exactly `p`. -/
def TriplingShiftedFreeReference (p r k : ℕ) : Prop :=
  shortcutStep^[k] r = shortcutStep^[k + p] (1 + 2 ^ p * r) ∧
    shortcutSlope k r = shortcutSlope (k + p) (1 + 2 ^ p * r)

theorem triplingShiftedFreeReference_five :
    TriplingShiftedFreeReference 0 5 5 := by
  unfold TriplingShiftedFreeReference
  decide

theorem triplingShiftedFreeReference_eight :
    TriplingShiftedFreeReference 3 59 7 := by
  unfold TriplingShiftedFreeReference
  decide

theorem triplingShiftedFreeReference_ten :
    TriplingShiftedFreeReference 5 105 11 := by
  unfold TriplingShiftedFreeReference
  decide

theorem triplingShifted_iterate_of_freeReference {p q r k : ℕ}
    (hr : q % 2 ^ k = r) (hc : TriplingShiftedFreeReference p r k) :
    shortcutStep^[k] q = shortcutStep^[k + p] (1 + 2 ^ p * q) := by
  let j := q / 2 ^ k
  have hq : q = r + 2 ^ k * j := by
    rw [← hr]
    exact (Nat.mod_add_div _ _).symm
  have hpw : 1 + 2 ^ p * q = (1 + 2 ^ p * r) + 2 ^ (k + p) * j := by
    rw [hq, pow_add]
    ring
  rw [hpw]
  conv_lhs => rw [hq]
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, hc.1, hc.2]

private theorem shortSecondaryShifted_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def TriplingLowerPhaseThirtyFour149ShiftedFreeCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w r q k : ℕ,
    δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧ Odd w ∧
    5 ≤ r ∧ 3 ^ (h + 1) * w = 1 + 2 ^ r * q ∧ Odd q ∧
    TriplingShiftedFreeReference (r - 5) (q % 2 ^ k) k

/-- The support proof gives the lifted pair. A matched reference then
closes its comparison at arbitrary secondary depth without another price. -/
theorem triplingAgreement_of_lowerPhaseThirtyFour149ShiftedFreeCovered
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149ShiftedFreeCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, r, q, k, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hr, hshape, _, href⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  obtain ⟨hl, hs⟩ := triplingLowerPhaseThirtyFour149_singleHalvingLifts hp hW
    hδ ht.pos hh hw hR hshape hr hbudget hbelow
  have hm := triplingShifted_iterate_of_freeReference rfl href
  have hq := shortSecondaryShifted_label hp k q
  have hshifted := shortSecondaryShifted_label hp (k + (r - 5)) (1 + 2 ^ (r - 5) * q)
  rw [hm] at hq
  exact hl.trans (hq.trans (hshifted.symm.trans hs.symm))

#print axioms triplingShifted_iterate_of_freeReference
#print axioms triplingShiftedFreeReference_five
#print axioms triplingShiftedFreeReference_eight
#print axioms triplingShiftedFreeReference_ten
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149ShiftedFreeCovered

end CollatzConjecture

