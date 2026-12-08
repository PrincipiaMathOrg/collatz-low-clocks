import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneOddAdjacent
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149OddGap
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149SmallRational

namespace CollatzConjecture

set_option maxHeartbeats 1500000

/-- These are the binary charges that can still obstruct a half comparison
at the phase-34, width-149, depth-one checkpoint. -/
def TriplingWidth149DepthOneBinaryCharge (x : ℕ) : Prop :=
  x % 8192 = 2031 ∨ x % 262144 = 194543 ∨
    x % 1099511627776 = 1099511627775 ∨ x % 1099511627776 = 1099511627759

private theorem width149OutsideCharge_avoid {x m k r : ℕ}
    (hdiv : k ∣ m) (hneq : x % k ≠ r % k) : x % m ≠ r := by
  exact fun he => hneq (by rw [← Nat.mod_mod_of_dvd x hdiv, he])

/-- The forced ternary residue rules out both ternary charges. At binary
residue two or three modulo four, only the four listed binary charges remain. -/
theorem triplingWidth149DepthOne_halfProtected {x : ℕ}
    (h4 : x % 4 = 2 ∨ x % 4 = 3) (hternary : x % 177147 = 103573)
    (hcharge : ¬ TriplingWidth149DepthOneBinaryCharge x) : TriplingG10LowGapHelperProtected x := by
  have hmod : x % 4 ≠ 0 ∧ x % 4 ≠ 1 := by clear * - h4; omega
  have h16 : x % 16 ≠ 1 := width149OutsideCharge_avoid (by decide : 4 ∣ 16) hmod.2
  have h13 : x % 8192 ≠ 2031 := fun he => hcharge (Or.inl he)
  have h18 : x % 262144 ≠ 194543 := fun he => hcharge (Or.inr (Or.inl he))
  have hm1 : x % 1099511627776 ≠ 1099511627775 := fun he => hcharge (Or.inr (Or.inr (Or.inl he)))
  have hm17 : x % 1099511627776 ≠ 1099511627759 := fun he => hcharge (Or.inr (Or.inr (Or.inr he)))
  have hm8 : x % 1099511627776 ≠ 1099511627768 :=
    width149OutsideCharge_avoid (by decide : 4 ∣ 1099511627776) hmod.1
  have hz : x % 1099511627776 ≠ 0 := width149OutsideCharge_avoid (by decide : 4 ∣ 1099511627776) hmod.1
  have ht1 : x % 4782969 ≠ 1 :=
    width149OutsideCharge_avoid (by decide : 177147 ∣ 4782969) (by rw [hternary]; decide)
  have ht17 : x % 4782969 ≠ 4782952 :=
    width149OutsideCharge_avoid (by decide : 177147 ∣ 4782969) (by rw [hternary]; decide)
  refine ⟨?_, Or.inl hmod.2, h18⟩
  simp only [extendedTriplingWeight, h13, h16, ht1, ht17, hm17, hm8, hm1, hz, ite_false, one_mul]

def TriplingLowerPhaseThirtyFour149DepthOneOutsideCharge (b : ℕ) : Prop :=
  ∃ d D δ u t w x : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧ 3 * w = 2 * x + 1 ∧
    ¬ TriplingWidth149DepthOneBinaryCharge x

private theorem width149OutsideCharge_oddCases {x : ℕ} (h : x % 4 = 1) :
    (x % 8 = 1 ∨ x % 16 = 13) ∨ x % 16 = 5 := by
  have h16 := (Nat.mod_mod_of_dvd x (by decide : 4 ∣ 16)).trans h
  have hlt := Nat.mod_lt x (by decide : 0 < (16 : ℕ))
  rw [← Nat.mod_mod_of_dvd x (by decide : 8 ∣ 16)]
  clear h
  generalize x % 16 = r at h16 hlt ⊢
  omega

/-- The funded adjacent comparisons and the protected half cover the entire
depth-one checkpoint outside four exact charged cylinders. -/
theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneOutsideCharge
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hc : TriplingLowerPhaseThirtyFour149DepthOneOutsideCharge b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, w, x, hδ, hM, hd, rfl, hu, ht, hR, hshape, hcharge⟩ := hc
  have hres := triplingLowerPhaseThirtyFour149_minusEightResidue hδ hR hshape
  by_cases hlight : x % 4 = 2 ∨ x % 4 = 3
  · have hprotected := triplingWidth149DepthOne_halfProtected hlight hres hcharge
    have h9 : x % 9 = 1 := by rw [← Nat.mod_mod_of_dvd x (by decide : 9 ∣ 177147), hres]
    have hw : Odd w := Nat.odd_iff.mpr (by clear * - hshape; omega)
    exact triplingAgreement_of_lowerPhaseThirtyFour149SmallRationalCovered hp hW
      ⟨d, D, δ, u, t, 1, w, x, hδ, hM, hd, rfl, hu, ht, by simpa only [pow_one] using hR,
        hw, h9, hprotected, Or.inl ⟨rfl, hshape.symm⟩⟩ hbelow
  apply triplingAgreement_of_lowerPhaseThirtyFour149DepthOneWithBudget hp hW hδ hM hd hu ht hR hshape _ hbelow
  intro hprice
  by_cases heven : x % 4 = 0
  · exact triplingAgreement_of_fourDivisibleAdjacent hp hW heven hres hprice hbelow
  have hexact : x % 4 = 1 := by
    have hlt := Nat.mod_lt x (by decide : 0 < (4 : ℕ))
    clear * - hlt heven hlight
    omega
  rcases width149OutsideCharge_oddCases hexact with hodd | hgap
  · exact triplingAgreement_of_width149OddAdjacentCheckpoint hp hW hodd hres hprice hbelow
  · exact triplingAgreement_of_width149OddGapAdjacent hp hW hgap hres hprice hbelow

#print axioms triplingWidth149DepthOne_halfProtected
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneOutsideCharge

end CollatzConjecture
