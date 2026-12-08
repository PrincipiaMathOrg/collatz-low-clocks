import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneMinusEight

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

private theorem width149OddGap_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y k : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem width149OddGap_checked :
    triplingFundedAffineCheck ⟨38840, 2125764⟩ ⟨87392, 4782969⟩ (3, 0) ⟨9710, 531441⟩
      [⟨⟨4546, 248832⟩, true, false, 0, 10⟩,
       ⟨⟨12124, 663552⟩, false, false, 4, 7⟩,
       ⟨⟨25894, 1417176⟩, false, false, 10, 0⟩] = true := by decide

/-- All binary residues share the same three protected comparisons at the
forced ternary precision. -/
theorem triplingAgreement_of_width149OddGapTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hx : x % 531441 = 9710) (hbudget : 4 * x ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x + 2) := by
  let j := x / 531441
  have he : x = 9710 + 531441 * j := by rw [← hx]; exact (Nat.mod_add_div x 531441).symm
  have hfund : (⟨38840, 2125764⟩ : EarlySignedAffine).value j ≤ b := by
    change 38840 + 2125764 * j ≤ b
    omega
  have h := triplingAgreement_of_fundedAffineCheck hp hW width149OddGap_checked hfund hbelow
  change P (9710 + 531441 * j) ↔ P (87392 + 4782969 * j) at h
  have htarget : 87392 + 4782969 * j = 9 * x + 2 := by rw [he]; ring
  rwa [← he, htarget] at h

/-- An odd adjacent pair on the depth-one ternary progression either merges
directly or lands on the common ternary gap-two progression. -/
theorem triplingAgreement_of_width149OddGapAdjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b X : ℕ} (hb : X % 16 = 5) (hres : X % 177147 = 103573)
    (hbudget : 2 * X ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P X ↔ P (X + 1) := by
  have hm : X % 32 % 16 = 5 := (Nat.mod_mod_of_dvd X (by decide : 16 ∣ 32)).trans hb
  have hcases : X % 32 = 5 ∨ X % 32 = 21 := by
    have hlt := Nat.mod_lt X (by decide : 0 < (32 : ℕ))
    clear * - hm hlt
    generalize X % 32 = r at hm hlt ⊢
    omega
  let j := X / 32
  rcases hcases with h5 | h21
  · have he : X = 5 + 32 * j := by rw [← h5]; exact (Nat.mod_add_div X 32).symm
    have hl : shortcutStep^[5] X = 2 + 9 * j := by
      rw [he, show (32 : ℕ) = 2 ^ 5 by decide, shortcutIterate_add_pow]
      rw [show shortcutStep^[5] 5 = 2 by decide, show shortcutSlope 5 5 = 9 by decide]
    have hr : shortcutStep^[5] (X + 1) = 2 + 9 * j := by
      rw [show X + 1 = 6 + 2 ^ 5 * j by rw [he]; ring, shortcutIterate_add_pow]
      rw [show shortcutStep^[5] 6 = 2 by decide, show shortcutSlope 5 6 = 9 by decide]
    exact (width149OddGap_label hp hl).trans (width149OddGap_label hp hr).symm
  · have he : X = 21 + 32 * j := by rw [← h21]; exact (Nat.mod_add_div X 32).symm
    let x := 2 + 3 * j
    have hshape : 32 * x = 3 * X + 1 := by dsimp only [x]; rw [he]; ring
    have hxEq : X = 103573 + 177147 * (X / 177147) := by
      rw [← hres]
      exact (Nat.mod_add_div X 177147).symm
    have hwide : 32 * x = 32 * 9710 + 531441 * (X / 177147) := by
      rw [hshape]
      calc
        _ = 3 * (103573 + 177147 * (X / 177147)) + 1 := by nth_rw 1 [hxEq]
        _ = _ := by ring
    have hmod : Nat.ModEq 531441 (32 * x) (32 * 9710) := by
      change (32 * x) % 531441 = _
      rw [hwide, Nat.add_mul_mod_self_left]
    have hx : x % 531441 = 9710 :=
      hmod.cancel_left_of_coprime (by decide : Nat.Coprime 531441 32)
    have hprice : 4 * x ≤ b := by clear * - hshape hbudget; omega
    have hl : shortcutStep^[5] X = x := by
      rw [he, show (32 : ℕ) = 2 ^ 5 by decide, shortcutIterate_add_pow]
      rw [show shortcutStep^[5] 21 = 2 by decide, show shortcutSlope 5 21 = 3 by decide]
    have hr : shortcutStep^[5] (X + 1) = 9 * x + 2 := by
      rw [show X + 1 = 22 + 2 ^ 5 * j by rw [he]; ring, shortcutIterate_add_pow]
      rw [show shortcutStep^[5] 22 = 20 by decide, show shortcutSlope 5 22 = 27 by decide]
      dsimp only [x]
      ring
    exact (width149OddGap_label hp hl).trans
      ((triplingAgreement_of_width149OddGapTwo hp hW hx hprice hbelow).trans (width149OddGap_label hp hr).symm)

def TriplingLowerPhaseThirtyFour149DepthOneOddGapCovered (b : ℕ) : Prop :=
  ∃ d D δ u t w x : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧ 3 * w = 2 * x + 1 ∧ x % 16 = 5

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneOddGapCovered
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hc : TriplingLowerPhaseThirtyFour149DepthOneOddGapCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, w, x, hδ, hM, hd, rfl, hu, ht, hR, hshape, hbin⟩ := hc
  apply triplingAgreement_of_lowerPhaseThirtyFour149DepthOneWithBudget hp hW hδ hM hd hu ht hR hshape _ hbelow
  intro hprice
  exact triplingAgreement_of_width149OddGapAdjacent hp hW hbin
    (triplingLowerPhaseThirtyFour149_minusEightResidue hδ hR hshape) hprice hbelow

#print axioms triplingAgreement_of_width149OddGapTwo
#print axioms triplingAgreement_of_width149OddGapAdjacent
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneOddGapCovered

end CollatzConjecture
