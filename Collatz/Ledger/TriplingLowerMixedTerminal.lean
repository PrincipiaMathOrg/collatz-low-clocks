import Collatz.Ledger.TriplingLowerPositiveCofactor

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 700

private theorem lowerMixedTerminal_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Any upper checkpoint in the funded mixed phase window can finish the lower return. -/
theorem triplingAgreement_of_lowerMixedCheckpoint {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d δ s u t j e : ℕ} (hδ : δ ≤ 1) (hs : 5 * δ ≤ s) (hu : u = 3 ^ δ + 2 ^ s * t)
    (ht : Odd t) (hi : 13 ≤ (s - 5 * δ) / 2 + 2 * δ - 1) (hj : 13 ≤ j) (he : e ≤ 1)
    (hprice : triplingPositiveMixedProxy (max ((s - 5 * δ) / 2 + 2 * δ - 1) j) t < 2 ^ d * u)
    (hupper : P (9 * (2 ^ d * u) - 1) ↔ P (triplingMixedPhaseLabel t j e))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let x := s - 5 * δ
  let i := x / 2 + 2 * δ - 1
  have hleft : shortcutStep^[5 * δ] u = 1 + 2 ^ x * (3 ^ (2 * δ) * t) := by
    have hsmall : shortcutStep^[5 * δ] (3 ^ δ) = 1 ∧ shortcutSlope (5 * δ) (3 ^ δ) = 3 ^ (2 * δ) := by
      rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
    rw [hu, show s = 5 * δ + x by dsimp [x]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, hsmall.1, hsmall.2]
    ring
  have hL := (lowerMixedTerminal_label hp hleft).trans
    (triplingRationalBridgePhase hp (i := i) ht (by dsimp [i, x]; omega))
  have hwindow := triplingPositive_protectedPhaseWindow hp hW (i := i) (j := j) (e := x % 2) (f := e)
    hi hj (by omega) he ht hprice hbelow
  exact (lowerMixedTerminal_label hp (shortcutFork_halvings d u)).trans
    (hL.trans (hwindow.trans hupper.symm))

private def lowerMixedTerminalDepth (M : ℕ) : ℕ := if M = 32 then 7 else 3

private def lowerMixedTerminalSeed (M : ℕ) : ℕ := (3 ^ M - 1) / 2 ^ lowerMixedTerminalDepth M

private def lowerMixedTerminalStart (δ : ℕ) : TriplingLowerAffineForm :=
  ⟨173132, 2 ^ 18 * 3 ^ (93 - δ)⟩

private def lowerMixedTerminalFinish (δ : ℕ) : TriplingLowerAffineForm := ⟨2, 3 ^ (94 - δ)⟩

private def lowerMixedTerminalPath (δ : ℕ) : List TriplingLowerAffineStep :=
  [⟨⟨192151, 2 ^ 34 * 3 ^ (83 - δ)⟩, true, 0, 16, false⟩]

private theorem lowerMixedTerminal_reference {M : ℕ} (hM : M = 26 ∨ M = 30 ∨ M = 32) :
    2 ≤ lowerMixedTerminalDepth M ∧ lowerMixedTerminalDepth M ≤ 7 ∧
    3 ^ M = 1 + 2 ^ lowerMixedTerminalDepth M * lowerMixedTerminalSeed M ∧
    shortcutStep^[130 - lowerMixedTerminalDepth M] (lowerMixedTerminalSeed M) = 173132 ∧
    shortcutSlope (130 - lowerMixedTerminalDepth M) (lowerMixedTerminalSeed M) = 3 ^ (93 - M) := by
  rcases hM with rfl | rfl | rfl <;> decide

private theorem lowerMixedTerminal_valid {M δ : ℕ} (hM : M = 26 ∨ M = 30 ∨ M = 32) (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (148 + (M - (3 + δ)))) (lowerMixedTerminalFinish δ) 34 0
      (lowerMixedTerminalStart δ) (lowerMixedTerminalPath δ) = true ∧
    triplingPositiveMixedProxy (92 - δ) 1 < 2 ^ (148 + (M - (3 + δ))) := by
  rcases hM with rfl | rfl | rfl <;> rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

/-- In phases 26, 30 and 32 the odd predecessor is already an affordable mixed-phase endpoint. -/
theorem triplingAgreement_of_lowerPositiveCofactor148MixedTerminal {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D δ u t : ℕ} (hd : D = d + 2 ∨ D = d + 3) (hδ : δ ≤ 1)
    (hM : D + δ = 26 ∨ D + δ = 30 ∨ D + δ = 32)
    (hu : u = 3 ^ δ + 2 ^ 148 * t) (ht : Odd t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let M := D + δ
  let a := lowerMixedTerminalDepth M
  let c := 130 - a
  let r := lowerMixedTerminalSeed M
  let v := r + 2 ^ (148 - a) * (3 ^ D * t)
  have hM' : M = 26 ∨ M = 30 ∨ M = 32 := hM
  obtain ⟨ha, ha7, hfactor, hstate, hsl⟩ := lowerMixedTerminal_reference hM'
  have hshape : 3 ^ D * u = 1 + 2 ^ a * v := by
    rw [hu, mul_add, ← pow_add, hfactor]
    dsimp only [v]
    rw [show (2 : ℕ) ^ 148 = 2 ^ a * 2 ^ (148 - a) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  have hn := triplingUpperHalving_upperLabel hp (by rw [hu]; positivity) ha hd hshape
  have hstate' : shortcutStep^[c] r = 173132 := hstate
  have hsl' : shortcutSlope c r = 3 ^ (93 - M) := hsl
  have hlift : shortcutStep^[c] v = (lowerMixedTerminalStart δ).value t := by
    dsimp only [v, lowerMixedTerminalStart, TriplingLowerAffineForm.value]
    rw [show 148 - a = c + 18 by dsimp [c]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, hstate', hsl', show 93 - δ = (93 - M) + D by dsimp [M]; omega, pow_add]
    ring
  have hbudget : 2 ^ (148 + (M - (3 + δ))) * t ≤ 2 ^ d * u :=
    triplingLowerCofactor_precisionBudget (M := M) (by dsimp [M]; omega) hu
  obtain ⟨hvalid, hproxy1⟩ := lowerMixedTerminal_valid hM' hδ
  have hfinish : (lowerMixedTerminalFinish δ).value t = triplingMixedPhaseLabel t (92 - δ) 1 := by
    simp [lowerMixedTerminalFinish, TriplingLowerAffineForm.value, triplingMixedPhaseLabel,
      show 92 - δ + 2 = 94 - δ by omega]
  have htail := (lowerMixedTerminal_label hp hlift).trans
    (triplingLowerAffinePath_labels hp hW hvalid ht.pos hbudget hbelow)
  rw [hfinish] at htail
  have hproxy : triplingPositiveMixedProxy (92 - δ) t < 2 ^ d * u := by
    have hscaled : triplingPositiveMixedProxy (92 - δ) t ≤ triplingPositiveMixedProxy (92 - δ) 1 * t := by
      simp only [triplingPositiveMixedProxy, mul_one, add_mul, mul_assoc]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 172 ht.pos) _
    exact hscaled.trans_lt ((Nat.mul_lt_mul_of_pos_right hproxy1 ht.pos).trans_le hbudget)
  have hmax : max ((148 - 5 * δ) / 2 + 2 * δ - 1) (92 - δ) = 92 - δ := by omega
  exact triplingAgreement_of_lowerMixedCheckpoint hp hW hδ (by omega) hu ht (by omega) (by omega)
    (by decide) (by rwa [hmax]) (hn.trans htail) hbelow

/-- The odd terminal return fills all three previously excluded non-34 profiles at width 148. -/
def TriplingLowerPositiveCofactor148MixedTerminalCovered (b : ℕ) : Prop :=
  ∃ d D δ u t : ℕ, δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧
    (D + δ = 26 ∨ D + δ = 30 ∨ D + δ = 32) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 148 * t ∧ Odd t

theorem triplingAgreement_of_lowerPositiveCofactor148MixedTerminalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveCofactor148MixedTerminalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, hδ, hd, hM, rfl, hu, ht⟩ := hc
  exact triplingAgreement_of_lowerPositiveCofactor148MixedTerminal hp hW hd hδ hM hu ht hbelow

#print axioms triplingAgreement_of_lowerMixedCheckpoint
#print axioms triplingAgreement_of_lowerPositiveCofactor148MixedTerminal
#print axioms triplingAgreement_of_lowerPositiveCofactor148MixedTerminalCovered

end CollatzConjecture
