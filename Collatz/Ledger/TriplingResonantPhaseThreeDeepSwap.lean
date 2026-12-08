import Collatz.Ledger.TriplingResonantPhaseThree
import Collatz.Ledger.TriplingG2G4OddRun

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 600

private theorem deepPhaseSwapLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x z n : ℕ} (h : shortcutStep^[n] x = z) : P x ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem deepPhaseSwapOne {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {H p j : ℕ} (hj : 0 < j) :
    P ((TriplingSignedLift.mk 1 H p).value j) ↔ P (3 ^ (H + p) * j - 1) := by
  exact deepPhaseSwapLabel hp (by
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_add, mul_assoc] using
      adaptive_odd_shift H (3 ^ p * j) (by positivity))

private theorem deepPhaseSwapProtect {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {a : ℕ}
    (h32 : a % 32 = 11) (h81 : a % 81 = 28) : W a = a := by
  have hav {m r : ℕ} (hd : 32 ∣ m) (hr : r % 32 ≠ 11) : a % m ≠ r := by
    intro h
    rw [← Nat.mod_mod_of_dvd a hd, h] at h32
    exact hr h32
  have htern {r : ℕ} (hr : r % 81 ≠ 28) : a % 4782969 ≠ r := by
    intro h
    rw [← Nat.mod_mod_of_dvd a (by decide : 81 ∣ 4782969), h] at h81
    exact hr h81
  have h4 : a % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 4 ∣ 32), h32]; decide
  have h16 : a % 16 ≠ 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 16 ∣ 32), h32]; decide
  have hlight : extendedTriplingWeight a = a := by
    simp only [extendedTriplingWeight, h16,
      hav (by decide : 32 ∣ 8192) (by decide : 2031 % 32 ≠ 11),
      hav (by decide : 32 ∣ 1099511627776) (by decide : 1099511627759 % 32 ≠ 11),
      hav (by decide : 32 ∣ 1099511627776) (by decide : 1099511627768 % 32 ≠ 11),
      hav (by decide : 32 ∣ 1099511627776) (by decide : 1099511627775 % 32 ≠ 11),
      hav (by decide : 32 ∣ 1099511627776) (by decide : 0 % 32 ≠ 11),
      htern (by decide : 1 % 81 ≠ 28), htern (by decide : 4782952 % 81 ≠ 28), ite_false, one_mul]
  exact le_antisymm
    (hW.2.2 a hlight (Or.inl h4) (hav (by decide : 32 ∣ 262144) (by decide : 194543 % 32 ≠ 11)))
    ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem deepPhaseSwapZeroBudget {j : ℕ} (hj : 0 < j) :
    let b := (2 : ℕ) ^ 45 * j - 61
    let a := (2 : ℕ) ^ 37 * 3 ^ 5 * j - 53
    0 < a ∧ a % 32 = 11 ∧ a % 81 = 28 ∧ a < b ∧ 1458 * 2 ^ 34 * j < b := by
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The whole charged depth-zero minus-seventeen inverse class uses a swapped
protected comparison and one negative-one edge. -/
theorem triplingAgreement_of_resonantPhaseThreeDeepSwapZero {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {j : ℕ} (hj : 0 < j) (hbelow : TriplingAgreementBelowWith W P (2 ^ 45 * j - 61)) :
    P (2 ^ 45 * j - 61) ↔ P (9 * (2 ^ 45 * j - 61) - 1) := by
  let b := (2 : ℕ) ^ 45 * j - 61
  let t := (2 : ℕ) ^ 40 * j - 2
  let C : TriplingSignedLift := ⟨17, 40, 2⟩
  let A : TriplingSignedLift := ⟨53, 37, 5⟩
  let Z : TriplingSignedLift := ⟨17, 18, 16⟩
  have hb : 2 ^ 0 * (3 + 32 * t) = b := by dsimp only [b, t]; omega
  have hc : C.value j = 1 + 9 * t := by
    change 2 ^ 40 * 3 ^ 2 * j - 17 = 1 + 9 * (2 ^ 40 * j - 2)
    omega
  have hLProf : TriplingSignedLanding C Z 22 14 := by
    change TriplingSignedLanding ⟨17, 40, 2⟩ ⟨17, 18, 16⟩ 22 14
    decide
  have hRProf : TriplingSignedLanding A.upper Z 19 9 := by
    change TriplingSignedLanding (TriplingSignedLift.mk 53 37 5).upper ⟨17, 18, 16⟩ 19 9
    decide
  have hCProf : TriplingSignedLanding C.upper ⟨1, 28, 7⟩ 12 3 := by
    change TriplingSignedLanding (TriplingSignedLift.mk 17 40 2).upper ⟨1, 28, 7⟩ 12 3
    decide
  have hAProf : TriplingSignedLanding A ⟨1, 25, 9⟩ 12 4 := by
    change TriplingSignedLanding ⟨53, 37, 5⟩ ⟨1, 25, 9⟩ 12 4
    decide
  have hSwap := (deepPhaseSwapLabel hp (triplingSignedLanding_replay hLProf hj)).trans
    (deepPhaseSwapLabel hp (triplingSignedLanding_replay hRProf hj)).symm
  have hA := (deepPhaseSwapLabel hp (triplingSignedLanding_replay hAProf hj)).trans
    (deepPhaseSwapOne hp (H := 25) (p := 9) hj)
  have hC := (deepPhaseSwapLabel hp (triplingSignedLanding_replay hCProf hj)).trans
    (deepPhaseSwapOne hp (H := 28) (p := 7) hj)
  rw [A.upper_value, hc] at hSwap
  rw [C.upper_value, hc] at hC
  obtain ⟨ha, h32, h81, hs, he⟩ := deepPhaseSwapZeroBudget hj
  change 0 < A.value j at ha
  change A.value j % 32 = 11 at h32
  change A.value j % 81 = 28 at h81
  change A.value j < b at hs
  have hmod : A.value j % 9 = 1 := by rw [← Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81), h81]
  have hprice : W (A.value j) < W b := by
    rw [deepPhaseSwapProtect hW h32 h81]
    exact hs.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))
  have hpaid := hbelow (A.value j) ha hmod hprice
  have hWin := triplingNegativePhase_lightWindow hp hW (b := b) (i := 34) (j := 35)
    (by decide) hj (Or.inr ⟨by decide, he⟩) hbelow
  obtain ⟨hlo, hup⟩ := triplingResonantPhaseThree_labels hp (d := 0) (Or.inl rfl) t
  rw [hb] at hlo hup
  exact hlo.trans (hSwap.trans (hpaid.symm.trans (hA.trans (hWin.trans (hup.trans hC).symm))))

private theorem deepPhaseSwapOneBudget {j : ℕ} (hj : 0 < j) :
    let b := 3 * (2 : ℕ) ^ 46 * j - 122
    2 ^ 34 * 3 ^ 8 * j < b ∧ 1458 * 2 ^ 35 * j < b := by
  dsimp only
  exact ⟨by omega, by omega⟩

/-- The whole charged depth-one minus-seventeen inverse class uses the
protected minus-sixty-two mixer and four negative-one edges. -/
theorem triplingAgreement_of_resonantPhaseThreeDeepSwapOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {j : ℕ} (hj : 0 < j) (hbelow : TriplingAgreementBelowWith W P (3 * 2 ^ 46 * j - 122)) :
    P (3 * 2 ^ 46 * j - 122) ↔ P (9 * (3 * 2 ^ 46 * j - 122) - 1) := by
  let b := 3 * (2 : ℕ) ^ 46 * j - 122
  let t := 3 * (2 : ℕ) ^ 40 * j - 2
  let C : TriplingSignedLift := ⟨17, 40, 3⟩
  have hb : 2 ^ 1 * (3 + 32 * t) = b := by dsimp only [b, t]; omega
  have hc : C.value j = 1 + 9 * t := by
    change 2 ^ 40 * 3 ^ 3 * j - 17 = 1 + 9 * (3 * 2 ^ 40 * j - 2)
    omega
  have hLProf : TriplingSignedLanding C ⟨17, 29, 10⟩ 11 7 := by
    change TriplingSignedLanding ⟨17, 40, 3⟩ ⟨17, 29, 10⟩ 11 7
    decide
  have hRProf : TriplingSignedLanding C.upper ⟨1, 28, 8⟩ 12 3 := by
    change TriplingSignedLanding (TriplingSignedLift.mk 17 40 3).upper ⟨1, 28, 8⟩ 12 3
    decide
  have hL := deepPhaseSwapLabel hp (triplingSignedLanding_replay hLProf hj)
  have hR := (deepPhaseSwapLabel hp (triplingSignedLanding_replay hRProf hj)).trans
    (deepPhaseSwapOne hp (H := 28) (p := 8) hj)
  rw [hc] at hL
  rw [C.upper_value, hc] at hR
  obtain ⟨hm, he⟩ := deepPhaseSwapOneBudget hj
  have hMix := triplingOddRunMixer_link hp hW triplingOddRunMixerSeventeen (b := b) (h := 34) (p := 8)
    (by decide) (by decide) hj (by decide) (by decide) hm hbelow
  have hWin := triplingNegativePhase_lightWindow hp hW (b := b) (i := 32) (j := 36)
    (by decide) hj (Or.inr ⟨by decide, he⟩) hbelow
  obtain ⟨hlo, hup⟩ := triplingResonantPhaseThree_labels hp (d := 1) (Or.inr rfl) t
  rw [hb] at hlo hup
  exact hlo.trans (hL.trans (hMix.trans (hWin.trans (hup.trans hR).symm)))

/-- At either phase-three depth, the first inverse is in the entire old
minus-seventeen deep charge class. -/
def TriplingResonantPhaseThreeDeepSwapCovered (b : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ (b = 2 ^ 45 * j - 61 ∨ b = 3 * 2 ^ 46 * j - 122)

theorem triplingAgreement_of_resonantPhaseThreeDeepSwapCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hcovered : TriplingResonantPhaseThreeDeepSwapCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨j, hj, rfl | rfl⟩ := hcovered
  · exact triplingAgreement_of_resonantPhaseThreeDeepSwapZero hp hW hj hbelow
  · exact triplingAgreement_of_resonantPhaseThreeDeepSwapOne hp hW hj hbelow

#print axioms triplingAgreement_of_resonantPhaseThreeDeepSwapZero
#print axioms triplingAgreement_of_resonantPhaseThreeDeepSwapOne
#print axioms triplingAgreement_of_resonantPhaseThreeDeepSwapCovered

end CollatzConjecture
