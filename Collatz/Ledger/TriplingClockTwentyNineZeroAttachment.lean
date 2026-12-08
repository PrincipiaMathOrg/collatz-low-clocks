import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentyNineAffine

namespace CollatzConjecture

set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

private theorem clock29ZeroAttachmentChecked :
    earlySignedCheck ⟨374448167, 430467210⟩ ⟨149779267, 172186884⟩ 0 (9, 0)
      ⟨41558428, 47775744⟩
      [⟨41558428, 16, 0, 0, false, 0, 0, false⟩,
       ⟨7396507, 4, 6, 0, false, 13, 1, false⟩,
       ⟨315584299, 11, 5, 0, false, 4, 11, false⟩] = true := by decide

/-- The two rational comparisons from the eighteen-bit entry reach a
dyadic successor of the target's zero attachment. The exact certificate
checks all three prices and joins for the entire odd phase-three class. -/
theorem triplingClock29_zeroAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 172186884 = 149779267) (hraw : 5 * v / 2 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((104444 + 2 ^ 14 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 172186884
  have hv : v = 149779267 + 172186884 * j := by
    rw [← hres]
    exact (Nat.mod_add_div v 172186884).symm
  have he : (104444 + 2 ^ 14 * v) / 3 ^ 10 = 41558428 + 47775744 * j := by
    rw [hv]
    norm_num
    omega
  have hbound : (⟨374448167, 430467210⟩ : EarlySignedAffine).value j ≤ b := by
    change 374448167 + 430467210 * j ≤ b
    rw [hv] at hraw
    omega
  have h := earlySignedCheck_sound hp hW clock29ZeroAttachmentChecked j hbound hbelow
  change P (41558428 + 47775744 * j) ↔ P (149779267 + 172186884 * j) at h
  rwa [← hv, ← he] at h

/-- Every deep clock-29 cofactor with zero secondary depth has the zero
attachment. The eighteen-bit drop can pay through either ternary charge. -/
theorem triplingAgreement_of_clockTwentyNineZeroAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hv4 : v % 4 = 3)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : Nat.ModEq (2 * 3 ^ 16) v 149779267 :=
    triplingUpperCofactorResidue (m := 16) (r := 149779267) (by omega) (by decide) hshape hv (by decide)
  have hternary := hres.of_dvd (by decide : 3 ^ 16 ∣ 2 * 3 ^ 16)
  have hbinary : Nat.ModEq 4 v 149779267 := hv4
  have hv'' : v % 172186884 = 149779267 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 (3 ^ 16))).mp ⟨hbinary, hternary⟩
  have hbudget := triplingUpperCofactor_budget_of_topProfile (A := 5) (B := 2) hmax hD hshape (by decide)
  have hconnect := triplingClock29_zeroAttachment hp hW hv'' (by omega) hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hmax hD (by decide) hshape hadm hconnect hbelow

def TriplingClockTwentyNineZeroAttachmentCovered (b : ℕ) : Prop :=
  b % 9 = 1 ∧ ∃ d D u v : ℕ, b = 2 ^ d * u ∧ 19 ≤ d ∧ D ≤ 42 ∧
    (D = d + 2 ∨ D = d + 3) ∧ 3 ^ D * u = 1 + 2 ^ 29 * v ∧ Odd v ∧ v % 4 = 3

theorem triplingAgreement_of_clockTwentyNineZeroAttachmentCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwentyNineZeroAttachmentCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hadm, d, D, u, v, rfl, hd, hmax, hD, hshape, hv, hv4⟩ := h
  exact triplingAgreement_of_clockTwentyNineZeroAttachment hp hW hd hmax hD hshape hv hv4 hadm hbelow

#print axioms triplingClock29_zeroAttachment
#print axioms triplingAgreement_of_clockTwentyNineZeroAttachment
#print axioms triplingAgreement_of_clockTwentyNineZeroAttachmentCovered

end CollatzConjecture
