import Collatz.Ledger.TriplingLowSecondaryWidthOne
import Collatz.Ledger.TriplingPositiveTailAlternate

namespace CollatzConjecture

set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

private theorem widthOneEvenSix_coordinates {q : ℕ} (hq : q % 1024 = 537) :
    (q - 1) / 4 = 134 + 256 * (q / 1024) ∧ (9 * q + 31) / 256 = 19 + 36 * (q / 1024) := by
  have h := Nat.mod_add_div q 1024
  rw [hq] at h
  constructor <;> omega

/-- At the even-six exit, one strict comparison settles the width-one pair. -/
theorem triplingAgreement_of_lowSecondaryWidthOneEvenSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t)
    (hw : w = 2 ^ h * t - 1) (hphase : (3 ^ h * t) % 1024 = 537)
    (hprice : W ((9 * (3 ^ h * t) + 31) / 256) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P w := by
  let q := 3 ^ h * t
  let z := (q - 1) / 4
  let c := (9 * q + 31) / 256
  change q % 1024 = 537 at hphase
  have ⟨hz, hc⟩ := widthOneEvenSix_coordinates hphase
  change z = 134 + 256 * (q / 1024) at hz
  change c = 19 + 36 * (q / 1024) at hc
  have hphase4 : q % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 4 ∣ 1024), hphase]
  have hzMod : z % 256 = 134 := by omega
  have hshape : 9 * z + 10 = 64 * c := by rw [hz, hc]; ring
  have hcMod : c % 9 = 1 := by omega
  apply (triplingAgreement_iff_lowSecondaryWidthOneGapTwo hp hh ht hw hphase4).mpr
  apply (triplingGapTwo_iff_evenSix hp hzMod hshape).mpr
  exact hbelow c (by omega) hcMod hprice

private theorem widthOneEvenSix_protected {c : ℕ} (h4 : c % 4 = 3) (h16 : c % 16 ≠ 15) :
    TriplingClockTwentyFiveReverseEntryProtected c := by
  have hc0 : c % 16 ≠ 0 := by
    intro h
    have hh := Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16)
    rw [h, h4] at hh
    contradiction
  have hc8 : c % 16 ≠ 8 := by
    intro h
    have hh := Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16)
    rw [h, h4] at hh
    contradiction
  have avoid {m r : ℕ} (hm : 16 ∣ m) (hr : c % 16 ≠ r % 16) : c % m ≠ r := by
    intro h
    apply hr
    rw [← h, Nat.mod_mod_of_dvd c hm]
  exact ⟨Or.inl (by omega), avoid (by decide) h16, avoid (by decide) h16,
    avoid (by decide) hc0, avoid (by decide) h16, avoid (by decide) hc8, avoid (by decide) h16⟩

/-- The even-six helper has a fixed ternary residue and a protected raw price
whenever its residue modulo sixteen avoids fifteen. -/
theorem triplingAgreement_of_lowSecondaryWidthOneProtectedEvenSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t) (hw : w = 2 ^ h * t - 1)
    (hphase : (3 ^ h * t) % 1024 = 537) (h16 : ((9 * (3 ^ h * t) + 31) / 256) % 16 ≠ 15)
    (hraw : (9 * (3 ^ h * t) + 31) / 256 < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P w := by
  let q := 3 ^ h * t
  let c := (9 * q + 31) / 256
  change q % 1024 = 537 at hphase
  have hc := (widthOneEvenSix_coordinates hphase).2
  change c = 19 + 36 * (q / 1024) at hc
  have h4 : c % 4 = 3 := by omega
  have hq3 : (3 : ℕ) ∣ q := (pow_dvd_pow 3 hh).trans (dvd_mul_right _ _)
  have hqMod := Nat.mod_eq_zero_of_dvd hq3
  have hqSplit := Nat.mod_add_div q 1024
  rw [hphase] at hqSplit
  have hj : q / 1024 % 3 = 0 := by omega
  have hc27 : c % 27 = 19 := by omega
  have hbad {r : ℕ} (hr : r % 27 ≠ 19) : c % 81 ≠ r := by
    intro h
    have hm := Nat.mod_mod_of_dvd c (by decide : 27 ∣ 81)
    rw [h, hc27] at hm
    exact hr hm
  have hWc := triplingClockTwentyFiveReverseEntry_weight hW
    (hbad (by decide : 1 % 27 ≠ 19)) (hbad (by decide : 64 % 27 ≠ 19))
    (widthOneEvenSix_protected h4 h16)
  apply triplingAgreement_of_lowSecondaryWidthOneEvenSix hp hh ht hw hphase ?_ hbelow
  change W c < W b
  rw [hWc]
  exact hraw.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

#print axioms triplingAgreement_of_lowSecondaryWidthOneEvenSix
#print axioms triplingAgreement_of_lowSecondaryWidthOneProtectedEvenSix

end CollatzConjecture
