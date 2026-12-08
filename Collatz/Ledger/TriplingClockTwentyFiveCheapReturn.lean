import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentyNineAffine

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def triplingClockTwentyFiveCheapEntry (v : ℕ) : ℕ := (2 * v + 1) / 9

def TriplingClockTwentyFiveCheapEntryProtected (v : ℕ) : Prop :=
  v % 4096 ≠ 947 ∧ v % 131072 ≠ 89011 ∧
    v % 549755813888 ≠ 549755813883 ∧ v % 549755813888 ≠ 549755813811

theorem triplingClockTwentyFiveCheapEntry_protectedOfFour {v : ℕ} (h : 4 ∣ 3 * v + 1) :
    TriplingClockTwentyFiveCheapEntryProtected v := by
  have hm := Nat.mod_eq_zero_of_dvd h
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem clock25CheapResidueEq {v : ℕ} (hres : v % 1694577218886 = 1576830288847) :
    v = 1576830288847 + 1694577218886 * (v / 1694577218886) := by
  rw [← hres]
  exact (Nat.mod_add_div v 1694577218886).symm

private theorem clock25CheapEntryEq {v : ℕ} (hres : v % 1694577218886 = 1576830288847) :
    9 * triplingClockTwentyFiveCheapEntry v = 2 * v + 1 := by
  have h9 : v % 9 = 4 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 1694577218886), hres]
  unfold triplingClockTwentyFiveCheapEntry
  omega

private theorem clock25CheapTranslateReserves {v c : ℕ} (hc : 9 * c = 2 * v + 1) :
    (c % 8192 = 2031 → v % 4096 = 947) ∧
    (c % 262144 = 194543 → v % 131072 = 89011) ∧
    (c % 1099511627776 = 1099511627775 → v % 549755813888 = 549755813883) ∧
    (c % 1099511627776 = 1099511627759 → v % 549755813888 = 549755813811) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> omega

theorem triplingClockTwentyFiveCheapEntry_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {v : ℕ} (hres : v % 1694577218886 = 1576830288847)
    (hguard : TriplingClockTwentyFiveCheapEntryProtected v) :
    W (triplingClockTwentyFiveCheapEntry v) = triplingClockTwentyFiveCheapEntry v := by
  let c := triplingClockTwentyFiveCheapEntry v
  change W c = c
  have hv := clock25CheapResidueEq hres
  have hc := clock25CheapEntryEq hres
  change 9 * c = 2 * v + 1 at hc
  have ho : v % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 1694577218886), hres]
  have h4 : c % 4 ≠ 1 := by omega
  have h16 : c % 16 ≠ 1 := by omega
  obtain ⟨he1, he2, he3, he4⟩ := clock25CheapTranslateReserves hc
  have h13 : c % 8192 ≠ 2031 := fun h => hguard.1 (he1 h)
  have hreserve : c % 262144 ≠ 194543 := fun h => hguard.2.1 (he2 h)
  have hzero : c % 1099511627776 ≠ 0 := by omega
  have height : c % 1099511627776 ≠ 1099511627768 := by omega
  have hminusOne : c % 1099511627776 ≠ 1099511627775 := fun h => hguard.2.2.1 (he3 h)
  have hminusSeventeen : c % 1099511627776 ≠ 1099511627759 := fun h => hguard.2.2.2 (he4 h)
  have hcform : c = 350406730855 + 376572715308 * (v / 1694577218886) := by
    rw [hv] at hc
    omega
  have hcTernary : c % 4782969 = 1638946 := by
    rw [hcform, Nat.add_mod, Nat.mul_mod]
    norm_num
  have hOne : c % 4782969 ≠ 1 := by rw [hcTernary]; decide
  have hSeventeen : c % 4782969 ≠ 4782952 := by rw [hcTernary]; decide
  have hunit : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h13, h16, hOne, hSeventeen, hminusSeventeen,
      hminusOne, hzero, height, ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hunit (Or.inl h4) hreserve) (by simpa only [hunit] using hW.1 c)

private def clock25CheapTailBudget : EarlySignedAffine := ⟨583352525360, 626913312768⟩

private theorem clock25CheapTailChecked :
    earlySignedCheck clock25CheapTailBudget ⟨27344649628, 29386561536⟩ 0 (12, 11)
      ⟨525610096283, 564859072962⟩
      [⟨583352525359, 17, 8, 0, true, 1, 17, false⟩,
       ⟨291676262680, 16, 8, 0, true, 6, 5, false⟩,
       ⟨18229766419, 12, 8, 0, true, 16, 12, false⟩] = true := by decide

/-- The suffix replaces the expensive second comparison by two protected
ones. Its strict raw price is exactly the largest new helper. -/
theorem triplingAgreement_of_clockTwentyFiveCheapTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1694577218886 = 1576830288847)
    (hprice : (65536 * v - 106219) / 177147 < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P ((v + 2) / 3) := by
  let j := v / 1694577218886
  have hv : v = 1576830288847 + 1694577218886 * j := clock25CheapResidueEq hres
  have hbig : (65536 * v - 106219) / 177147 = 583352525359 + 626913312768 * j := by
    have h : 65536 * v = 106219 + 177147 * (583352525359 + 626913312768 * j) := by rw [hv]; ring
    rw [h, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 177147)]
  have hfund : clock25CheapTailBudget.value j ≤ b := by
    change 583352525360 + 626913312768 * j ≤ b
    rw [hbig] at hprice
    omega
  have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 = 27344649628 + 29386561536 * j := by
    rw [show 104444 + 2 ^ 10 * v = 3 ^ 10 * (27344649628 + 29386561536 * j) by rw [hv]; ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hX : (v + 2) / 3 = 525610096283 + 564859072962 * j := by
    rw [show v + 2 = 3 * (525610096283 + 564859072962 * j) by rw [hv]; ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have hpath := earlySignedCheck_sound hp hW clock25CheapTailChecked j hfund hbelow
  change P (525610096283 + 564859072962 * j) ↔ P (27344649628 + 29386561536 * j) at hpath
  rw [hF, hX]
  exact hpath.symm

/-- A cheap admissible reverse entry and the shared suffix join the
entire forced cofactor progression at allowance three eighths of v. -/
theorem triplingAgreement_of_clockTwentyFiveCheapCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1694577218886 = 1576830288847) (hprice : 3 * v ≤ 8 * b)
    (hguard : TriplingClockTwentyFiveCheapEntryProtected v)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let c := triplingClockTwentyFiveCheapEntry v
  have hc : 9 * c = 2 * v + 1 := clock25CheapEntryEq hres
  have hcpos : 0 < c := by omega
  have h81 : v % 81 = 4 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 81 ∣ 1694577218886), hres]
  have hcmod : c % 9 = 1 := by omega
  have hco : ¬ Even c := by rw [Nat.even_iff]; omega
  have hweight : W c = c := triplingClockTwentyFiveCheapEntry_weight hW hres hguard
  have hvpos : 0 < v := by have := Nat.mod_le v 1694577218886; omega
  have hcsmall : c < b := by omega
  have hcpay : W c < W b := by
    rw [hweight]
    exact hcsmall.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hleft : P ((v + 2) / 3) ↔ P c := by
    have he : shortcutStep c = (v + 2) / 3 := by
      rw [shortcutStep, ite_eq_right hco]
      omega
    rewrite [← he]
    exact (hp c).symm
  have hright : P (9 * c - 1) ↔ P v := by
    rw [show 9 * c - 1 = 2 * v by omega]
    exact (hp (2 * v)).trans (Iff.of_eq (congrArg P (shortcutFork_halvings 1 v)))
  have htail : (65536 * v - 106219) / 177147 < b := by omega
  exact (triplingAgreement_of_clockTwentyFiveCheapTail hp hW hres htail hbelow).trans
    (hleft.trans ((hbelow c hcpos hcmod hcpay).trans hright))

theorem triplingAgreement_of_clockTwentyFiveCheapDeep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hmax : D ≤ 42)
    (hD : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v)
    (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1) (hprice : 3 * v ≤ 8 * (2 ^ d * u))
    (hguard : TriplingClockTwentyFiveCheapEntryProtected v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 1694577218886 = 1576830288847 :=
    triplingUpperCofactorResidue (m := 25) (r := 1576830288847) hDlo
      (by decide) hshape hv (by decide)
  have hpath := triplingAgreement_of_clockTwentyFiveCheapCofactor hp hW hres hprice hguard hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hmax hD (by decide) hshape hadm hpath hbelow

private theorem clock25CheapPhaseCoefficient : ∀ D : Fin 42,
    (D.val ≤ 40 → 3 * 3 ^ D.val ≤ 8 * 2 ^ (D.val - 3 + 25)) ∧
      3 * 3 ^ D.val ≤ 8 * 2 ^ (D.val - 2 + 25) := by decide

theorem triplingClockTwentyFiveCheapBudget_of_profile {d D u v : ℕ} (hhi : D ≤ 41)
    (hD : D = d + 2 ∨ D = d + 3) (hfit : D ≤ 40 ∨ D = d + 2)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) : 3 * v ≤ 8 * (2 ^ d * u) := by
  have hm : (D ≤ 40 → 3 * 3 ^ D ≤ 8 * 2 ^ (D - 3 + 25)) ∧
      3 * 3 ^ D ≤ 8 * 2 ^ (D - 2 + 25) := clock25CheapPhaseCoefficient ⟨D, by omega⟩
  have hcoeff : 3 * 3 ^ D ≤ 8 * 2 ^ (d + 25) := by
    rcases hfit with h40 | h2
    · exact (hm.1 h40).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (by omega : D - 3 + 25 ≤ d + 25)))
    · simpa only [show D - 2 = d by omega] using hm.2
  have hb : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 25) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    _ = (3 * 3 ^ D) * v := by ring
    _ ≤ (8 * 2 ^ (d + 25)) * v := Nat.mul_le_mul_right _ hcoeff
    _ ≤ _ := by
      rw [show 3 ^ D * (8 * (2 ^ d * u)) = 8 * (3 ^ D * (2 ^ d * u)) by ring,
        hb, mul_add, ← mul_assoc]
      exact Nat.le_add_left _ _

#print axioms triplingClockTwentyFiveCheapEntry_protectedOfFour
#print axioms triplingClockTwentyFiveCheapEntry_weight
#print axioms triplingAgreement_of_clockTwentyFiveCheapTail
#print axioms triplingAgreement_of_clockTwentyFiveCheapCofactor
#print axioms triplingAgreement_of_clockTwentyFiveCheapDeep
#print axioms triplingClockTwentyFiveCheapBudget_of_profile

end CollatzConjecture
