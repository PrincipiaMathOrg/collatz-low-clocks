import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow
import Collatz.Ledger.TriplingClockTwentyNineAffine
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneAdjacentDescent

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private def clock25CenterEightBase : EarlySignedAffine := ⟨43726, 1594323⟩
private def clock25CenterEightTarget : EarlySignedAffine := ⟨10625297, 387420489⟩
private def clock25CenterEightPrice : EarlySignedAffine := ⟨349808, 12754584⟩
private def clock25CenterEightOne : EarlySignedAffine := ⟨77734, 2834352⟩
private def clock25CenterEightTwo : EarlySignedAffine := ⟨349804, 12754584⟩
private def clock25CenterEightNearLeft : EarlySignedAffine := ⟨131176, 4782969⟩
private def clock25CenterEightNearRight : EarlySignedAffine := ⟨131177, 4782969⟩
private def clock25CenterEightFarLeft : EarlySignedAffine := ⟨7083530, 258280326⟩
private def clock25CenterEightFarRight : EarlySignedAffine := ⟨7083531, 258280326⟩

private theorem clock25CenterEightNearChecked :
    triplingFundedAffineCheck clock25CenterEightPrice clock25CenterEightNearLeft (4, 0)
      clock25CenterEightBase [⟨clock25CenterEightOne, false, false, 0, 4⟩] = true := by decide

private theorem clock25CenterEightFarChecked :
    triplingFundedAffineCheck clock25CenterEightPrice clock25CenterEightFarLeft (2, 0)
      clock25CenterEightNearRight [⟨clock25CenterEightTwo, false, false, 0, 3⟩] = true := by decide

private theorem clock25CenterEightLastChecked :
    earlySignedCheck clock25CenterEightPrice clock25CenterEightTarget 0 (1, 0)
      clock25CenterEightFarRight [] = true := by decide

/-- Two protected helpers make both adjacent contacts throughout the ternary
progression. The ordinary joins use no additional binary precision. -/
theorem triplingClock25_centerEightAdjacentContacts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b q : ℕ} (hres : q % 1594323 = 43726) (hprice : 8 * q ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P q ↔ P (3 * q - 2)) ∧ (P (3 * q - 1) ↔ P (162 * q - 82)) ∧
      (P (162 * q - 81) ↔ P (243 * q - 121)) := by
  let j := q / 1594323
  have hq : q = 43726 + 1594323 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hb : clock25CenterEightPrice.value j ≤ b := by
    change 349808 + 12754584 * j ≤ b
    rw [hq] at hprice
    omega
  have hfirst := triplingAgreement_of_fundedAffineCheck hp hW clock25CenterEightNearChecked hb hbelow
  have hsecond := triplingAgreement_of_fundedAffineCheck hp hW clock25CenterEightFarChecked hb hbelow
  have hlast := earlySignedCheck_sound hp hW clock25CenterEightLastChecked j hb hbelow
  have hnl : 3 * q - 2 = 131176 + 4782969 * j := by rw [hq]; omega
  have hnr : 3 * q - 1 = 131177 + 4782969 * j := by rw [hq]; omega
  have hfl : 162 * q - 82 = 7083530 + 258280326 * j := by rw [hq]; omega
  have hfr : 162 * q - 81 = 7083531 + 258280326 * j := by rw [hq]; omega
  have ht : 243 * q - 121 = 10625297 + 387420489 * j := by rw [hq]; omega
  exact ⟨by rw [hnl, hq]; exact hfirst, by rw [hnr, hfl]; exact hsecond, by rw [hfr, ht]; exact hlast⟩

/-- The adjacent pair starting at `2` modulo `16` merges in four shortcuts. -/
theorem triplingAdjacentFree_of_modSixteenTwo {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x : ℕ} (hx : x % 16 = 2) : P x ↔ P (x + 1) := by
  let j := x / 16
  have hv : x = 2 + 2 ^ 4 * j := by simpa only [j, hx, show (2 : ℕ) ^ 4 = 16 by decide] using
    (Nat.mod_add_div x 16).symm
  have hjoin : shortcutStep^[4] x = shortcutStep^[4] (x + 1) := by
    rw [hv, show 2 + 2 ^ 4 * j + 1 = 3 + 2 ^ 4 * j by omega,
      shortcutIterate_add_pow, shortcutIterate_add_pow]
    rfl
  have hlabel (y : ℕ) (n : ℕ) : P y ↔ P (shortcutStep^[n] y) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  have hr := hlabel (x + 1) 4
  rw [← hjoin] at hr
  exact (hlabel x 4).trans hr.symm

private theorem clock25CenterEightTwoReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b q : ℕ} (hres : q % 1594323 = 43726) (hcase : q % 8 = 2) (hprice : 8 * q ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P q ↔ P (243 * q - 121) := by
  obtain ⟨h₁, h₂, h₃⟩ := triplingClock25_centerEightAdjacentContacts hp hW hres hprice hbelow
  have hnear := triplingAdjacentFree_of_modEightFour hp (c := 3 * q - 2) (by omega)
  have hfar := triplingAdjacentFree_of_modSixteenTwo hp (x := 162 * q - 82) (by omega)
  rw [show 3 * q - 2 + 1 = 3 * q - 1 by omega] at hnear
  rw [show 162 * q - 82 + 1 = 162 * q - 81 by omega] at hfar
  exact h₁.trans (hnear.trans (h₂.trans (hfar.trans h₃)))

private theorem clock25CenterEightThreeChecked :
    triplingFundedAffineCheck ⟨144800850, 191318760⟩ ⟨1172886764, 1549681956⟩ (18, 2)
      ⟨4826695, 6377292⟩ [⟨⟨144637516, 191102976⟩, false, false, 2, 18⟩] = true := by decide

private theorem clock25CenterEightThreeReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b q : ℕ} (hres : q % 1594323 = 43726) (hcase : q % 4 = 3) (hprice : 30 * q ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P q ↔ P (243 * q - 121) := by
  have hmod4 : Nat.ModEq 4 q 4826695 := hcase.trans (by decide)
  have hmod3 : Nat.ModEq 1594323 q 4826695 := hres.trans (by decide)
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 1594323)).mp ⟨hmod4, hmod3⟩
  change q % 6377292 = 4826695 % 6377292 at hmod
  have hseed : q % 6377292 = 4826695 := hmod.trans (by decide)
  let j := q / 6377292
  have hq : q = 4826695 + 6377292 * j := by rw [← hseed]; exact (Nat.mod_add_div _ _).symm
  have hbudget : (⟨144800850, 191318760⟩ : EarlySignedAffine).value j ≤ b := by
    change 144800850 + 191318760 * j ≤ b
    rw [hq] at hprice
    omega
  have ht : 243 * q - 121 = 1172886764 + 1549681956 * j := by rw [hq]; omega
  have h := triplingAgreement_of_fundedAffineCheck hp hW clock25CenterEightThreeChecked hbudget hbelow
  change P (4826695 + 6377292 * j) ↔ P (1172886764 + 1549681956 * j) at h
  rwa [← hq, ← ht] at h

private theorem clock25CenterEightResidue {D u v : ℕ} (hD : 14 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hbinary : v % 512 = 257) : v % 2448880128 = 67162369 := by
  have hodd : Odd v := by
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 512), hbinary]
  have htri := triplingUpperCofactorResidue (m := 14) (r := 67162369) hD (by decide) hshape hodd (by decide)
  have ht := htri.of_dvd (by decide : (3 : ℕ) ^ 14 ∣ 2 * 3 ^ 14)
  have hb : Nat.ModEq 512 v 67162369 := hbinary.trans (by decide)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 512 (3 ^ 14))).mp ⟨hb, ht⟩
  change v % 2448880128 = 67162369 % 2448880128 at hm
  exact hm.trans (by decide)

private theorem clock25CenterEightUpperChecked :
    earlySignedCheck ⟨0, 0⟩ clock25CenterEightTarget 0 (9, 0) ⟨67162369, 2448880128⟩ [] = true := by decide

private theorem clock25CenterEightLowerChecked :
    earlySignedCheck ⟨0, 0⟩ clock25CenterEightBase 0 (19, 0) ⟨1164700, 42467328⟩ [] = true := by decide

/-- On the eight-bit return, the ordinary orbit contacts are the much smaller
affine pair `q, 243q-121`, where `1536q = v+767`. -/
theorem triplingClock25_centerEightRawContacts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 2448880128 = 67162369) (hbelow : TriplingAgreementBelowWith W P b) :
    (P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P ((v + 767) / 1536)) ∧
      (P v ↔ P (243 * ((v + 767) / 1536) - 121)) := by
  let j := v / 2448880128
  have hv : v = 67162369 + 2448880128 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hf : (104444 + 2 ^ 10 * v) / 3 ^ 10 = 1164700 + 42467328 * j := by
    rw [hv]
    change (104444 + 1024 * (67162369 + 2448880128 * j)) / 59049 = _
    omega
  have hq : (v + 767) / 1536 = 43726 + 1594323 * j := by rw [hv]; omega
  have hz : 243 * ((v + 767) / 1536) - 121 = 10625297 + 387420489 * j := by rw [hq]; omega
  have hbudget : (⟨0, 0⟩ : EarlySignedAffine).value j ≤ b := by simp [EarlySignedAffine.value]
  have hl := earlySignedCheck_sound hp hW clock25CenterEightLowerChecked j hbudget hbelow
  have hu := earlySignedCheck_sound hp hW clock25CenterEightUpperChecked j hbudget hbelow
  change P (1164700 + 42467328 * j) ↔ P (43726 + 1594323 * j) at hl
  change P (67162369 + 2448880128 * j) ↔ P (10625297 + 387420489 * j) at hu
  exact ⟨by rwa [← hf, ← hq] at hl, by rwa [← hv, ← hz] at hu⟩

/-- A comparison on the normalized eight-bit pair discharges the original
clock-25 weighted return. -/
theorem triplingAgreement_of_clockTwentyFiveCenterOneEightReturnWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbinary : v % 512 = 257)
    (hgap : P ((v + 767) / 1536) ↔ P (243 * ((v + 767) / 1536) - 121))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hleft, hright⟩ := triplingClock25_centerEightRawContacts hp hW
    (clock25CenterEightResidue (by omega) hshape hbinary) hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW (g := 25) hd hmax hphase (by decide)
    hshape hadm (hleft.trans (hgap.trans hright.symm)) hbelow

/-- The two ordinary adjacent mergers and the protected single-step chart
return three of the eight dyadic residues of the normalized pair. -/
theorem triplingAgreement_of_clockTwentyFiveCenterOneEightReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbinary : v % 512 = 257) (hcase : ((v + 767) / 1536) % 4 = 3 ∨ ((v + 767) / 1536) % 8 = 2)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let q := (v + 767) / 1536
  let j := v / 2448880128
  have hres := clock25CenterEightResidue (by omega : 14 ≤ D) hshape hbinary
  have hv : v = 67162369 + 2448880128 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hq : q = 43726 + 1594323 * j := by dsimp only [q]; rw [hv]; omega
  have hqres : q % 1594323 = 43726 := by rw [hq, Nat.add_mul_mod_self_left]
  have hraw := triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6) hmax hphase hshape (by decide)
  rw [one_mul, hv] at hraw
  have hbudget : 250 * q ≤ 2 ^ d * u := by rw [hq]; omega
  apply triplingAgreement_of_clockTwentyFiveCenterOneEightReturnWith hp hW hd hmax hphase hshape hadm hbinary _ hbelow
  change P q ↔ P (243 * q - 121)
  rcases hcase with hthree | htwo
  · exact clock25CenterEightThreeReturn hp hW hqres hthree (by omega) hbelow
  · exact clock25CenterEightTwoReturn hp hW hqres htwo (by omega) hbelow

#print axioms triplingClock25_centerEightAdjacentContacts
#print axioms triplingAdjacentFree_of_modSixteenTwo
#print axioms triplingClock25_centerEightRawContacts
#print axioms triplingAgreement_of_clockTwentyFiveCenterOneEightReturnWith
#print axioms triplingAgreement_of_clockTwentyFiveCenterOneEightReturn

end CollatzConjecture
