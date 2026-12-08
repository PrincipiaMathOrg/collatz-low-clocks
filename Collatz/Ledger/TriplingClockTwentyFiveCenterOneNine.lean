import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow
import Collatz.Ledger.TriplingClockTwentyFiveFundedDeep

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1300

private def clock25GapThreeTarget (a : EarlySignedAffine) : EarlySignedAffine :=
  ⟨3 * a.seed + 2, 3 * a.stride⟩

private def clock25GapThreeBudget (a : EarlySignedAffine) : EarlySignedAffine :=
  ⟨9 * a.seed, 9 * a.stride⟩

private theorem clock25GapThreeFreeChecked :
    triplingFundedAffineCheck (clock25GapThreeBudget ⟨1, 8⟩)
      (clock25GapThreeTarget ⟨1, 8⟩) (3, 3) ⟨1, 8⟩ [] = true := by decide

private theorem clock25GapThreeOddChecked :
    triplingFundedAffineCheck (clock25GapThreeBudget ⟨396899, 708588⟩)
      (clock25GapThreeTarget ⟨396899, 708588⟩) (10, 0) ⟨396899, 708588⟩
      [⟨⟨235198, 419904⟩, false, false, 0, 4⟩,
        ⟨⟨557506, 995328⟩, true, false, 0, 6⟩] = true := by decide

private theorem clock25GapThreeFiveChecked :
    triplingFundedAffineCheck (clock25GapThreeBudget ⟨42605, 472392⟩)
      (clock25GapThreeTarget ⟨42605, 472392⟩) (14, 3) ⟨42605, 472392⟩
      [⟨⟨359074, 3981312⟩, true, false, 0, 11⟩] = true := by decide

private theorem clock25GapThree_of_chart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : EarlySignedAffine} {finish : ℕ × ℕ} {path : List TriplingFundedAffineStep}
    (hcheck : triplingFundedAffineCheck (clock25GapThreeBudget a)
      (clock25GapThreeTarget a) finish a path = true)
    {b x : ℕ} (hx : x % a.stride = a.seed) (hprice : 9 * x ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (3 * x + 2) := by
  let j := x / a.stride
  have hval : a.value j = x := by
    change a.seed + a.stride * (x / a.stride) = x
    rw [← hx]
    exact Nat.mod_add_div x a.stride
  have hfund : (clock25GapThreeBudget a).value j ≤ b := by
    calc
      _ = 9 * a.value j := by simp only [clock25GapThreeBudget, EarlySignedAffine.value]; ring
      _ ≤ b := by rwa [hval]
  have htarget : (clock25GapThreeTarget a).value j = 3 * x + 2 := by
    rw [← hval]
    simp only [clock25GapThreeTarget, EarlySignedAffine.value]
    ring
  have h := triplingAgreement_of_fundedAffineCheck hp hW hcheck hfund hbelow
  simpa only [hval, htarget] using h

private theorem clock25GapThreeLastResidue (r : ℕ) (hlt : r < 8) (hpar : r % 2 = 1)
    (hone : r ≠ 1) (hthree : r % 4 ≠ 3) : r = 5 := by
  interval_cases r <;> norm_num at *

/-- Every odd cofactor in this ternary class has a free merger or a protected
comparison path with allowance nine times the cofactor. -/
theorem triplingAgreement_of_centerOneGapThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hodd : Odd x) (htri : x % 177147 = 42605) (hprice : 9 * x ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (3 * x + 2) := by
  by_cases hone : x % 8 = 1
  · exact clock25GapThree_of_chart hp hW (a := ⟨1, 8⟩) clock25GapThreeFreeChecked hone hprice hbelow
  by_cases hthree : x % 4 = 3
  · have hb : Nat.ModEq 4 x 396899 := hthree.trans (by decide)
    have ht : Nat.ModEq 177147 x 396899 := htri.trans (by decide)
    have hres : Nat.ModEq 708588 x 396899 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 177147)).mp ⟨hb, ht⟩
    change x % 708588 = 396899 % 708588 at hres
    have hx : x % 708588 = 396899 := hres.trans (by decide)
    exact clock25GapThree_of_chart hp hW (a := ⟨396899, 708588⟩) clock25GapThreeOddChecked hx hprice hbelow
  · have hmod : (x % 8) % 4 ≠ 3 := by
      rw [Nat.mod_mod_of_dvd x (by decide : 4 ∣ 8)]
      exact hthree
    have hpar := (Nat.mod_mod_of_dvd x (by decide : 2 ∣ 8)).trans (Nat.odd_iff.mp hodd)
    have hlt := Nat.mod_lt x (by decide : 0 < 8)
    have hf := clock25GapThreeLastResidue (x % 8) hlt hpar hone hmod
    have hb : Nat.ModEq 8 x 42605 := hf.trans (by decide)
    have ht : Nat.ModEq 59049 x 42605 := by
      change x % 59049 = 42605 % 59049
      rw [← Nat.mod_mod_of_dvd x (by decide : 59049 ∣ 177147), htri]
    have hres : Nat.ModEq 472392 x 42605 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 59049)).mp ⟨hb, ht⟩
    change x % 472392 = 42605 % 472392 at hres
    have hx : x % 472392 = 42605 := hres.trans (by decide)
    exact clock25GapThree_of_chart hp hW (a := ⟨42605, 472392⟩) clock25GapThreeFiveChecked hx hprice hbelow

/-- The clock-25 equation supplies the low ternary precision for all three
continuations of the odd center-one landing. -/
theorem triplingCenterOneGapThree_residue {D u v x : ℕ} (hD : 11 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hx : v + 1023 = 512 * x) :
    x % 177147 = 42605 := by
  have hp : (177147 : ℕ) ∣ 3 ^ D * u := (pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hm : (3 ^ D * u) % 177147 = 0 := Nat.mod_eq_zero_of_dvd hp
  have hscaled : 1 + 2 ^ 34 * x = 3 ^ D * u + 2 ^ 25 * 1023 := by
    calc
      1 + 2 ^ 34 * x = 1 + 2 ^ 25 * (512 * x) := by ring
      _ = _ := by rw [← hx, mul_add, ← add_assoc, ← hshape]
  have hmod : Nat.ModEq 177147 (1 + 2 ^ 34 * x) (1 + 2 ^ 34 * 42605) := by
    change (1 + 2 ^ 34 * x) % 177147 = _
    rw [hscaled, Nat.add_mod, hm, zero_add]
    decide
  have hc := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    (by decide : Nat.Coprime 177147 (2 ^ 34))
  change x % 177147 = 42605 % 177147 at hc
  exact hc.trans (by decide)

def triplingClock25CenterOneNineCofactor : EarlySignedAffine :=
  ⟨4828341063036716815873, 6224724715037147546112⟩

def triplingClock25CenterOneNineHelper : EarlySignedAffine :=
  ⟨96583132232017772536, 124515522497539473408⟩

def triplingClock25CenterOneNineLanding : EarlySignedAffine :=
  ⟨83730820988494267804, 107946249863639334912⟩

private def clock25CenterOneNineLower : EarlySignedAffine :=
  ⟨9430353638743587533, 12157665459056928801⟩

private def clock25CenterOneNineUpper : EarlySignedAffine :=
  clock25GapThreeTarget clock25CenterOneNineLower

private def clock25CenterOneNinePrice : EarlySignedAffine :=
  ⟨96583132232017772537, 124515522497539473408⟩

private theorem clock25CenterOneNineLeftChecked :
    triplingFundedAffineCheck clock25CenterOneNinePrice clock25CenterOneNineLower (19, 0)
      triplingClock25CenterOneNineLanding [] = true := by decide

private theorem clock25CenterOneNineRightChecked :
    triplingFundedAffineCheck clock25CenterOneNinePrice clock25CenterOneNineUpper (62, 0)
      triplingClock25CenterOneNineCofactor
      [⟨triplingClock25CenterOneNineHelper, false, false, 9, 62⟩] = true := by decide

private theorem clock25CenterOneNineResidue {D u v : ℕ} (hD : 40 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hb : v % 512 = 1) :
    v % triplingClock25CenterOneNineCofactor.stride = triplingClock25CenterOneNineCofactor.seed := by
  have hodd : Odd v := by
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 512), hb]
  have ht := triplingUpperCofactorResidue (m := 40) (r := triplingClock25CenterOneNineCofactor.seed)
    hD (by decide) hshape hodd (by decide)
  have ht' := ht.of_dvd (by decide : (3 : ℕ) ^ 40 ∣ 2 * 3 ^ 40)
  have hb' : Nat.ModEq 512 v triplingClock25CenterOneNineCofactor.seed := hb.trans (by decide)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 512 (3 ^ 40))).mp ⟨hb', ht'⟩
  change v % triplingClock25CenterOneNineCofactor.stride =
    triplingClock25CenterOneNineCofactor.seed % triplingClock25CenterOneNineCofactor.stride at hm
  exact hm.trans (by decide)

/-- The source and the two rational arms reach these same labels for every
center-one lift with at least nine factors of two in its displacement. -/
theorem triplingClock25CenterOneNine_contacts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 40 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v)
    (hb : v % 512 = 1) (hprice : v ≤ 6 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    (P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P ((v + 1023) / 512)) ∧
      (P v ↔ P (3 * ((v + 1023) / 512) + 2)) := by
  have hres := clock25CenterOneNineResidue hD hshape hb
  let j := v / triplingClock25CenterOneNineCofactor.stride
  have hv : triplingClock25CenterOneNineCofactor.value j = v := by
    unfold EarlySignedAffine.value
    rw [← hres]
    exact Nat.mod_add_div v triplingClock25CenterOneNineCofactor.stride
  have hfund : clock25CenterOneNinePrice.value j ≤ b := by
    have hcost : 6 * clock25CenterOneNinePrice.value j ≤ triplingClock25CenterOneNineCofactor.value j := by
      unfold clock25CenterOneNinePrice triplingClock25CenterOneNineCofactor EarlySignedAffine.value
      rw [mul_add, ← mul_assoc]
      exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right j (by decide))
    exact Nat.le_of_mul_le_mul_left (hcost.trans (hv.symm ▸ hprice)) (by decide)
  have hf : (104444 + 2 ^ 10 * v) / 3 ^ 10 = triplingClock25CenterOneNineLanding.value j := by
    rw [← hv]
    have he : 104444 + 2 ^ 10 * triplingClock25CenterOneNineCofactor.value j =
        3 ^ 10 * triplingClock25CenterOneNineLanding.value j := by
      simp only [EarlySignedAffine.value, triplingClock25CenterOneNineCofactor, triplingClock25CenterOneNineLanding]
      ring
    rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hx : (v + 1023) / 512 = clock25CenterOneNineLower.value j := by
    rw [← hv]
    have he : triplingClock25CenterOneNineCofactor.value j + 1023 = 512 * clock25CenterOneNineLower.value j := by
      simp only [EarlySignedAffine.value, triplingClock25CenterOneNineCofactor, clock25CenterOneNineLower]
      ring
    rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < (512 : ℕ))]
  have hu : clock25CenterOneNineUpper.value j = 3 * clock25CenterOneNineLower.value j + 2 := by
    simp only [clock25CenterOneNineUpper, clock25GapThreeTarget, EarlySignedAffine.value]
    ring
  have hl := triplingAgreement_of_fundedAffineCheck hp hW clock25CenterOneNineLeftChecked hfund hbelow
  have hr := triplingAgreement_of_fundedAffineCheck hp hW clock25CenterOneNineRightChecked hfund hbelow
  exact ⟨by rwa [hf, hx], by rwa [hx, ← hu, ← hv]⟩

/-- At exact binary depth nine, the odd landing has the funded gap-three
return and completes the original depth-drop comparison. -/
theorem triplingAgreement_of_clockTwentyFiveCenterOneNineReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 40 ≤ D) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hb : v % 1024 = 513) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hbinary : v % 512 = 1 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 512 ∣ 1024), hb]
  have hprice : v ≤ 6 * (2 ^ d * u) := by
    simpa using triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6)
      hmax hphase hshape (by decide)
  obtain ⟨hleft, hright⟩ := triplingClock25CenterOneNine_contacts hp hW hD hshape hbinary hprice hbelow
  let x := (v + 1023) / 512
  have hvshape : v = 513 + 1024 * (v / 1024) := by rw [← hb]; exact (Nat.mod_add_div v 1024).symm
  have hs : v + 1023 = 512 * (3 + 2 * (v / 1024)) := by omega
  have hx : x = 3 + 2 * (v / 1024) := by
    change (v + 1023) / 512 = _
    rw [hs, Nat.mul_div_cancel_left _ (by decide : 0 < (512 : ℕ))]
  have hhalve : v + 1023 = 512 * x := by rwa [hx]
  have hodd : Odd x := Nat.odd_iff.mpr (by omega)
  have htri := triplingCenterOneGapThree_residue (by omega : 11 ≤ D) hshape hhalve
  have hbound : 9 * x ≤ 2 ^ d * u := by omega
  have hterminal := triplingAgreement_of_centerOneGapThree hp hW hodd htri hbound hbelow
  have hconnect := hleft.trans (hterminal.trans hright.symm)
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW (by omega : 19 ≤ d)
    hmax hphase (by decide) hshape hadm hconnect hbelow

#print axioms triplingAgreement_of_centerOneGapThree
#print axioms triplingCenterOneGapThree_residue
#print axioms triplingClock25CenterOneNine_contacts
#print axioms triplingAgreement_of_clockTwentyFiveCenterOneNineReturn

end CollatzConjecture
