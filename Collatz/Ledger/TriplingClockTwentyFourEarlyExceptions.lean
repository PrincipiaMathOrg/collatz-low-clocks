import Collatz.Ledger.TriplingEarlySharedReturn
import Collatz.Ledger.TriplingClockTwentyNineShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

private theorem clock24EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock24AvoidResidue {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  exact hr ((Nat.mod_mod_of_dvd c hm).symm.trans (congrArg (· % n) he))

private theorem clock24LightOddRank {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h16 : c % 16 = 3) (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) :
    W c ≤ c := by
  have avoid {m r : ℕ} (hm : 16 ∣ m) (hr : r % 16 ≠ 3) : c % m ≠ r := by
    apply clock24AvoidResidue hm
    rw [h16]
    exact hr.symm
  have h0 : c % 1099511627776 ≠ 0 := avoid (by decide) (by decide)
  have h8 : c % 1099511627776 ≠ 1099511627768 := avoid (by decide) (by decide)
  have hb1 : c % 1099511627776 ≠ 1099511627775 := avoid (by decide) (by decide)
  have hb17 : c % 1099511627776 ≠ 1099511627759 := avoid (by decide) (by decide)
  have h13 : c % 8192 ≠ 2031 := avoid (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := avoid (by decide) (by decide)
  have h16' : c % 16 ≠ 1 := by rw [h16]; decide
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]; decide
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h0, h8, hb1, hb17, h16', h13, h1, h17, ite_false, one_mul]
  exact hW.2.2 c he (Or.inl h4) h18

private theorem clock24EightChargedChecked :
    triplingFundedAffineCheck ⟨8192 * 134803691, 8192 * 1162261467⟩
      ⟨243 * 134803691 + 2, 243 * 1162261467⟩ (16, 0) ⟨134803691, 1162261467⟩
      [⟨⟨1196903539, 10319560704⟩, true, false, 0, 19⟩,
       ⟨⟨142015411, 1224440064⟩, false, false, 19, 8⟩,
       ⟨⟨1278138700, 11019960576⟩, false, false, 8, 8⟩,
       ⟨⟨327203507170, 2821109907456⟩, false, false, 0, 8⟩] = true := by decide

private theorem clock24NineChecked :
    triplingFundedAffineCheck ⟨8192 * 66995, 8192 * 354294⟩
      ⟨81 * 66995 + 2, 81 * 354294⟩ (17, 1) ⟨66995, 354294⟩
      [⟨⟨108409474, 573308928⟩, false, false, 1, 18⟩,
       ⟨⟨162614224, 859963392⟩, true, false, 18, 17⟩] = true := by decide

private theorem clock24EarlyCheckedPath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {v b r s C : ℕ} {rows : List TriplingFundedAffineStep} {finish : ℕ × ℕ}
    (hcheck : triplingFundedAffineCheck ⟨8192 * r, 8192 * s⟩ ⟨C * r + 2, C * s⟩
      finish ⟨r, s⟩ rows = true)
    (hres : v % s = r) (hprice : 8192 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + C * v) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨8192 * r, 8192 * s⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hprice
  have h := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  change P (r + s * j) ↔ P (C * r + 2 + (C * s) * j) at h
  rw [hv]
  convert h using 2
  ring

/-- The clock-24 phase-8 helper is numerically priced when it misses the
ternary-one charge. At that charge two signed references first connect
the two negative labels through the same ordinary cofactor. -/
theorem triplingAgreement_of_clockTwentyFourEightCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {v b : ℕ} (hres : v % 59049 = 53873) (hprice : 8192 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 243 * v) := by
  let j := v / 59049
  let c := 232468867 + 254803968 * j
  have hv : v = 53873 + 59049 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hform : 243 * c + 167 = 2 ^ 20 * v := by
    rw [hv]
    dsimp only [c]
    ring
  by_cases hcharged : c % 4782969 = 1
  · have hmod : Nat.ModEq 4782969 c 1 := hcharged.trans (by decide : 1 % 4782969 = 1).symm
    have he : Nat.ModEq 1162261467 (2 ^ 20 * v) 410 := by
      rw [← hform]
      exact (hmod.mul_left' 243).add_right 167
    have hv' : v % 1162261467 = 134803691 := by
      have hs : Nat.ModEq 1162261467 (2 ^ 20 * 134803691) 410 := by decide
      have hm : v % 1162261467 = 134803691 % 1162261467 :=
        (he.trans hs.symm).cancel_left_of_coprime (by decide)
      exact hm.trans (by decide)
    exact clock24EarlyCheckedPath hp hW (C := 243) clock24EightChargedChecked hv' hprice hbelow
  have hc16 : c % 16 = 3 := by
    dsimp only [c]
    rw [show (254803968 : ℕ) = 16 * 15925248 by decide, mul_assoc, Nat.add_mul_mod_self_left]
  have hc27 : c % 27 = 1 := by
    dsimp only [c]
    rw [show (254803968 : ℕ) = 27 * 9437184 by decide, mul_assoc, Nat.add_mul_mod_self_left]
  have hc9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 27), hc27]
  have h17 : c % 4782969 ≠ 4782952 :=
    clock24AvoidResidue (by decide : 27 ∣ 4782969) (by rw [hc27]; decide)
  have hlt : c < 8192 * v := by rw [hv]; dsimp only [c]; omega
  have hcprice := (clock24LightOddRank hW hc16 hcharged h17).trans_lt
    (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have hcpos : 0 < c := by dsimp only [c]; positivity
  have hform' : (243 : ℤ) * (c : ℤ) + 167 = 2 ^ 20 * (v : ℤ) := by exact_mod_cast hform
  have hshape : (3 : ℤ) ^ (3 + 2 : ℕ) * (c : ℤ) = -167 + 2 ^ (20 + 0 : ℕ) * (v : ℤ) := by
    norm_num at hform' ⊢
    linarith only [hform']
  have h := triplingAgreement_of_upperZeroRationalReference hp
    (m := 3) (H := 20) (t := 20) (k := 0) (E := 5) (A := 2) (by decide) (by decide)
    hshape (by decide) (by decide) hcpos hc9 hcprice hbelow
  simpa only [pow_zero, Nat.div_one, show (3 : ℕ) ^ 5 = 243 by decide] using h

private theorem clock24EarlyRationalLanding {D u v : ℕ} (hD : D = 8 ∨ D = 9)
    (hshape : 3 ^ D * u = 1 + 2 ^ 24 * v) :
    shortcutStep^[24] u = 2 + (if D = 8 then 243 else 81) * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (24 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  rcases hD with rfl | rfl
  · simpa only [pow_zero, one_mul, ite_true, show (3 : ℕ) ^ 5 = 243 by decide] using triplingRationalReplay_scaled
      (k := 0) (m := 8) (E := 5) (A := 2) (by decide) hx (by decide) (by decide)
  · simpa only [pow_zero, one_mul, ite_false, show (9 : ℕ) ≠ 8 by decide, show (3 : ℕ) ^ 4 = 81 by decide] using
      triplingRationalReplay_scaled (k := 0) (m := 9) (E := 4) (A := 2)
        (by decide) hx (by decide) (by decide)

private theorem clock24EarlyRawPrice {D u v : ℕ} (hD : D = 8 ∨ D = 9)
    (hshape : 3 ^ D * u = 1 + 2 ^ 24 * v) : 8192 * v ≤ 2 ^ 6 * u := by
  have hcoef : 3 ^ D * 8192 ≤ 2 ^ (6 + 24) := by rcases hD with rfl | rfl <;> decide
  have hraw : 3 ^ D * (2 ^ 6 * u) = 2 ^ 6 + 2 ^ (6 + 24) * v := by
    rw [show 3 ^ D * (2 ^ 6 * u) = 2 ^ 6 * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

theorem triplingAgreement_of_clockTwentyFourEarlyException {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {D u v : ℕ} (hD : D = 8 ∨ D = 9) (hshape : 3 ^ D * u = 1 + 2 ^ 24 * v)
    (hv : Odd v) (hadm : (2 ^ 6 * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 6 * u)) :
    P (2 ^ 6 * u) ↔ P (9 * (2 ^ 6 * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 24 * v by positivity)) hshape
  have hprice := clock24EarlyRawPrice hD hshape
  have hcmp : P v ↔ P (2 + (if D = 8 then 243 else 81) * v) := by
    rcases hD with rfl | rfl
    · have h : v % 118098 = 53873 := triplingUpperCofactorResidue_of_admissibleBase
        (d := 6) hshape hadm hv (by decide) (by decide) (by decide)
      have hr : v % 59049 = 53873 := by rw [← Nat.mod_mod_of_dvd v (by decide : 59049 ∣ 118098), h]
      exact triplingAgreement_of_clockTwentyFourEightCofactor hp hW hr hprice hbelow
    · have hr : v % 354294 = 66995 := triplingUpperCofactorResidue_of_admissibleBase
        (d := 6) hshape hadm hv (by decide) (by decide) (by decide)
      exact clock24EarlyCheckedPath hp hW (C := 81) clock24NineChecked hr hprice hbelow
  have hphase : D = 6 + 2 ∨ D = 6 + 3 := hD
  exact (clock24EarlyLabel hp (shortcutFork_halvings 6 u)).trans
    ((clock24EarlyLabel hp (clock24EarlyRationalLanding hD hshape)).trans
      (hcmp.symm.trans (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 24) hphase hshape).symm))

/-- The shared rational returns and the two exceptional comparisons cover
both depths of every early phase from six through ten at clock 24. -/
theorem triplingAgreement_of_clockTwentyFourEarlyReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 6 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 24 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases hx : d = 6 ∧ (D = 8 ∨ D = 9)
  · obtain ⟨rfl, he⟩ := hx
    exact triplingAgreement_of_clockTwentyFourEarlyException hp hW he hshape hv hadm hbelow
  have hcover : TriplingEarlySharedCovered d D 24 := by
    interval_cases D
    · rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    · rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
    · have he : d = 5 := by omega
      subst d
      exact ⟨4, by decide⟩
    · have he : d = 7 := by omega
      subst d
      exact ⟨5, by decide⟩
    · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl
      · exact ⟨6, by decide⟩
      · exact ⟨7, by decide⟩
  exact triplingAgreement_of_earlySharedCovered hp hW hcover hshape hadm hbelow

#print axioms triplingAgreement_of_clockTwentyFourEightCofactor
#print axioms triplingAgreement_of_clockTwentyFourEarlyException
#print axioms triplingAgreement_of_clockTwentyFourEarlyReturn

end CollatzConjecture
