import Collatz.Ledger.TriplingLateClockLinearCharts
import Collatz.Ledger.TriplingLateClockEightyRangeCharts
import Collatz.Ledger.TriplingLateClockEightyLow
import Collatz.Ledger.TriplingLateClockEightyHigh
import Collatz.Ledger.TriplingLateClockSeventyNineHigh
import Collatz.Ledger.TriplingLateClockSeventyEightCharts
import Collatz.Ledger.TriplingLateClockSeventyEightHigh
import Collatz.Ledger.TriplingLateClockSeventySevenLow
import Collatz.Ledger.TriplingLateClockSeventySevenMiddle
import Collatz.Ledger.TriplingLateClockSeventySixCharts
import Collatz.Ledger.TriplingLateClockSeventySixHigh
import Collatz.Ledger.TriplingLateClockSeventyFiveUniform
import Collatz.Ledger.TriplingLateClockUniformCharts
import Collatz.Ledger.TriplingLateClockSixtyFiveSigned
import Collatz.Ledger.TriplingOddNineBudget
import Collatz.Ledger.TriplingPositiveReferenceAlignment
import Collatz.Ledger.TriplingUpperHalvingProfiles

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private structure LateClockLinearRow (g D scale offset : ℕ) where
  uSeed : ℕ
  vSeed : ℕ
  shape : 3 ^ D * uSeed = 1 + 2 ^ g * vSeed
  small : vSeed < 3 ^ D
  landing : scale * shortcutStep^[g] uSeed = offset + vSeed
  slope : scale * shortcutSlope g uSeed = 3 ^ D

private theorem lateLinearLanding {g D scale offset u v : ℕ}
    (row : LateClockLinearRow g D scale offset)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    scale * shortcutStep^[g] u = offset + v := by
  have hmod : Nat.ModEq (3 ^ D) (1 + 2 ^ g * v) (1 + 2 ^ g * row.vSeed) := by
    rw [← hshape, ← row.shape]
    change (3 ^ D * u) % 3 ^ D = (3 ^ D * row.uSeed) % 3 ^ D
    simp
  have hcop : Nat.Coprime (3 ^ D) (2 ^ g) := ((by decide : Nat.Coprime 3 2).pow_left D).pow_right g
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime hcop
  change v % 3 ^ D = row.vSeed % 3 ^ D at hvmod
  rw [Nat.mod_eq_of_lt row.small] at hvmod
  let k := v / 3 ^ D
  have hv : v = row.vSeed + 3 ^ D * k := by rw [← hvmod]; exact (Nat.mod_add_div _ _).symm
  have hu : u = row.uSeed + 2 ^ g * k := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ D)
    rw [mul_add, row.shape, hshape, hv]
    ring
  rw [hu, shortcutIterate_add_pow, hv, mul_add, ← mul_assoc, row.landing, row.slope]
  ac_rfl

private theorem lateLinearLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lateLinearNormalize {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g scale offset u v w a r : ℕ} (row : LateClockLinearRow g D scale offset)
    (hscale : 0 < scale) (hphase : D = d + 2 ∨ D = d + 3)
    (hg : 2 ≤ g) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hw : v = 2 * scale * w + r) (hc : offset + r = scale * a)
    (hcore : P (2 * w + a) ↔ P (2 * scale * w + r)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape
  have hland : shortcutStep^[g] u = 2 * w + a := by
    apply Nat.eq_of_mul_eq_mul_left hscale
    rw [lateLinearLanding row hshape, hw]
    rw [show offset + (2 * scale * w + r) = scale * (2 * w) + (offset + r) by ring, hc, mul_add]
  have hl := (lateLinearLabel hp (shortcutFork_halvings d u)).trans (lateLinearLabel hp hland)
  have hr := triplingUpperHalving_upperLabel hp hu hg hphase hshape
  rw [hw] at hr
  exact hl.trans (hcore.trans hr.symm)

private theorem lateLinearOddResidue {D u v g v₀ m : ℕ} (hD : m ≤ D)
    (hv : Odd v) (hv₀ : Odd v₀) (hsmall : v₀ < 2 * 3 ^ m)
    (hseed : (1 + 2 ^ g * v₀) % 3 ^ m = 0)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    v % (2 * 3 ^ m) = v₀ := by
  have hdiv : 3 ^ m ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hmod : Nat.ModEq (3 ^ m) (1 + 2 ^ g * v) (1 + 2 ^ g * v₀) := by
    change (1 + 2 ^ g * v) % 3 ^ m = (1 + 2 ^ g * v₀) % 3 ^ m
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv, hseed]
  have he := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left m).pow_right g)
  have hodd : Nat.ModEq 2 v v₀ := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hv₀).symm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_right m)).mp ⟨hodd, he⟩
  change v % (2 * 3 ^ m) = v₀ % (2 * 3 ^ m) at h
  rwa [Nat.mod_eq_of_lt hsmall] at h

private theorem lateLinearPrice {d D u g v w scale r p : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hw : v = 2 * scale * w + r)
    (hcoeff : 2 ^ p * 3 ^ D ≤ (2 * scale) * 2 ^ (d + g)) :
    2 ^ p * w ≤ 2 ^ d * u := by
  have hB : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    3 ^ D * (2 ^ p * w) = (2 ^ p * 3 ^ D) * w := by ring
    _ ≤ ((2 * scale) * 2 ^ (d + g)) * w := Nat.mul_le_mul_right w hcoeff
    _ = 2 ^ (d + g) * (2 * scale * w) := by ring
    _ ≤ 2 ^ (d + g) * v := Nat.mul_le_mul_left _ (by rw [hw]; exact Nat.le_add_right _ _)
    _ ≤ 3 ^ D * (2 ^ d * u) := by rw [hB]; exact Nat.le_add_left _ _

private theorem lateClock83Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 83 D 9 29) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨8478207639256303985527115, 31973181428334981643, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨9273673584363456926941977, 104919174182676554449, by decide, by decide, by decide, by decide⟩⟩

private theorem lateClock82Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 82 D 9 58) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨3642504360797787286702411, 27473366479499176883, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨4437970305904940228117273, 100419359233840749689, by decide, by decide, by decide, by decide⟩⟩

private def LateLinearProfile (d D : ℕ) : Prop :=
  (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42))

private theorem lateLinearProfileBounds {d D : ℕ} (h : LateLinearProfile d D) :
    (D = 41 ∨ D = 42) ∧ (D = d + 2 ∨ D = d + 3) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateLinearRawBudget {d D u g v w r : ℕ}
    (hprofile : LateLinearProfile d D) (hg : 82 ≤ g)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hw : v = 18 * w + r) :
    2 ^ 26 * w ≤ 2 ^ d * u := by
  have htest : 2 ^ 26 * 3 ^ D ≤ 18 * 2 ^ (d + 82) := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  exact lateLinearPrice (scale := 9) hshape hw
    (htest.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hg d))))

private theorem lateLinearRankBudget {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b w p q : ℕ} (hp : p ≤ q) (hprice : 2 ^ q * w ≤ b) : 2 ^ p * w ≤ W b :=
  ((Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) hp)).trans hprice).trans
    ((extendedTriplingWeight_ge _).trans (hW.1 _))

/-- The common affine normalization and the exhaustive positive or signed
comparison cover every cofactor at clock 83. -/
theorem triplingAgreement_of_lateClock83 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 83 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock83Row hD
  have hres : v % 39366 = 4435 :=
    lateLinearOddResidue (m := 9) (by omega) hv (by decide) (by decide) (by decide) hshape
  let w := 246 + 2187 * (v / 39366)
  have hwmod : w % 2187 = 246 := by dsimp [w]; rw [Nat.add_mul_mod_self_left]
  have hw : v = 18 * w + 7 := by
    have h := Nat.mod_add_div v 39366
    rw [hres] at h
    calc
      v = 4435 + 39366 * (v / 39366) := h.symm
      _ = 18 * w + 7 := by dsimp [w]; ring
  have hpos : 0 < w := by dsimp [w]; positivity
  have hprice := lateLinearRawBudget hprofile (by decide) hshape hw
  have hcore : P (2 * w + 4) ↔ P (18 * w + 7) := by
    by_cases hlong : w % 1024 = 0
    · exact triplingLateClock83_positiveTail hp hW.2.1 hpos (Nat.dvd_of_mod_eq_zero hlong)
        (lateLinearRankBudget hW (by decide) hprice) hbelow
    · exact triplingLateClock83_shortCofactor hp hW hwmod hlong hprice hbelow
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

/-- The same normalization and budget close every cofactor at clock 82. -/
theorem triplingAgreement_of_lateClock82 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 82 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock82Row hD
  have hres : v % 39366 = 28553 :=
    lateLinearOddResidue (m := 9) (by omega) hv (by decide) (by decide) (by decide) hshape
  let w := 1586 + 2187 * (v / 39366)
  have hwmod : w % 2187 = 1586 := by dsimp [w]; rw [Nat.add_mul_mod_self_left]
  have hw : v = 18 * w + 5 := by
    have h := Nat.mod_add_div v 39366
    rw [hres] at h
    calc
      v = 28553 + 39366 * (v / 39366) := h.symm
      _ = 18 * w + 5 := by dsimp [w]; ring
  have hpos : 0 < w := by dsimp [w]; positivity
  have hprice := lateLinearRawBudget hprofile (by decide) hshape hw
  have hcore : P (2 * w + 7) ↔ P (18 * w + 5) := by
    by_cases hlong : w % 1024 = 0
    · exact triplingLateClock82_positiveTail hp hW.2.1 hpos (Nat.dvd_of_mod_eq_zero hlong)
        (lateLinearRankBudget hW (by decide) hprice) hbelow
    · exact triplingLateClock82_shortCofactor hp hW hwmod hlong hprice hbelow
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

private theorem lateClock81Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 81 D 27 107) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨1224652721568528937290059, 18473736581827567363, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2020118666675681878704921, 91419729336169140169, by decide, by decide, by decide, by decide⟩⟩

private theorem lateClock80Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 80 D 27 214) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨15726901953899762583883, 474476786484348323, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨811192847061052703998745, 73420469540825921129, by decide, by decide, by decide, by decide⟩⟩

private theorem lateClock79Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 79 D 81 401) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨15726901953899762583883, 948953572968696646, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨206729937253738116645657, 37421949950139483049, by decide, by decide, by decide, by decide⟩⟩

private theorem lateLinearRawBudgetWide {d D u g v w scale r : ℕ}
    (hprofile : LateLinearProfile d D) (hg : 78 ≤ g) (hscale : 9 ≤ scale)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hw : v = 2 * scale * w + r) :
    2 ^ 30 * w ≤ 2 ^ d * u := by
  have htest : 2 ^ 30 * 3 ^ D ≤ 18 * 2 ^ (d + 78) := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  exact lateLinearPrice hshape hw
    (htest.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hscale)
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hg d))))

/-- Strict return for every cofactor in all three late profiles at clock 81. -/
theorem triplingAgreement_of_lateClock81 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 81 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock81Row hD
  have hres : v % 39366 = 37423 :=
    lateLinearOddResidue (m := 9) (by omega) hv (by decide) (by decide) (by decide) hshape
  let w := 693 + 729 * (v / 39366)
  have hwmod : w % 729 = 693 := by dsimp [w]; rw [Nat.add_mul_mod_self_left]
  have hw : v = 54 * w + 1 := by
    have h := Nat.mod_add_div v 39366
    rw [hres] at h
    calc
      v = 37423 + 39366 * (v / 39366) := h.symm
      _ = 54 * w + 1 := by dsimp [w]; ring
  have hpos : 0 < w := by dsimp [w]; positivity
  have hprice := lateLinearRawBudgetWide (scale := 27) hprofile (by decide) (by decide) hshape hw
  have hcore : P (2 * w + 4) ↔ P (54 * w + 1) := by
    by_cases h8 : w % 8 = 0
    · have h9 : 9 ∣ w := by
        rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd w (by decide : 9 ∣ 729), hwmod]
      exact triplingLateClock81_positiveTail hp hW.2.1 hpos h9 (Nat.dvd_of_mod_eq_zero h8)
        (lateLinearRankBudget hW (by decide) hprice) hbelow
    · by_cases h4 : w % 4 = 2
      · exact triplingLateClockEightyOneValuationOne hp hW hwmod h4
          ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 26 ≤ 2 ^ 30)).trans hprice) hbelow
      · exact triplingLateClock81_rangeCharts hp hW hwmod h8 h4 hprice hbelow
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

/-- Strict return for every cofactor in all three late profiles at clock 80. -/
theorem triplingAgreement_of_lateClock80 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 80 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock80Row hD
  have hres : v % 118098 = 15797 :=
    lateLinearOddResidue (m := 10) (by omega) hv (by decide) (by decide) (by decide) hshape
  let w := 292 + 2187 * (v / 118098)
  have hwmod : w % 2187 = 292 := by dsimp [w]; rw [Nat.add_mul_mod_self_left]
  have hw : v = 54 * w + 29 := by
    have h := Nat.mod_add_div v 118098
    rw [hres] at h
    calc
      v = 15797 + 118098 * (v / 118098) := h.symm
      _ = 54 * w + 29 := by dsimp [w]; ring
  have hpos : 0 < w := by dsimp [w]; positivity
  have hprice := lateLinearRawBudgetWide (scale := 27) hprofile (by decide) (by decide) hshape hw
  have hcore : P (2 * w + 9) ↔ P (54 * w + 29) := by
    by_cases h12 : w % 4096 = 0
    · exact triplingLateClock80_positiveTail hp hW.2.1 hpos (Nat.dvd_of_mod_eq_zero h12)
        (lateLinearRankBudget hW (by decide) hprice) hbelow
    · have hcost : 2 ^ 29 * w ≤ 2 ^ d * u :=
        (Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 29 ≤ 2 ^ 30)).trans hprice
      by_cases h8 : w % 8 = 0
      · exact triplingLateClock80_rangeCharts hp hW hwmod h8 h12 hcost hbelow
      · exact triplingLateClockEightyLowCharts_cofactor hp hW hwmod h8 hcost hbelow
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

/-- Strict return for every cofactor in all three late profiles at clock 79. -/
theorem triplingAgreement_of_lateClock79 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 79 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock79Row hD
  have hres : v % 354294 = 326839 :=
    lateLinearOddResidue (m := 11) (by omega) hv (by decide) (by decide) (by decide) hshape
  let w := 2017 + 2187 * (v / 354294)
  have hwmod : w % 2187 = 2017 := by dsimp [w]; rw [Nat.add_mul_mod_self_left]
  have hw : v = 162 * w + 85 := by
    have h := Nat.mod_add_div v 354294
    rw [hres] at h
    calc
      v = 326839 + 354294 * (v / 354294) := h.symm
      _ = 162 * w + 85 := by dsimp [w]; ring
  have hpos : 0 < w := by dsimp [w]; positivity
  have hprice := lateLinearRawBudgetWide (scale := 81) hprofile (by decide) (by decide) hshape hw
  have hcore : P (2 * w + 6) ↔ P (162 * w + 85) := by
    by_cases h7 : w % 128 = 0
    · exact triplingLateClock79_positiveTail hp hW.2.1 hpos (Nat.dvd_of_mod_eq_zero h7)
        (lateLinearRankBudget hW (by decide) hprice) hbelow
    · exact triplingLateClock79_rangeCharts hp hW hwmod h7
        ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 28 ≤ 2 ^ 30)).trans hprice) hbelow
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

private theorem lateClock78Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 78 D 243 721) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨15726901953899762583883, 1897907145937393292, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨206729937253738116645657, 74843899900278966098, by decide, by decide, by decide, by decide⟩⟩

/-- The clock-78 upper arm is the comparison of a cheaper helper with
reference 28. This reduces the positive high-tail threshold to nine bits. -/
theorem triplingAgreement_of_lateClock78 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 78 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock78Row hD
  have hres : v % 1062882 = 122237 :=
    lateLinearOddResidue (m := 12) (by omega) hv (by decide) (by decide) (by decide) hshape
  let w := 251 + 2187 * (v / 1062882)
  have hwmod : w % 2187 = 251 := by dsimp [w]; rw [Nat.add_mul_mod_self_left]
  have hw : v = 486 * w + 251 := by
    have h := Nat.mod_add_div v 1062882
    rw [hres] at h
    calc
      v = 122237 + 1062882 * (v / 1062882) := h.symm
      _ = 486 * w + 251 := by dsimp [w]; ring
  have hmin : 3 ≤ w := by dsimp [w]; omega
  have hprice := lateLinearRawBudgetWide (scale := 243) hprofile (by decide) (by decide) hshape hw
  have hfuel : 2 ^ 26 * w ≤ W (2 ^ d * u) := lateLinearRankBudget hW (by decide) hprice
  have hcore : P (2 * w + 4) ↔ P (486 * w + 251) := by
    by_cases h9 : w % 512 = 0
    · exact triplingLateClock78_positiveTail hp hW.2.1 (Nat.lt_of_lt_of_le (by decide) hmin)
        (Nat.dvd_of_mod_eq_zero h9) hfuel hbelow
    · exact (triplingLateClock78_shortAttachment hp hW hwmod h9
        ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 27 ≤ 2 ^ 30)).trans hprice) hbelow).trans
        (triplingLateClock78_upperAttachment hW.2.1 hmin hfuel hbelow)
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

private theorem lateClock77Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 77 D 729 1199) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨15726901953899762583883, 3795814291874786584, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨55614209801909469807385, 40268810669045572987, by decide, by decide, by decide, by decide⟩⟩

/-- Exact affine comparisons for the short cofactors, then the paid entries
for the middle and unbounded high ranges, cover the full late clock 77. -/
theorem triplingAgreement_of_lateClock77 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 77 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock77Row hD
  have hres : v % 3188646 = 775915 :=
    lateLinearOddResidue (m := 13) (by omega) hv (by decide) (by decide) (by decide) hshape
  let w := 532 + 2187 * (v / 3188646)
  have hwmod : w % 2187 = 532 := by dsimp [w]; rw [Nat.add_mul_mod_self_left]
  have hw : v = 1458 * w + 259 := by
    have h := Nat.mod_add_div v 3188646
    rw [hres] at h
    calc
      v = 775915 + 3188646 * (v / 3188646) := h.symm
      _ = 1458 * w + 259 := by dsimp [w]; ring
  have hwPos : 0 < w := by dsimp [w]; omega
  have hprice : 2 ^ 31 * w ≤ 2 ^ d * u := by
    apply lateLinearPrice (scale := 729) hshape hw
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hcore : P (2 * w + 2) ↔ P (1458 * w + 259) := by
    by_cases hshort : w % 128 ≠ 0
    · exact triplingLateClock77_shortCofactor hp hW hwmod hshort hprice hbelow
    obtain ⟨e, t, hfactor, ht⟩ := adaptive_exists_odd_part w hwPos
    by_cases hhigh : 17 ≤ e
    · exact triplingLateClock77_positiveTail hp hW.2.1 hwPos
        ((Nat.pow_dvd_pow 2 hhigh).trans (hfactor ▸ dvd_mul_right (2 ^ e) t))
        (lateLinearRankBudget hW (by decide) hprice) hbelow
    have hmid : 7 ≤ e := by
      by_contra! he
      have hdvd : 2 ^ (e + 1) ∣ w :=
        (Nat.pow_dvd_pow 2 (by omega : e + 1 ≤ 7)).trans (Nat.dvd_of_mod_eq_zero (not_not.mp hshort))
      obtain ⟨k, hk⟩ := hdvd
      have heq : 2 ^ e * t = 2 ^ e * (2 * k) := by rw [← hfactor, hk, pow_succ, mul_assoc]
      have htEven := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) heq
      rcases ht with ⟨j, hj⟩
      omega
    exact triplingLateClock77_middle hp hW hfactor ht hwmod hmid (by omega)
      ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 30 ≤ 2 ^ 31)).trans hprice) hbelow
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

private theorem lateClock76Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 76 D 729 2398) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨15726901953899762583883, 7591628583749573168, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨55614209801909469807385, 80537621338091145974, by decide, by decide, by decide, by decide⟩⟩

/-- The low affine paths and the two paid reference changes exhaust the
late clock-76 cofactors. -/
theorem triplingAgreement_of_lateClock76 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 76 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock76Row hD
  have hres : v % 3188646 = 3146153 :=
    lateLinearOddResidue (m := 13) (by omega) hv (by decide) (by decide) (by decide) hshape
  let w := 2157 + 2187 * (v / 3188646)
  have hwmod : w % 2187 = 2157 := by dsimp [w]; rw [Nat.add_mul_mod_self_left]
  have hw : v = 1458 * w + 1247 := by
    have h := Nat.mod_add_div v 3188646
    rw [hres] at h
    calc
      v = 3146153 + 3188646 * (v / 3188646) := h.symm
      _ = 1458 * w + 1247 := by dsimp [w]; ring
  have hwPos : 0 < w := by dsimp [w]; omega
  have hprice : 2 ^ 29 * w ≤ 2 ^ d * u := by
    apply lateLinearPrice (scale := 729) hshape hw
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hcore : P (2 * w + 5) ↔ P (1458 * w + 1247) := by
    by_cases hshort : w % 256 ≠ 0
    · exact triplingLateClock76_shortAttachment hp hW hwmod hshort hprice hbelow
    exact triplingLateClock76_positiveTail hp hW.2.1 hwPos (Nat.dvd_of_mod_eq_zero (not_not.mp hshort))
      (lateLinearRankBudget hW (by decide) hprice) hbelow
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

/-- A single checked affine comparison on the forced ternary progression
lifts to every admissible base in a late profile. The phase, clock, helper
budget and affine progression can all vary. -/
private theorem lateLinearUniformReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D u g v k p w₀ r a offset : ℕ}
    (row : LateClockLinearRow g D (3 ^ k) offset)
    (hphase : D = d + 2 ∨ D = d + 3) (hg : 2 ≤ g) (hm : k + 7 ≤ D)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hw₀ : w₀ < 2187) (hc : offset + r = 3 ^ k * a)
    (hv₀ : Odd (2 * 3 ^ k * w₀ + r))
    (hv₀small : 2 * 3 ^ k * w₀ + r < 2 * 3 ^ (k + 7))
    (hseed : (1 + 2 ^ g * (2 * 3 ^ k * w₀ + r)) % 3 ^ (k + 7) = 0)
    (hcoeff : 2 ^ p * 3 ^ D ≤ (2 * 3 ^ k) * 2 ^ (d + g))
    (hcore : ∀ {w}, w % 2187 = w₀ → 2 ^ p * w ≤ 2 ^ d * u →
      TriplingAgreementBelowWith W P (2 ^ d * u) →
      (P (2 * w + a) ↔ P (2 * 3 ^ k * w + r)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres := lateLinearOddResidue hm hv hv₀ hv₀small hseed hshape
  let w := w₀ + 2187 * (v / (2 * 3 ^ (k + 7)))
  have hwmod : w % 2187 = w₀ := by
    dsimp [w]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw₀]
  have hw : v = 2 * 3 ^ k * w + r := by
    have h := Nat.mod_add_div v (2 * 3 ^ (k + 7))
    rw [hres] at h
    calc
      v = 2 * 3 ^ k * w₀ + r + (2 * 3 ^ (k + 7)) * (v / (2 * 3 ^ (k + 7))) := h.symm
      _ = 2 * 3 ^ k * w + r := by
        dsimp only [w]
        rw [pow_add]
        change 2 * 3 ^ k * w₀ + r + 2 * (3 ^ k * 2187) * (v / (2 * (3 ^ k * 2187))) =
          2 * 3 ^ k * (w₀ + 2187 * (v / (2 * (3 ^ k * 2187)))) + r
        ring
  exact lateLinearNormalize hp row (by positivity) hphase hg hshape hw hc
    (hcore hwmod (lateLinearPrice hshape hw hcoeff) hbelow)

private theorem lateClock75Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 75 D (3 ^ 7) 4067) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨15726901953899762583883, 15183257167499146336, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨17835277938952308097817, 51656253544669932739, by decide, by decide, by decide, by decide⟩⟩

/-- One affine path covers every cofactor at clock 75 on the late profiles. -/
theorem triplingAgreement_of_lateClock75 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 75 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock75Row hD
  refine lateLinearUniformReturn hp (k := 7) (p := 31) (w₀ := 1803) (r := 307) (a := 2)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock75_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock74Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 74 D (3 ^ 8) 5947) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨15726901953899762583883, 30366514334998292672, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨17835277938952308097817, 103312507089339865478, by decide, by decide, by decide, by decide⟩⟩

/-- One affine path covers every cofactor at clock 74 on the late profiles. -/
theorem triplingAgreement_of_lateClock74 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 74 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock74Row hD
  refine lateLinearUniformReturn hp (k := 8) (p := 31) (w₀ := 837) (r := 7175) (a := 2)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock74_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock73Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 73 D (3 ^ 9) 5333) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨6282168988160472156491, 24260032292825798941, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨8390544973213017670425, 97206025047167371747, by decide, by decide, by decide, by decide⟩⟩

/-- One affine path covers every cofactor at clock 73 on the late profiles. -/
theorem triplingAgreement_of_lateClock73 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 73 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock73Row hD
  refine lateLinearUniformReturn hp (k := 9) (p := 38) (w₀ := 1651) (r := 34033) (a := 2)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock73_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock72Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 72 D (3 ^ 9) 10666) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨1559802505290826942795, 12047068208480811479, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨3668178490343372456729, 84993060962822384285, by decide, by decide, by decide, by decide⟩⟩

/-- One affine path covers every cofactor at clock 72 on the late profiles. -/
theorem triplingAgreement_of_lateClock72 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 72 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock72Row hD
  refine lateLinearUniformReturn hp (k := 9) (p := 38) (w₀ := 23) (r := 9017) (a := 1)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock72_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock71Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 71 D (3 ^ 10) 1649) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨1559802505290826942795, 24094136416961622958, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1306995248908549849881, 60567132794132409361, by decide, by decide, by decide, by decide⟩⟩

theorem triplingAgreement_of_lateClock71 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 71 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock71Row hD
  refine lateLinearUniformReturn hp (k := 10) (p := 43) (w₀ := 1837) (r := 116449) (a := 2)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock71_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock70Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 70 D (3 ^ 10) 3298) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨379210884573415639371, 11715276456752459513, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨126403628191138546457, 11715276456752459513, by decide, by decide, by decide, by decide⟩⟩

theorem triplingAgreement_of_lateClock70 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 70 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock70Row hD
  refine lateLinearUniformReturn hp (k := 10) (p := 43) (w₀ := 395) (r := 55751) (a := 1)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock70_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock69Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 69 D (3 ^ 10) 6596) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨379210884573415639371, 23430552913504919026, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨126403628191138546457, 23430552913504919026, by decide, by decide, by decide, by decide⟩⟩

theorem triplingAgreement_of_lateClock69 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 69 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock69Row hD
  refine lateLinearUniformReturn hp (k := 10) (p := 42) (w₀ := 1884) (r := 52453) (a := 1)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock69_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock68Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 68 D (3 ^ 10) 13192) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨84062979394062813515, 10388109449839051649, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨126403628191138546457, 46861105827009838052, by decide, by decide, by decide, by decide⟩⟩

theorem triplingAgreement_of_lateClock68 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 68 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock68Row hD
  refine lateLinearUniformReturn hp (k := 10) (p := 41) (w₀ := 488) (r := 45857) (a := 1)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock68_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock67Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 67 D (3 ^ 10) 26384) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨84062979394062813515, 20776218899678103298, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨126403628191138546457, 93722211654019676104, by decide, by decide, by decide, by decide⟩⟩

theorem triplingAgreement_of_lateClock67 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 67 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock67Row hD
  refine lateLinearUniformReturn hp (k := 10) (p := 37) (w₀ := 2070) (r := 32665) (a := 1)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock67_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock66Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 66 D (3 ^ 10) 52768) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨10276003099224607051, 5079441422185420193, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨52616651896300339993, 78025434176526992999, by decide, by decide, by decide, by decide⟩⟩

theorem triplingAgreement_of_lateClock66 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 66 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock66Row hD
  refine lateLinearUniformReturn hp (k := 10) (p := 39) (w₀ := 860) (r := 6281) (a := 1)
    row hphase (by decide) (by omega) hv hshape (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (triplingLateClock66_uniform hp hW) hbelow
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem lateClock65Row {D : ℕ} (hD : D = 41 ∨ D = 42) :
    Nonempty (LateClockLinearRow 65 D (3 ^ 10) 105536) := by
  rcases hD with rfl | rfl
  · exact ⟨⟨10276003099224607051, 10158882844370840386, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨15723163748881236761, 46631879221541626789, by decide, by decide, by decide, by decide⟩⟩

/-- Three checked signed strips at clock 65 on the late profiles. -/
def TriplingLateClock65SignedCovered (v : ℕ) : Prop :=
  ∃ w : ℕ, v = 118098 * w + 71611 ∧ w % 2187 = 626 ∧
    (2 ^ 48 ∣ w + 2 ∨ 2 ^ 45 ∣ w + 1 ∨ 2 ^ 32 ∣ w + 3)

theorem triplingAgreement_of_lateClock65SignedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hcovered : TriplingLateClock65SignedCovered v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hD, hphase⟩ := lateLinearProfileBounds hprofile
  obtain ⟨row⟩ := lateClock65Row hD
  obtain ⟨w, hw, hres, hshift⟩ := hcovered
  have hprice : 2 ^ 30 * w ≤ 2 ^ d * u := by
    apply lateLinearPrice (scale := 3 ^ 10) hshape hw
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hcore : P (2 * w + 3) ↔ P (118098 * w + 71611) := by
    rcases hshift with htwo | hone | hthree
    · exact triplingLateClock65_shiftTwoTail hp hW htwo hprice hbelow
    · exact triplingLateClock65_shiftOneTail hp hW hone hres hprice
        (fun _ ho hunit hfund => triplingOddNine_of_unitWithBudget hp hW ho hunit hfund hbelow)
        hbelow
    · exact triplingLateClock65_shiftThreeTail hp hW hthree hprice hbelow
  exact lateLinearNormalize hp row (by decide) hphase (by decide) hshape hw (by decide) hcore

#print axioms triplingAgreement_of_lateClock83
#print axioms triplingAgreement_of_lateClock82

#print axioms triplingAgreement_of_lateClock81
#print axioms triplingAgreement_of_lateClock80
#print axioms triplingAgreement_of_lateClock79
#print axioms triplingAgreement_of_lateClock78
#print axioms triplingAgreement_of_lateClock77
#print axioms triplingAgreement_of_lateClock76
#print axioms triplingAgreement_of_lateClock75
#print axioms triplingAgreement_of_lateClock74
#print axioms triplingAgreement_of_lateClock73
#print axioms triplingAgreement_of_lateClock72
#print axioms triplingAgreement_of_lateClock71
#print axioms triplingAgreement_of_lateClock70
#print axioms triplingAgreement_of_lateClock69
#print axioms triplingAgreement_of_lateClock68
#print axioms triplingAgreement_of_lateClock67
#print axioms triplingAgreement_of_lateClock66
#print axioms triplingAgreement_of_lateClock65SignedCovered

end CollatzConjecture
