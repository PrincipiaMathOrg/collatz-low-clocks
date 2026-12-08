import Collatz.Ledger.TriplingClockTwentyFiveDyadicReturn
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149SecondaryNearOne
import Collatz.Ledger.TriplingRationalFiveCycle

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private theorem clock25NearOneIterateLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Two lifts of the positive reference share a phase sequence when they have the
same odd cofactor. Only the allowance at the larger phase index is needed. -/
theorem triplingAgreement_of_commonPositiveLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w A B m n : ℕ} (hw : Odd w)
    (hA : 16 ≤ A + 2 * m - 2) (hB : 16 ≤ B + 2 * n - 2)
    (hprice : triplingPositiveProtectedPhasePrice (max (A + 2 * m - 2) (B + 2 * n - 2)) * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 ^ A * (3 ^ m * w)) ↔ P (1 + 2 ^ B * (3 ^ n * w)) := by
  let a := A + 2 * m - 2
  let z := B + 2 * n - 2
  have hleft := triplingPositive_flatLiftLabel hp hw (a := A) (m := m) (by omega)
  have hright := triplingPositive_flatLiftLabel hp hw (a := B) (m := n) (by omega)
  change P _ ↔ P (triplingPositiveFlatPhase w a) at hleft
  change P _ ↔ P (triplingPositiveFlatPhase w z) at hright
  change triplingPositiveProtectedPhasePrice (max a z) * w ≤ b at hprice
  refine hleft.trans (Iff.trans ?_ hright.symm)
  by_cases h : a ≤ z
  · have hfund : triplingPositiveProtectedPhasePrice z * w ≤ b := by rwa [max_eq_right h] at hprice
    exact triplingPositive_lightFlatWindow hp hW hw hA h hfund hbelow
  · have hz : z ≤ a := by omega
    have hfund : triplingPositiveProtectedPhasePrice a * w ≤ b := by rwa [max_eq_left hz] at hprice
    exact (triplingPositive_lightFlatWindow hp hW hw hB hz hfund hbelow).symm

/-- The two-step growth of the protection price is dominated by the corresponding
growth in the available dyadic allowance. -/
theorem triplingPositiveProtectedPhasePrice_twoStep (z : ℕ) :
    triplingPositiveProtectedPhasePrice (z + 2) ≤ 4 * triplingPositiveProtectedPhasePrice z := by
  have he : (z + 2 - 1) / 2 - 4 ≤ (z - 1) / 2 - 4 + 1 := by omega
  unfold triplingPositiveProtectedPhasePrice
  calc
    _ ≤ 20 + (2 : ℕ) ^ 15 * 3 ^ ((z - 1) / 2 - 4 + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)) _
    _ ≤ _ := by rw [pow_succ]; omega

private theorem clock25NearOneCoefficient {h₀ z₀ r L h : ℕ} (hh : h₀ ≤ h)
    (he : 18 * triplingPositiveProtectedPhasePrice z₀ ≤ 2 ^ (h₀ + r) * 3 ^ L)
    (ho : 18 * triplingPositiveProtectedPhasePrice (z₀ + 1) ≤ 2 ^ (h₀ + r + 1) * 3 ^ L) :
    18 * triplingPositiveProtectedPhasePrice (z₀ + (h - h₀)) ≤ 2 ^ (h + r) * 3 ^ L := by
  have hiter (j : ℕ) :
      18 * triplingPositiveProtectedPhasePrice (z₀ + j) ≤ 2 ^ (h₀ + r + j) * 3 ^ L := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j < 2
      · have hcases : j = 0 ∨ j = 1 := by omega
        rcases hcases with rfl | rfl
        · simpa only [Nat.add_zero] using he
        · exact ho
      · have hj' : j - 2 < j := by omega
        have hprev := Nat.mul_le_mul_left 4 (ih (j - 2) hj')
        have hpow : (4 : ℕ) * (2 ^ (h₀ + r + (j - 2)) * 3 ^ L) = 2 ^ (h₀ + r + j) * 3 ^ L := by
          rw [show h₀ + r + j = 2 + (h₀ + r + (j - 2)) by omega, pow_add (2 : ℕ) 2]
          simp only [Nat.mul_assoc, show (2 : ℕ) ^ 2 = 4 by decide]
        calc
          _ = 18 * triplingPositiveProtectedPhasePrice ((z₀ + (j - 2)) + 2) := by
            rw [show z₀ + j = (z₀ + (j - 2)) + 2 by omega]
          _ ≤ 18 * (4 * triplingPositiveProtectedPhasePrice (z₀ + (j - 2))) :=
            Nat.mul_le_mul_left _ (triplingPositiveProtectedPhasePrice_twoStep _)
          _ ≤ _ := by rw [← hpow]; simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hprev
  have hn := hiter (h - h₀)
  rwa [show h₀ + r + (h - h₀) = h + r by omega] at hn

private theorem clock25NearOneRationalLink {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v t F r h w k L E p : ℕ} (hw : Odd w)
    (hv : Odd v) (hr : 1 ≤ r) (hsec : 3 * v + 1 = 2 ^ r * t)
    (ht : t = 1 + 2 ^ h * (3 ^ L * w)) (hF : 3 ^ 11 * F = 312308 + 2 ^ (r + 10) * t)
    (hclock : k ≤ h + r + 10)
    (hland : (shortcutRationalNumeratorStep (3 ^ 11))^[k] (312308 + 2 ^ (r + 10)) = 3 ^ 11)
    (hodd : shortcutRationalOddCount (3 ^ 11) k (312308 + 2 ^ (r + 10)) = p)
    (he : p + L = 11 + E)
    (hA : 16 ≤ h + 2 * L - 2) (hB : 16 ≤ (h + r + 10 - k) + 2 * E - 2)
    (hmax : (h + r + 10 - k) + 2 * E - 2 ≤ h + 2 * L - 2)
    (hcoef : 18 * triplingPositiveProtectedPhasePrice (h + 2 * L - 2) ≤ 2 ^ (h + r) * 3 ^ L)
    (hbudget : v ≤ 6 * b) (hbelow : TriplingAgreementBelowWith W P b) : P F ↔ P v := by
  let a := h + r + 10 - k
  have hnum : (3 : ℤ) ^ 11 * (F : ℤ) = (312308 + 2 ^ (r + 10)) +
      2 ^ (k + a) * (3 ^ L * (w : ℤ)) := by
    have hn : (3 : ℕ) ^ 11 * F = (312308 + 2 ^ (r + 10)) + 2 ^ (k + a) * (3 ^ L * w) := by
      rw [hF, ht, show k + a = r + 10 + h by dsimp [a]; omega, pow_add]
      ring
    exact_mod_cast hn
  have hlift := shortcutRational_lift_numerator (by decide : (3 : ℤ) ^ 11 % 2 = 1)
    (t := 3 ^ L * w) hnum hland hodd
  have hland' : shortcutStep^[k] F = 1 + 2 ^ a * (3 ^ E * w) := by
    have hc : (3 : ℤ) ^ p * (3 ^ L * (w : ℤ)) = 3 ^ 11 * (3 ^ E * (w : ℤ)) := by
      rw [← mul_assoc, ← pow_add, he, pow_add, mul_assoc]
    have hx : (shortcutStep^[k] F : ℤ) = 1 + 2 ^ a * (3 ^ E * (w : ℤ)) := by
      apply mul_left_cancel₀ (by decide : (3 : ℤ) ^ 11 ≠ 0)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlift
      rw [hlift, hc]
      ring
    exact_mod_cast hx
  have hsize := Nat.mul_le_mul_right w hcoef
  have hscale : 2 ^ (h + r) * 3 ^ L * w + 2 ^ r = 3 * v + 1 := by
    rw [hsec, ht, pow_add]
    ring
  have hprice : triplingPositiveProtectedPhasePrice (max (h + 2 * L - 2) (a + 2 * E - 2)) * w ≤ b := by
    rw [max_eq_left hmax]
    rw [Nat.mul_assoc] at hsize
    have hrpos : 0 < (2 : ℕ) ^ r := by positivity
    omega
  have hcommon := triplingAgreement_of_commonPositiveLift hp hW hw hA hB hprice hbelow
  have hcommon' : P t ↔ P (1 + 2 ^ a * (3 ^ E * w)) := by
    rw [ht]
    exact hcommon
  have hnum' : 3 * v + 1 = 2 * (2 ^ (r - 1) * t) := calc
    _ = 2 ^ r * t := hsec
    _ = 2 ^ ((r - 1) + 1) * t := congrArg (fun n : ℕ => 2 ^ n * t) (by omega)
    _ = _ := by rw [pow_succ]; ring
  have hvstep : shortcutStep v = 2 ^ (r - 1) * t := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hnum']
    omega
  have hvlabel : P v ↔ P t := (clock25NearOneIterateLabel hp (k := 1) hvstep).trans
    (clock25NearOneIterateLabel hp (shortcutFork_halvings (r - 1) t))
  exact (clock25NearOneIterateLabel hp hland').trans (hcommon'.symm.trans hvlabel.symm)

/-- A uniform threshold for both parities of the secondary precision. -/
def triplingClock25NearOneThreshold (r : ℕ) : ℕ :=
  if r = 1 then 46 else if r = 2 then 40 else if r = 3 then 36 else 32

private theorem clock25NearOne_secondOddFactor {v t h y : ℕ} (hv9 : v % 9 = 4) (hy : Odd y)
    (hsec : 3 * v + 1 = 4 * t) (ht : t = 1 + 2 ^ h * y) :
    ∃ w : ℕ, Odd w ∧ y = 9 * w := by
  have ht9 : t % 9 = 1 := by omega
  have hmod : (1 + 2 ^ h * y) % 9 = 1 := by rwa [← ht]
  have hd : 9 ∣ 2 ^ h * y := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  obtain ⟨w, hw⟩ := ((by decide : Nat.Coprime 9 2).pow_right h).dvd_of_dvd_mul_left hd
  refine ⟨w, Nat.odd_iff.mpr ?_, hw⟩
  have hy' := Nat.odd_iff.mp hy
  omega

theorem triplingAgreement_of_clockTwentyFiveNearOneCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v r h y t : ℕ} (hv : Odd v) (hy : Odd y) (hvr : v % 258280326 = 28898617)
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hh : triplingClock25NearOneThreshold r ≤ h)
    (hsec : 3 * v + 1 = 2 ^ r * t) (ht : t = 1 + 2 ^ h * y)
    (hbudget : v ≤ 6 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let F := (104444 + 2 ^ 10 * v) / 3 ^ 10
  let j := v / 258280326
  have hvj : v = 28898617 + 258280326 * j := by rw [← hvr]; exact (Nat.mod_add_div v 258280326).symm
  have hnum : 104444 + 2 ^ 10 * v = 3 ^ 10 * (501148 + 4478976 * j) := by
    rw [hvj]
    norm_num
    omega
  have hF10 : 3 ^ 10 * F = 104444 + 2 ^ 10 * v := by
    dsimp only [F]
    rw [hnum, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hF : 3 ^ 11 * F = 312308 + 2 ^ (r + 10) * t := calc
    _ = 3 * (3 ^ 10 * F) := by ring
    _ = 312308 + 2 ^ 10 * (3 * v + 1) := by rw [hF10]; ring
    _ = _ := by rw [hsec, pow_add]; ring
  interval_cases r
  · change 46 ≤ h at hh
    apply clock25NearOneRationalLink hp hW (k := 22) (L := 0) (E := 1) (p := 12) hy hv
      (by decide) hsec (by simpa using ht) hF (by omega) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) _ hbudget hbelow
    have hcoeff := clock25NearOneCoefficient (z₀ := 44) (r := 1) (L := 0) hh (by decide) (by decide)
    rwa [show 44 + (h - 46) = h + 2 * 0 - 2 by omega] at hcoeff
  · change 40 ≤ h at hh
    have hv9 : v % 9 = 4 := by
      rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 258280326), hvr]
    obtain ⟨w, hwodd, hw⟩ := clock25NearOne_secondOddFactor hv9 hy hsec ht
    have htw : t = 1 + 2 ^ h * (3 ^ 2 * w) := by
      rw [ht, hw, show (3 : ℕ) ^ 2 = 9 by decide]
    apply clock25NearOneRationalLink hp hW (h := h) (k := 18) (L := 2) (E := 0) (p := 9) hwodd hv
      (by decide) hsec htw hF (by omega) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) _ hbudget hbelow
    have hcoeff := clock25NearOneCoefficient (z₀ := 42) (r := 2) (L := 2) hh (by decide) (by decide)
    rwa [show 42 + (h - 40) = h + 2 * 2 - 2 by omega] at hcoeff
  · change 36 ≤ h at hh
    apply clock25NearOneRationalLink hp hW (k := 22) (L := 0) (E := 1) (p := 12) hy hv
      (by decide) hsec (by simpa using ht) hF (by omega) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) _ hbudget hbelow
    have hcoeff := clock25NearOneCoefficient (z₀ := 34) (r := 3) (L := 0) hh (by decide) (by decide)
    rwa [show 34 + (h - 36) = h + 2 * 0 - 2 by omega] at hcoeff
  · change 32 ≤ h at hh
    apply clock25NearOneRationalLink hp hW (k := 22) (L := 0) (E := 1) (p := 12) hy hv
      (by decide) hsec (by simpa using ht) hF (by omega) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) _ hbudget hbelow
    have hcoeff := clock25NearOneCoefficient (z₀ := 30) (r := 4) (L := 0) hh (by decide) (by decide)
    rwa [show 30 + (h - 32) = h + 2 * 0 - 2 by omega] at hcoeff

theorem triplingAgreement_of_clockTwentyFiveNearOneReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v r h y t : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hy : Odd y) (hh : triplingClock25NearOneThreshold r ≤ h)
    (hsec : 3 * v + 1 = 2 ^ r * t) (ht : t = 1 + 2 ^ h * y)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 258280326 = 28898617 :=
    triplingUpperCofactorResidue (m := 17) (r := 28898617) (by omega) (by decide) hshape hv (by decide)
  have hprice := triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6) hmax hD hshape (by decide)
  have hpath := triplingAgreement_of_clockTwentyFiveNearOneCofactor hp hW hv hy hres hr1 hr4 hh
    hsec ht (by simpa using hprice) hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hmax hD (by decide) hshape hadm hpath hbelow

#print axioms triplingAgreement_of_commonPositiveLift
#print axioms triplingPositiveProtectedPhasePrice_twoStep
#print axioms triplingAgreement_of_clockTwentyFiveNearOneCofactor
#print axioms triplingAgreement_of_clockTwentyFiveNearOneReturn

end CollatzConjecture
