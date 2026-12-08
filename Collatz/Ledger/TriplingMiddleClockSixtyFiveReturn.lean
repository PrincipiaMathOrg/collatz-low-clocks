import Collatz.Ledger.TriplingAffineCofactorCharts
import Collatz.Ledger.TriplingMiddleClockSixtyFiveSigned
import Collatz.Ledger.TriplingRationalFiveCycle

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

private abbrev MiddleClock65Reference (D e E A : ℕ) : Prop :=
  (shortcutRationalNumeratorStep ((3 : ℤ) ^ D))^[65] 1 = (3 : ℤ) ^ (D - e) * ↑A ∧
    shortcutRationalOddCount ((3 : ℤ) ^ D) 65 1 = D - e + E

private theorem middle65LandingReplay {D e E A u v : ℕ} (he : e ≤ D)
    (href : MiddleClock65Reference D e E A) (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) :
    3 ^ e * shortcutStep^[65] u = A + 3 ^ E * v := by
  have hD : ((3 : ℤ) ^ D) % 2 = 1 := Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have hs : (3 : ℤ) ^ D * ↑u = 1 + 2 ^ (65 + 0) * ↑v := by exact_mod_cast hshape
  have h := shortcutRational_lift_numerator hD hs href.1 href.2
  have hf : (3 : ℤ) ^ (D - e) * 3 ^ e = 3 ^ D := by rw [← pow_add, Nat.sub_add_cancel he]
  have heq : (3 : ℤ) ^ (D - e) * (3 ^ e * (shortcutStep^[65] u : ℤ)) =
      (3 : ℤ) ^ (D - e) * ((A : ℤ) + 3 ^ E * (v : ℤ)) := by
    rw [← mul_assoc, hf, h, pow_zero, one_mul, pow_add, mul_add, mul_assoc]
  exact_mod_cast (mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (D - e) ≠ 0) heq)

/-- The first middle cohort at clock 65 has a free odd-parent landing. -/
theorem triplingMiddle65_freeLanding {D u v : ℕ} (hD : D = 26 ∨ D = 27)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) : shortcutStep^[65] u = 1 + 3 * v := by
  have href : MiddleClock65Reference D 0 1 1 := by rcases hD with rfl | rfl <;> decide
  simpa only [pow_zero, pow_one, one_mul] using middle65LandingReplay (Nat.zero_le D) href hshape

/-- In phases 31 and 32 the normalized lower arm is the offset-13 translate. -/
theorem triplingMiddle65_lowLanding {D u v : ℕ} (hD : D = 31 ∨ D = 32)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) : shortcutStep^[65] u = v + 13 := by
  have href : MiddleClock65Reference D 0 0 13 := by rcases hD with rfl | rfl <;> decide
  simpa only [pow_zero, one_mul, Nat.add_comm 13 v] using
    middle65LandingReplay (Nat.zero_le D) href hshape

/-- Phases 33 and 34 have one common adjacent lower landing. -/
theorem triplingMiddle65_adjacentLanding {D u v : ℕ} (hD : D = 33 ∨ D = 34)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) : shortcutStep^[65] u = v + 1 := by
  have href : MiddleClock65Reference D 0 0 1 := by rcases hD with rfl | rfl <;> decide
  simpa only [pow_zero, one_mul, Nat.add_comm 1 v] using
    middle65LandingReplay (Nat.zero_le D) href hshape

/-- The six highest middle phases share a scaled offset-47 landing. -/
theorem triplingMiddle65_highLanding {D u v : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) : 27 * shortcutStep^[65] u = v + 47 := by
  have href : MiddleClock65Reference D 3 0 47 := by interval_cases D <;> decide
  simpa only [show (3 : ℕ) ^ 3 = 27 by decide, pow_zero, one_mul, Nat.add_comm 47 v] using
    middle65LandingReplay (by omega) href hshape

/-- Extrapolate the exact raw budget from one upper bound on the phase.
The price is valid for all smaller phases under either choice of `d`. -/
theorem triplingMiddle65_price {N loss C d D u v : ℕ} (hD : D ≤ N)
    (hbound : (3 : ℕ) ^ N ≤ 2 ^ (N + loss)) (hC : C + loss ≤ 62)
    (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) : 2 ^ C * v ≤ 2 ^ d * u := by
  have hpow : (3 : ℕ) ^ D ≤ 2 ^ (D + loss) := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (N - D)) _ (by positivity)
    calc
      _ ≤ 3 ^ D * 3 ^ (N - D) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ N := by rw [← pow_add, Nat.add_sub_of_le hD]
      _ ≤ 2 ^ (N + loss) := hbound
      _ = _ := by rw [← pow_add, show D + loss + (N - D) = N + loss by omega]
  have hcoef : (3 : ℕ) ^ D * 2 ^ C ≤ 2 ^ (d + 65) := calc
    _ ≤ 2 ^ (D + loss) * 2 ^ C := Nat.mul_le_mul_right _ hpow
    _ = 2 ^ (D + loss + C) := by rw [pow_add (2 : ℕ) (D + loss) C]
    _ ≤ 2 ^ (d + 65) := Nat.pow_le_pow_right (by decide) (by omega)
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 65) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right _ hcoef).trans (Nat.le_add_left _ _)

/-- The same forced ternary residue applies to each middle clock-65 cohort. -/
theorem triplingMiddle65_cofactor {D u v : ℕ} (hD : 5 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) : v % 243 = 169 := by
  have hd : (243 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hr : Nat.ModEq 243 (1 + 2 ^ 65 * v) (1 + 2 ^ 65 * 169) := by
    change (1 + 2 ^ 65 * v) % 243 = (1 + 2 ^ 65 * 169) % 243
    rw [← hshape, Nat.mod_eq_zero_of_dvd hd]
    decide
  exact (Nat.ModEq.add_left_cancel' 1 hr).cancel_left_of_coprime
    ((by decide : Nat.Coprime 243 2).pow_right 65)

private theorem middle65ReturnLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Consume a comparison at the normalized clock-65 landings. -/
theorem triplingMiddle65_join {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D u v : ℕ} (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hcore : P (shortcutStep^[65] u) ↔ P v) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 65 * v by positivity)) hshape
  have hl := (middle65ReturnLabel hp (shortcutFork_halvings d u)).trans
    (middle65ReturnLabel hp (rfl : shortcutStep^[65] u = shortcutStep^[65] u))
  have hr := triplingUpperHalving_upperLabel hp hu (by decide) hphase hshape
  exact hl.trans (hcore.trans hr.symm)

theorem triplingAgreement_of_middle65Free {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D u v : ℕ} (hD : D = 26 ∨ D = 27) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hv : Odd v) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have he : Even (1 + 3 * v) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hv; omega)
  have hstep : shortcutStep (1 + 3 * v) = shortcutStep v := by
    rw [shortcutStep, ite_eq_left he, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    rw [Nat.add_comm 1]
  apply triplingMiddle65_join hp hphase hshape
  rw [triplingMiddle65_freeLanding hD hshape]
  exact (middle65ReturnLabel hp (k := 1) hstep).trans (hp v).symm

private def middle65AdjacentFamily : TriplingAffineCofactorFamily := ⟨486, 169, 2 ^ 27, 1, 1, 1, 0⟩

private def middle65AdjacentChart : TriplingAffineCofactorChart :=
  ⟨0, 0, [⟨2034, 3, 0, 2, false, 1, 3, true⟩, ⟨1040364, 12, 0, 4, false, 0, 9, true⟩,
    ⟨8128, 5, 0, 0, true, 7, 0, true⟩], (5, 1)⟩

theorem triplingAgreement_of_middle65AdjacentReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : D = 33 ∨ D = 34) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hmod : Nat.ModEq 243 v 169 := triplingMiddle65_cofactor (by omega) hshape
  have hodd : Nat.ModEq 2 v 169 := Nat.odd_iff.mp hv
  have hres : v % 486 = 169 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 243)).mp ⟨hodd, hmod⟩
  have hraw := triplingMiddle65_price (N := 40) (loss := 24) (C := 27) (d := d)
    (by omega : D ≤ 40) (by decide) (by decide) hphase hshape
  have hcore : P (v + 1) ↔ P v := by
    simpa [middle65AdjacentFamily] using triplingAgreement_of_affineCofactorChart
      (f := middle65AdjacentFamily) (r := middle65AdjacentChart) hp hW
      (by decide) hres (by simp [middle65AdjacentChart, Nat.mod_one]) hraw hbelow
  apply triplingMiddle65_join hp hphase hshape
  rwa [triplingMiddle65_adjacentLanding hD hshape]

theorem triplingAgreement_of_middle65LowReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : D = 31 ∨ D = 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hdiv : 16 ∣ v + 13)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨w, hw⟩ := hdiv
  have hraw := triplingMiddle65_price (N := 32) (loss := 19) (C := 32) (d := d)
    (by omega : D ≤ 32) (by decide) (by decide) hphase hshape
  have hcore := triplingMiddle65_lowShortReturn hp hW hw (triplingMiddle65_cofactor (by omega) hshape) hraw hbelow
  apply triplingMiddle65_join hp hphase hshape
  rw [triplingMiddle65_lowLanding hD hshape, hw]
  exact (middle65ReturnLabel hp (shortcutFork_halvings 4 w)).trans hcore

theorem triplingAgreement_of_middle65HighReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hdiv : 110592 ∣ v + 47)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨w, hw⟩ := hdiv
  have hland : shortcutStep^[65] u = 4096 * w := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (27 : ℕ))
    rw [triplingMiddle65_highLanding hD hmax hshape, hw, ← mul_assoc,
      show (27 : ℕ) * 4096 = 110592 by decide]
  have hraw := triplingMiddle65_price (N := 40) (loss := 24) (C := 32) (d := d)
    hmax (by decide) (by decide) hphase hshape
  have hcore := triplingMiddle65_highSignedTail hp hW (by omega) hw
    (triplingMiddle65_cofactor (by omega) hshape) hraw hbelow
  apply triplingMiddle65_join hp hphase hshape
  rw [hland]
  exact (middle65ReturnLabel hp (shortcutFork_halvings 12 w)).trans hcore

#print axioms triplingMiddle65_adjacentLanding
#print axioms triplingMiddle65_price
#print axioms triplingMiddle65_cofactor
#print axioms triplingMiddle65_join
#print axioms triplingAgreement_of_middle65Free
#print axioms triplingAgreement_of_middle65AdjacentReturn
#print axioms triplingAgreement_of_middle65LowReturn
#print axioms triplingAgreement_of_middle65HighReturn

end CollatzConjecture
