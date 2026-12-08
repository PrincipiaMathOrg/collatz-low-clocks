import Collatz.Ledger.TriplingClockFiftyNineReturn
import Collatz.Ledger.TriplingClockFortyFiveShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

private theorem clock36Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The references minus ten ninths and minus eleven give a light attachment
to a negative phase determined by the available binary precision. -/
theorem triplingNegativePhase_of_rationalEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h k : ℕ} (hr : (2 ^ (8 + k) * h) % 243 = 181) (hprice : 2 ^ (8 + k) * h ≤ 9 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P h ↔ P (3 ^ (4 + k) * h - 1) := by
  let x := 2 ^ k * h
  have hpow : 2 ^ (8 + k) * h = 256 * x := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 8 = 256 by decide]
  rw [hpow] at hr hprice
  let c := (256 * x - 10) / 9
  have hc : 9 * c + 10 = 256 * x := by dsimp [c]; omega
  have hcPos : 0 < c := by omega
  have hxPos : 0 < x := by omega
  have hhPos : 0 < h := by
    by_contra! he
    simp [x, show h = 0 by omega] at hxPos
  have hc16 : c % 16 = 6 := by omega
  have hc27 : c % 27 = 19 := by omega
  have hc9 : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 27), hc27]
  have he : c % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), hc16]
  have h1 : c % 243 ≠ 1 := by
    intro h1
    have hmod := Nat.mod_mod_of_dvd c (by decide : 27 ∣ 243)
    rw [h1, hc27] at hmod
    omega
  have h17 : c % 243 ≠ 226 := by
    intro h17
    have hmod := Nat.mod_mod_of_dvd c (by decide : 27 ∣ 243)
    rw [h17, hc27] at hmod
    omega
  have hcheaper : W c < W b := by
    rw [triplingEvenHelper_weight_of_residues hW he (by omega) (by omega) h1 h17]
    exact (show c < b by omega).trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))
  have hc' : (9 : ℤ) * (c : ℤ) + 10 = 256 * (x : ℤ) := by exact_mod_cast hc
  have hl : (3 : ℤ) ^ 2 * (c : ℤ) = -10 + 2 ^ (8 + 0 : ℕ) * (x : ℤ) := by
    norm_num
    omega
  have hu : (1 : ℤ) * ((9 * c - 1 : ℕ) : ℤ) = -11 + 2 ^ (8 + 0 : ℕ) * (x : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    omega
  have hleft := triplingRationalReplay_scaled (m := 2) (k := 0) (g := 8) (E := 0)
    (A := 0) (a := -10) (by decide) hl (by decide) (by decide)
  have hright := shortcutRational_lift_numerator (D := 1) (a := -11) (z := -1) (k := 8) (H := 0)
    (e := 4) (by decide) hu (by decide) (by decide)
  simp only [pow_zero, one_mul, zero_add] at hleft
  have hR : shortcutStep^[8] (9 * c - 1) = 81 * x - 1 := by
    have hcast : (↑(shortcutStep^[8] (9 * c - 1)) : ℤ) = ((81 * x - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 81 * x)]
      push_cast
      omega
    exact_mod_cast hcast
  have hshift : P (81 * x - 1) ↔ P (3 ^ (4 + k) * h - 1) := by
    rw [show 81 * x = 2 ^ k * (81 * h) by dsimp [x]; ring,
      show 3 ^ (4 + k) * h = 3 ^ k * (81 * h) by rw [pow_add]; norm_num; ring]
    exact clock36Label hp (adaptive_odd_shift k (81 * h) (by positivity))
  exact (clock36Label hp (shortcutFork_halvings k h)).symm.trans ((clock36Label hp hleft).symm.trans
    ((hbelow c hcPos hc9 hcheaper).trans ((clock36Label hp hR).trans hshift)))

theorem triplingNegativePhaseFive_of_rationalEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h : ℕ} (hr : h % 243 = 35) (hprice : 57 * h ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P h ↔ P (243 * h - 1) := by
  exact triplingNegativePhase_of_rationalEntry hp hW (k := 1) (by norm_num; omega)
    (by norm_num; omega) hbelow

private theorem clock36EvenChecked :
    earlySignedCheck ⟨2 ^ 8 * 161243, 2 ^ 8 * 172186884⟩ ⟨161243, 172186884⟩
      0 (7, 0) ⟨1, 324⟩
      [⟨27, 4, 0, 3, false, 0, 2, true⟩,
       ⟨27, 5, 0, 3, false, 2, 3, true⟩,
       ⟨3, 2, 0, 1, false, 3, 0, true⟩,
       ⟨171, 8, 0, 2, true, 0, 6, true⟩,
       ⟨352, 9, 0, 0, false, 2, 3, false⟩,
       ⟨5626, 13, 0, 0, false, 7, 11, false⟩,
       ⟨1054, 9, 1, 0, true, 13, 9, false⟩,
       ⟨5592, 13, 0, 1, false, 7, 11, false⟩,
       ⟨18874, 10, 3, 0, false, 11, 8, false⟩,
       ⟨1811908, 15, 4, 0, true, 7, 12, false⟩,
       ⟨84934, 9, 5, 0, false, 11, 5, false⟩] = true := by decide

private theorem clock36OddChecked :
    earlySignedCheck ⟨2 ^ 8 * 86254685, 2 ^ 8 * 172186884⟩ ⟨86254685, 172186884⟩
      0 (1, 0) ⟨163, 324⟩
      [⟨5859, 4, 0, 3, false, 0, 2, true⟩,
       ⟨11691, 5, 0, 3, false, 2, 3, true⟩,
       ⟨1461, 2, 0, 1, false, 3, 0, true⟩,
       ⟨186976, 9, 0, 0, false, 2, 9, false⟩,
       ⟨11966430, 15, 0, 1, false, 7, 13, false⟩,
       ⟨560926, 9, 1, 0, true, 14, 8, false⟩,
       ⟨2991576, 13, 0, 1, false, 7, 11, false⟩,
       ⟨10096570, 10, 3, 0, false, 11, 8, false⟩,
       ⟨969270724, 15, 4, 0, true, 7, 12, false⟩,
       ⟨6389236, 3, 7, 0, false, 12, 0, false⟩] = true := by decide

/-- The even cofactor progression uses a light rational final comparison
in place of the transported anchor that can meet the dyadic charge. -/
theorem triplingClock36_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 161243) (hraw : 2 ^ 8 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 370198) / 531441) ↔ P v := by
  let t := v / 86093442
  let j := t / 2
  have hv : v = 161243 + 86093442 * t := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  by_cases he : t % 2 = 0
  · have hbase : v = 161243 + 172186884 * j := by dsimp [j]; omega
    have hx : (v + 370198) / 531441 = 1 + 324 * j := by omega
    have hfund : (⟨2 ^ 8 * 161243, 2 ^ 8 * 172186884⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 8 * 161243 + (2 ^ 8 * 172186884) * j ≤ b
      rwa [mul_assoc, ← mul_add, ← hbase]
    have hcmp := earlySignedCheck_sound hp hW clock36EvenChecked j hfund hbelow
    change P (1 + 324 * j) ↔ P (161243 + 172186884 * j) at hcmp
    rwa [← hx, ← hbase] at hcmp
  · have hbase : v = 86254685 + 172186884 * j := by dsimp [j]; omega
    have hx : (v + 370198) / 531441 = 163 + 324 * j := by omega
    have hfund : (⟨2 ^ 8 * 86254685, 2 ^ 8 * 172186884⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 8 * 86254685 + (2 ^ 8 * 172186884) * j ≤ b
      rwa [mul_assoc, ← mul_add, ← hbase]
    have hcmp := earlySignedCheck_sound hp hW clock36OddChecked j hfund hbelow
    change P (163 + 324 * j) ↔ P (86254685 + 172186884 * j) at hcmp
    rwa [← hx, ← hbase] at hcmp

theorem triplingAgreement_of_clockThirtySixReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 161243 :=
    triplingUpperCofactorResidue (m := 16) (r := 161243) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock36_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 8 + 28 ≤ 36) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 12) (E := 0) (A := 370198) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 370198 v, show (3 : ℕ) ^ 12 = 531441 by decide] using hcmp

#print axioms triplingNegativePhase_of_rationalEntry
#print axioms triplingNegativePhaseFive_of_rationalEntry
#print axioms triplingClock36_cofactor
#print axioms triplingAgreement_of_clockThirtySixReturn

end CollatzConjecture
