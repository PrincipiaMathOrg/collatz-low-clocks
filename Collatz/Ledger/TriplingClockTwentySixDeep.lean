import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentyNineAffine

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000

private def clock26DeepBudget : EarlySignedAffine := ⟨2909942, 3826375⟩

private theorem clock26DeepChecked :
    earlySignedCheck clock26DeepBudget ⟨21824569, 28697814⟩ 0 (17, 1)
      ⟨7274855, 9565938⟩
      [⟨1916011, 7, 3, 0, true, 1, 7, false⟩,
       ⟨958006, 6, 3, 0, true, 7, 6, false⟩,
       ⟨283854, 9, 0, 1, true, 6, 9, false⟩,
       ⟨72666504, 17, 0, 3, false, 9, 17, false⟩] = true := by decide

/-- Four unit-price comparisons join the clock-26 twelve-bit landing to
the original upper cofactor on the entire forced progression. -/
theorem triplingAgreement_of_clockTwentySixDeepCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 9565938 = 7274855) (hprice : 2 * v ≤ 5 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * v + 4) ↔ P v := by
  let j := v / 9565938
  have hv : v = 7274855 + 9565938 * j := by rw [← hres]; exact (Nat.mod_add_div v 9565938).symm
  have hfund : clock26DeepBudget.value j ≤ b := by
    change 2909942 + 3826375 * j ≤ b
    rw [hv] at hprice
    omega
  have hpath := (earlySignedCheck_sound hp hW clock26DeepChecked j hfund hbelow).symm
  change P (21824569 + 28697814 * j) ↔ P (7274855 + 9565938 * j) at hpath
  rw [hv]
  convert hpath using 2
  ring

private theorem clock26DepthPrice {d D u v : ℕ}
    (hd : d < 19) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) : 2 * v ≤ 5 * (2 ^ d * u) := by
  have hmax : D ≤ 21 := by omega
  have htab : ∀ j : Fin 22, 2 * 3 ^ j.val ≤ 5 * 2 ^ (j.val - 3 + 26) := by decide
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show D - 3 + 26 ≤ d + 26 by omega)
  have hcoeff : 2 * 3 ^ D ≤ 5 * 2 ^ (d + 26) :=
    (htab ⟨D, by omega⟩).trans (Nat.mul_le_mul_left 5 hpow)
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 26) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    3 ^ D * (2 * v) = (2 * 3 ^ D) * v := by ring
    _ ≤ (5 * 2 ^ (d + 26)) * v := Nat.mul_le_mul_right v hcoeff
    _ ≤ 5 * (2 ^ d + 2 ^ (d + 26) * v) := by
      rw [mul_add, mul_assoc]
      exact Nat.le_add_left _ _
    _ = 3 ^ D * (5 * (2 ^ d * u)) := by rw [← hraw]; ring

private def clock26FarBudget : EarlySignedAffine := ⟨2424951, 9565938⟩

private theorem clock26FarChecked :
    earlySignedCheck clock26FarBudget ⟨269446, 1062882⟩ 0 (13, 1)
      ⟨7274855, 28697814⟩
      [⟨1916011, 7, 4, 0, true, 1, 7, false⟩,
       ⟨958006, 6, 4, 0, true, 7, 6, false⟩,
       ⟨94618, 9, 0, 0, true, 6, 9, false⟩,
       ⟨1513899, 13, 0, 2, true, 9, 13, false⟩] = true := by decide

/-- The same first three comparisons reach a cheaper final contact when the
eighteen-bit depth drop is available. -/
theorem triplingAgreement_of_clockTwentySixFarCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 28697814 = 7274855) (hprice : v ≤ 3 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((104444 + 2 ^ 11 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 28697814
  let F := (104444 + 2 ^ 11 * v) / 3 ^ 10
  have hv : v = 7274855 + 28697814 * j := by rw [← hres]; exact (Nat.mod_add_div v 28697814).symm
  have hfund : clock26FarBudget.value j ≤ b := by
    change 2424951 + 9565938 * j ≤ b
    rw [hv] at hprice
    omega
  have hnum : 104444 + 2 ^ 11 * v = 3 ^ 10 * (252316 + 995328 * j) := by
    rw [hv]
    norm_num
    omega
  have hf : F = 252316 + 995328 * j := by
    dsimp only [F]
    rw [hnum, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hx : (3 : ℤ) ^ 10 * (F : ℤ) = 104444 + 2 ^ (11 + 0 : ℕ) * (v : ℤ) := by
    simp only [Nat.add_zero]
    exact_mod_cast (show (3 : ℕ) ^ 10 * F = 104444 + 2 ^ 11 * v by rw [hf, ← hnum])
  have hland := triplingRationalReplay_scaled (m := 10) (k := 3) (g := 11) (E := 0)
    (A := 187) (by decide) hx (by decide) (by decide)
  have hlanding : shortcutStep^[11] F = 269446 + 1062882 * j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 27 by decide)
    calc
      27 * shortcutStep^[11] F = 187 + 3 ^ 0 * v := hland
      _ = 27 * (269446 + 1062882 * j) := by rw [hv]; ring
  have hlabel (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)
  have hentry := hlabel 11 F
  rw [hlanding] at hentry
  have hpath := earlySignedCheck_sound hp hW clock26FarChecked j hfund hbelow
  change P (7274855 + 28697814 * j) ↔ P (269446 + 1062882 * j) at hpath
  rw [← hv] at hpath
  exact hentry.trans hpath.symm

theorem triplingAgreement_of_clockTwentySixDeepReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases hfar : 19 ≤ d
  · have hres : v % 28697814 = 7274855 :=
      triplingUpperCofactorResidue (m := 15) (r := 7274855) (by omega) (by decide) hshape hv (by decide)
    have hprice := triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 3) hmax hD hshape (by decide)
    have hpath := triplingAgreement_of_clockTwentySixFarCofactor hp hW hres (by simpa using hprice) hbelow
    exact triplingAgreement_of_rationalEighteenBitDrop hp hW hfar hmax hD (by decide) hshape hadm hpath hbelow
  have hres : v % 9565938 = 7274855 :=
    triplingUpperCofactorResidue (m := 14) (r := 7274855) (by omega) (by decide) hshape hv (by decide)
  have hprice := clock26DepthPrice (by omega : d < 19) hD hshape
  have hpath := triplingAgreement_of_clockTwentySixDeepCofactor hp hW hres hprice hbelow
  apply triplingAgreement_of_twelveBitScaledClockReturn hp hW hd hmax hD (g := 26)
    (by decide) (k := 0) (E := 1) (A := 4) (by decide) hshape (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, pow_one, Nat.div_one, Nat.add_comm 4] using hpath

#print axioms triplingAgreement_of_clockTwentySixDeepCofactor
#print axioms triplingAgreement_of_clockTwentySixFarCofactor
#print axioms triplingAgreement_of_clockTwentySixDeepReturn

end CollatzConjecture
