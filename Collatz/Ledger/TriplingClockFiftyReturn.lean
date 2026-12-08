import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem clock50ChainChecked :
    earlySignedCheck ⟨2 ^ 21 * 1772507, 2 ^ 21 * 3188646⟩ ⟨1772507, 3188646⟩
      0 (16, 0) ⟨7295, 13122⟩
      [⟨1216, 0, 1, 0, true, 1, 0, true⟩,
        ⟨3243, 3, 0, 1, true, 0, 3, true⟩,
        ⟨13278816, 15, 0, 4, false, 0, 12, true⟩,
        ⟨53115210, 17, 0, 3, false, 0, 2, true⟩] = true := by
  decide

/-- The initial sixfold inverse and three funded affine comparisons join the
two normalized endpoints on the entire forced cofactor progression. -/
theorem triplingClock50_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hres : x % 13122 = 7295) (hraw : 2 ^ 21 * (243 * x - 178) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (243 * x - 178) := by
  let j := x / 13122
  have hx : x = 7295 + 13122 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hv : 243 * x - 178 = 1772507 + 3188646 * j := by rw [hx]; omega
  have hprice : (⟨2 ^ 21 * 1772507, 2 ^ 21 * 3188646⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 21 * 1772507 + (2 ^ 21 * 3188646) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW clock50ChainChecked j hprice hbelow
  change P (7295 + 13122 * j) ↔ P (1772507 + 3188646 * j) at hcmp
  rwa [← hx, ← hv] at hcmp

/-- The two drop references and the direct phase-26 reference land at
`(v+178)/243` and enter the same funded four-helper comparison. -/
theorem triplingAgreement_of_clockFiftyReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 50 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 3188646 = 1772507 :=
    triplingUpperCofactorResidue (m := 13) (r := 1772507) (by omega) (by decide)
      hshape hv (by decide)
  have hsplit : v = 1772507 + 3188646 * (v / 3188646) := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  let x := 7295 + 13122 * (v / 3188646)
  have hvx : v + 178 = 243 * x := by rw [hsplit]; dsimp only [x]; ring
  have hxres : x % 13122 = 7295 := by dsimp only [x]; rw [Nat.add_mul_mod_self_left]
  have hvsub : 243 * x - 178 = v := by rw [← hvx, Nat.add_sub_cancel]
  have hprice := triplingUpperClockCofactorPrice (C := 21) (d := d)
    (by decide) hmax hphase hshape
  have hraw : 2 ^ 21 * (243 * x - 178) ≤ 2 ^ d * u := by rwa [hvsub]
  have hcmp := triplingClock50_cofactor hp hW hxres hraw hbelow
  have hland : P ((178 + v) / 243) ↔ P v := by
    rw [Nat.add_comm 178, hvx, Nat.mul_div_cancel_left _ (by decide : 0 < 243)]
    simpa only [hvsub] using hcmp
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 5) (E := 0) (A := 178) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 5 = 243 by decide] using hland

#print axioms triplingClock50_cofactor
#print axioms triplingAgreement_of_clockFiftyReturn

end CollatzConjecture
