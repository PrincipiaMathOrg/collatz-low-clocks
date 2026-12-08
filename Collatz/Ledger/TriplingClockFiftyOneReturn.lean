import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem clock51ChainChecked :
    earlySignedCheck ⟨2 ^ 22 * 1683415, 2 ^ 22 * 3188646⟩ ⟨1683415, 3188646⟩
      0 (18, 1) ⟨3464, 6561⟩
      [⟨788130, 11, 0, 4, true, 0, 11, true⟩,
        ⟨25222752, 16, 0, 4, false, 11, 16, true⟩,
        ⟨100890954, 18, 0, 3, false, 16, 18, true⟩] = true := by
  decide

/-- The admissible predecessor `(2048*x-1102)/729` and its two
affine successors supply a uniform comparison for every binary cofactor. -/
theorem triplingClock51_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hres : x % 6561 = 3464) (hraw : 2 ^ 22 * (486 * x - 89) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (486 * x - 89) := by
  let j := x / 6561
  have hx : x = 3464 + 6561 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hv : 486 * x - 89 = 1683415 + 3188646 * j := by
    rw [hx]
    omega
  have hprice : (⟨2 ^ 22 * 1683415, 2 ^ 22 * 3188646⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 22 * 1683415 + (2 ^ 22 * 3188646) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW clock51ChainChecked j hprice hbelow
  change P (3464 + 6561 * j) ↔ P (1683415 + 3188646 * j) at hcmp
  rwa [← hx, ← hv] at hcmp

/-- The two drop references and the direct phase-26 reference land at
`(v+89)/243`, whose label is that of the normalized cofactor. -/
theorem triplingAgreement_of_clockFiftyOneReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 51 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 3188646 = 1683415 :=
    triplingUpperCofactorResidue (m := 13) (r := 1683415) (by omega) (by decide)
      hshape hv (by decide)
  have hsplit : v = 1683415 + 3188646 * (v / 3188646) := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  let x := 3464 + 6561 * (v / 3188646)
  have hvx : v + 89 = 486 * x := by rw [hsplit]; dsimp only [x]; ring
  have hxres : x % 6561 = 3464 := by dsimp only [x]; rw [Nat.add_mul_mod_self_left]
  have hvsub : 486 * x - 89 = v := by rw [← hvx, Nat.add_sub_cancel]
  have hprice := triplingUpperClockCofactorPrice (C := 22) (d := d)
    (by decide) hmax hphase hshape
  have hraw : 2 ^ 22 * (486 * x - 89) ≤ 2 ^ d * u := by rwa [hvsub]
  have hcmp := triplingClock51_cofactor hp hW hxres hraw hbelow
  rw [hvsub] at hcmp
  have hxstep : shortcutStep (2 * x) = x := by
    simpa only [iterate_one, pow_one] using shortcutFork_halvings 1 x
  have hland : P ((89 + v) / 243) ↔ P v := by
    rw [Nat.add_comm 89, hvx, show 486 * x = 243 * (2 * x) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 243)]
    exact ((hp _).trans (Iff.of_eq (congrArg P hxstep))).trans hcmp
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 5) (E := 0) (A := 89) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 5 = 243 by decide] using hland

#print axioms triplingClock51_cofactor
#print axioms triplingAgreement_of_clockFiftyOneReturn

end CollatzConjecture
