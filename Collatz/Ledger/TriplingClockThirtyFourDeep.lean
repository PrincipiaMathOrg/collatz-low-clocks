import Collatz.Ledger.TriplingClockThirtyFiveDeep

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private theorem clock34Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (he : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (hp _)

private theorem deepDrop18Avoid {n m r g : ℕ} (h : g ∣ m) (hne : n % g ≠ r % g) :
    n % m ≠ r := by
  intro he
  exact hne ((Nat.mod_mod_of_dvd n h).symm.trans (congrArg (· % g) he))

private theorem deepDrop18PowThree (D : ℕ) : (3 : ℕ) ^ D % 8 = 1 ∨ (3 : ℕ) ^ D % 8 = 3 := by
  induction D with
  | zero => exact Or.inl (by decide)
  | succ d ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with ho | ht
      · rw [ho]
        exact Or.inr (by decide)
      · rw [ht]
        exact Or.inl (by decide)

private theorem deepDrop18DyadicExclusion {e u : ℕ} (hodd : Odd u) (hu8 : u % 8 ≠ 7) :
    (2 ^ e * u) % 1099511627776 ≠ 1099511627768 := by
  by_cases hthree : e = 3
  · apply deepDrop18Avoid (by decide : 64 ∣ 1099511627776)
    intro hr
    rw [hthree, show (2 : ℕ) ^ 3 = 8 by decide, show (64 : ℕ) = 8 * 8 by decide,
      Nat.mul_mod_mul_left, show (1099511627768 : ℕ) % (8 * 8) = 8 * 7 by decide] at hr
    exact hu8 (Nat.eq_of_mul_eq_mul_left (by decide) hr)
  · by_cases hfour : 4 ≤ e
    · have h16 : 16 ∣ 2 ^ e * u := (pow_dvd_pow 2 hfour).trans (dvd_mul_right _ _)
      exact deepDrop18Avoid (by decide : 16 ∣ 1099511627776)
        (by rw [Nat.mod_eq_zero_of_dvd h16]; decide)
    · intro hr
      have hmod := Nat.mod_mod_of_dvd (2 ^ e * u) (by decide : 8 ∣ 1099511627776)
      rw [hr, show (1099511627768 : ℕ) % 8 = 0 by decide] at hmod
      exact adaptive_not_dvd_of_short (show e < 3 by omega) hodd (Nat.dvd_iff_mod_eq_zero.mpr hmod.symm)

private theorem deepDrop18EvenBase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hc : 1 < c) (h2 : c % 2 = 0) (hc9 : c % 9 = 1)
    (h0 : c % 1099511627776 ≠ 0) (h8 : c % 1099511627776 ≠ 1099511627768)
    (hraw : 512 * c ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P c ↔ P (9 * c - 1) := by
  by_cases h1 : c % 4782969 = 1
  · exact triplingTernaryOneReturn_of_parentBudget hp hW hc h1 (by omega) hbelow
  by_cases h17 : c % 4782969 = 4782952
  · exact triplingTernaryMinusSeventeenEvenReturn_of_parentBudget hp hW h2 h17 hraw hbelow
  have avoid {m r : ℕ} (hm : 2 ∣ m) (hr : r % 2 = 1) : c % m ≠ r := deepDrop18Avoid hm (by omega)
  have hb1 : c % 1099511627776 ≠ 1099511627775 := avoid (by decide) (by decide)
  have hb17 : c % 1099511627776 ≠ 1099511627759 := avoid (by decide) (by decide)
  have h16 : c % 16 ≠ 1 := avoid (by decide) (by decide)
  have h13 : c % 8192 ≠ 2031 := avoid (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := avoid (by decide) (by decide)
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h0, h8, hb1, hb17, h16, h13, h1, h17, ite_false, one_mul]
  have hunit := hW.2.2 c he (Or.inl (by omega)) h18
  exact hbelow c (by omega) hc9 (hunit.trans_lt
    ((show c < b by omega).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))))

/-- A funded eighteen-bit drop and a cofactor comparison discharge any
clock that has the same scaled landing in both deep phases. The odd
cofactor of the raw base excludes the narrow dyadic charge at depth three. -/
theorem triplingAgreement_of_eighteenBitClockReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v g E A : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hg : 3 ≤ g) (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hadm : (2 ^ d * u) % 9 = 1)
    (htwo : TriplingScaledClockReplay 18 g 0 E A (1 - 3 ^ 18))
    (hthree : TriplingScaledClockReplay 19 g 0 E A (1 - 3 ^ 19))
    (hconnect : P (A + 3 ^ E * v) ↔ P v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let e := d - 18
  let c := 2 ^ e * u
  let b := 2 ^ d * u
  have he : e + 18 = d := by dsimp only [e]; omega
  have he40 : e < 40 := by dsimp only [e]; omega
  have he1 : 1 ≤ e := by dsimp only [e]; omega
  have hB : 2 ^ 18 * c = b := by
    dsimp only [c, b]
    rw [← mul_assoc, ← pow_add, Nat.add_comm 18 e, he]
  have hgm : (2 ^ g * v) % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hg).trans (dvd_mul_right _ _))
  have huprod : ((3 : ℕ) ^ D * u) % 8 = 1 := by rw [hshape, Nat.add_mod, hgm]
  have hu8 : u % 8 ≠ 7 := by
    intro hu7
    rw [Nat.mul_mod, hu7] at huprod
    rcases deepDrop18PowThree D with h | h <;> rw [h] at huprod <;> norm_num at huprod
  have hodd : Odd u := by
    have ht : ((3 : ℕ) ^ D * u) % 2 = 1 := by
      rw [← Nat.mod_mod_of_dvd ((3 : ℕ) ^ D * u) (by decide : 2 ∣ 8), huprod]
    have h3 : ((3 : ℕ) ^ D) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
    rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod] at ht
    exact Nat.odd_iff.mpr ht
  have hcpos : 0 < c := Nat.mul_pos (by positivity) hodd.pos
  have hd2 : 2 ∣ c := (pow_dvd_pow 2 he1).trans (dvd_mul_right _ _)
  have hcbig : 1 < c := Nat.le_of_dvd hcpos hd2
  have hc2 : c % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
  have hc9 : c % 9 = 1 := by
    have hm := (show Nat.ModEq 9 (2 ^ 18) 1 by decide).mul_right c
    rw [hB, one_mul] at hm
    change b % 9 = c % 9 at hm
    change b % 9 = 1 at hadm
    exact hm.symm.trans hadm
  have hraw : 512 * c ≤ b := by rw [← hB]; exact Nat.mul_le_mul_right c (by decide)
  have h0 : c % 1099511627776 ≠ 0 := by
    intro hz
    exact adaptive_not_dvd_of_short he40 hodd (Nat.dvd_iff_mod_eq_zero.mpr hz)
  have hcPaid := deepDrop18EvenBase hp hW hcbig hc2 hc9 h0 (deepDrop18DyadicExclusion hodd hu8) hraw hbelow
  have hnorm := (triplingCofactor_normalized hp (d := e) rfl hodd.pos).mp hcPaid
  have hland : shortcutStep^[g] (3 ^ (e + 2) * u - 1) = A + 3 ^ E * v := by
    rcases hphase with hD | hD
    · simpa only [pow_zero, one_mul] using
        triplingDepthDrop_scaledLanding (m := 18) (e := e) (k := 0) (by decide) (by omega) hshape htwo.1 htwo.2
    · simpa only [pow_zero, one_mul] using
        triplingDepthDrop_scaledLanding (m := 19) (e := e) (k := 0) (by decide) (by omega) hshape hthree.1 hthree.2
  exact (clock34Label hp (shortcutFork_halvings d u)).trans (hnorm.trans ((clock34Label hp hland).trans
    (hconnect.trans (triplingUpperHalving_upperLabel hp hodd.pos (by omega) hphase hshape).symm)))

private theorem clock34CofactorChecked :
    earlySignedCheck ⟨2 ^ 6 * 43691693, 2 ^ 6 * 86093442⟩ ⟨43691693, 86093442⟩
      0 (7, 0) ⟨1179675737, 2324522934⟩
      [⟨387932572, 20, 0, 0, false, 0, 19, false⟩,
       ⟨69043663, 8, 6, 0, false, 20, 8, false⟩] = true := by decide

/-- The retimed rational entry and one light gap comparison use the same
two affine helpers for every odd clock-34 cofactor. -/
theorem triplingClock34_deepCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 43691693) (hraw : 2 ^ 6 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (26 + 27 * v) ↔ P v := by
  let k := v / 86093442
  have hv : v = 43691693 + 86093442 * k := by
    rw [← hres]
    exact (Nat.mod_add_div v 86093442).symm
  have hbound : (⟨2 ^ 6 * 43691693, 2 ^ 6 * 86093442⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 6 * 43691693 + (2 ^ 6 * 86093442) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have h := earlySignedCheck_sound hp hW clock34CofactorChecked k hbound hbelow
  change P (1179675737 + 2324522934 * k) ↔ P (43691693 + 86093442 * k) at h
  rw [← hv, ← show 26 + 27 * v = 1179675737 + 2324522934 * k by rw [hv]; ring] at h
  exact h

theorem triplingAgreement_of_clockThirtyFourDeepReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 43691693 :=
    triplingUpperCofactorResidue (m := 16) (r := 43691693) (by omega) (by decide) hshape hv (by decide)
  have hconnect := triplingClock34_deepCofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 6 + 28 ≤ 34) hmax hphase hshape) hbelow
  exact triplingAgreement_of_eighteenBitClockReturn hp hW (E := 3) (A := 26)
    hd hmax hphase (by decide) hshape hadm (by decide) (by decide) hconnect hbelow

#print axioms triplingAgreement_of_eighteenBitClockReturn
#print axioms triplingClock34_deepCofactor
#print axioms triplingAgreement_of_clockThirtyFourDeepReturn

end CollatzConjecture
