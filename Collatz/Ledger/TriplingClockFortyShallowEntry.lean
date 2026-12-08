import Collatz.Ledger.TriplingClockFortyOneShallow

namespace CollatzConjecture

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private theorem clock40EntryAffinePrice {a s B b v : ℕ} (hv : Odd v) (hc : a + s < B)
    (hb : B * v ≤ b) : a + s * v < b := by
  have h : a + s * v ≤ (a + s) * v := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  exact h.trans_lt ((Nat.mul_lt_mul_of_pos_right hc hv.pos).trans_le hb)

/-- The depth-two cofactor enters the protected seventeenth mixed phase. -/
theorem triplingClock40_shallowFirst {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 9 = 5) (hprice : 110075314349 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 19 * v) := by
  have h := triplingAgreement_of_discountedProtectedEntry hp hW (j := 17) (e := 1)
    (by decide) (by decide) hv (by omega) (by omega) (by omega)
    (by simpa only [show triplingPositiveDiscountedEntryPrice 17 = 110075314349 by decide] using hprice) hbelow
  simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, show 17 + 2 = 19 by decide] using h

private def clock40FourBase (v : ℕ) : ℕ := 4 + 3 * (2 ^ 20 * v)

private theorem clock40FourExceptionalResidue {v : ℕ} (hv : Odd v)
    (hc : clock40FourBase v % 4782969 = 4782952) : v % 3188646 = 1933151 := by
  have hmod : Nat.ModEq 4782969 (clock40FourBase v) (clock40FourBase 338828) := by
    change clock40FourBase v % 4782969 = clock40FourBase 338828 % 4782969
    rw [hc]
    decide
  have hmul := Nat.ModEq.add_left_cancel' 4 hmod
  change (3 * (2 ^ 20 * v)) % 4782969 = (3 * (2 ^ 20 * 338828)) % 4782969 at hmul
  have hmul' : 3 * ((2 ^ 20 * v) % 1594323) = 3 * ((2 ^ 20 * 338828) % 1594323) := by
    simpa only [show (4782969 : ℕ) = 3 * 1594323 by decide, Nat.mul_mod_mul_left] using hmul
  have hsmall : Nat.ModEq 1594323 (2 ^ 20 * v) (2 ^ 20 * 338828) :=
    Nat.eq_of_mul_eq_mul_left (by decide) hmul'
  have hr : v % 1594323 = 338828 := hsmall.cancel_left_of_coprime (by decide)
  let k := v / 1594323
  have hs : v = 338828 + 1594323 * k := by simpa only [k, hr] using (Nat.mod_add_div v 1594323).symm
  have hpar : v % 2 = k % 2 := calc
    _ = (338828 + 1594323 * k) % 2 := congrArg (fun n : ℕ => n % 2) hs
    _ = _ := by
      rw [Nat.add_mod, Nat.mul_mod, show (338828 : ℕ) % 2 = 0 by decide,
        show (1594323 : ℕ) % 2 = 1 by decide, zero_add, one_mul, Nat.mod_mod, Nat.mod_mod]
  have hk : k % 2 = 1 := hpar.symm.trans (Nat.odd_iff.mp hv)
  have hk' : k = 1 + 2 * (k / 2) := by simpa only [hk] using (Nat.mod_add_div k 2).symm
  have hsplit : v = 1933151 + 3188646 * (k / 2) := hs.trans
    ((congrArg (fun n : ℕ => 338828 + 1594323 * n) hk').trans (by ring))
  rw [hsplit, Nat.add_mul_mod_self_left]

private theorem clock40FourResidue81 {v : ℕ} (hr : v % 54 = 5) : clock40FourBase v % 81 = 64 := by
  have hr27 : Nat.ModEq 27 v 5 := by
    change v % 27 = 5
    rw [← Nat.mod_mod_of_dvd v (by decide : 27 ∣ 54), hr]
  exact ((hr27.mul_left (2 ^ 20)).mul_left' 3).add_left 4

private theorem clock40FourLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {v : ℕ} (hr : v % 54 = 5) (hn : clock40FourBase v % 4782969 ≠ 4782952) :
    W (clock40FourBase v) ≤ clock40FourBase v := by
  let c := clock40FourBase v
  have h16 : c % 16 = 4 := by
    change clock40FourBase v % 16 = 4
    rw [show clock40FourBase v = 4 + 16 * (3 * 2 ^ 16 * v) by unfold clock40FourBase; ring]
    rw [Nat.add_mul_mod_self_left]
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have h81 := clock40FourResidue81 hr
  have ht : c % 4782969 ≠ 1 := by
    intro h
    have heq := Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969)
    change c % 81 = 64 at h81
    rw [h, h81] at heq
    contradiction
  have avoid {m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) : c % m ≠ r := by
    intro h
    exact hr (h ▸ (Nat.mod_mod_of_dvd c hm).symm)
  have h13 : c % 8192 ≠ 2031 := avoid (by decide : 2 ∣ 8192) (by rw [he]; decide)
  have h16' : c % 16 ≠ 1 := by rw [h16]; decide
  have h18 : c % 262144 ≠ 194543 := avoid (by decide : 2 ∣ 262144) (by rw [he]; decide)
  have h17 : c % 1099511627776 ≠ 1099511627759 := avoid (by decide : 2 ∣ 1099511627776) (by rw [he]; decide)
  have h8 : c % 1099511627776 ≠ 1099511627768 := avoid (by decide : 16 ∣ 1099511627776) (by rw [h16]; decide)
  have h1 : c % 1099511627776 ≠ 1099511627775 := avoid (by decide : 2 ∣ 1099511627776) (by rw [he]; decide)
  have h0 : c % 1099511627776 ≠ 0 := avoid (by decide : 16 ∣ 1099511627776) (by rw [h16]; decide)
  have hlight : extendedTriplingWeight c = c := by
    change c % 4782969 ≠ 4782952 at hn
    simp only [extendedTriplingWeight, h13, h16', ht, hn, h17, h8, h1, h0, ite_false, one_mul]
  exact hW.2.2 c hlight (Or.inl (avoid (by decide : 2 ∣ 4) (by rw [he]; decide))) h18

private def clock40ThirdExceptionalFamily : TriplingAffineCofactorFamily :=
  ⟨3188646, 1933151, 3981313, 3 ^ 9, 0, 3 ^ 10, 0⟩

private theorem clock40ThirdExceptionalChecked :
    (⟨0, 0, [⟨3848238637075, 14, 12, 0, true, 1, 14, false⟩,
      ⟨7696477274131, 15, 12, 0, true, 13, 14, false⟩], (15, 1)⟩ :
      TriplingAffineCofactorChart).checked clock40ThirdExceptionalFamily = true := by decide

private theorem clock40ThirdStep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 54 = 5) (hprice : 36691771565 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 9 * v) ↔ P (3 ^ 10 * v) := by
  by_cases hc : clock40FourBase v % 4782969 = 4782952
  · have hr' := clock40FourExceptionalResidue hv hc
    have hb : clock40ThirdExceptionalFamily.price * v ≤ b :=
      (Nat.mul_le_mul_right v (by decide : clock40ThirdExceptionalFamily.price ≤ 36691771565)).trans hprice
    simpa only [clock40ThirdExceptionalFamily, add_zero] using
      triplingAgreement_of_affineCofactorChart hp hW clock40ThirdExceptionalChecked hr'
        (Nat.mod_one _).symm hb hbelow
  · have hraw : clock40FourBase v < b := by
      unfold clock40FourBase
      rw [← mul_assoc]
      exact clock40EntryAffinePrice hv (by decide) hprice
    have hweight := (clock40FourLight hW hr hc).trans_lt
      (hraw.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
    have hy : triplingPositivePhasedFourBase 9 0 v = clock40FourBase v := by
      unfold triplingPositivePhasedFourBase clock40FourBase
      ring
    have hstep := triplingPositive_nextPhase_fromFour hp (i := 9) (e := 0)
      (by decide) (by decide) hv (by omega) (by rwa [hy]) hbelow
    simpa only [triplingMixedPhaseLabel, ite_true, show 9 + 1 = 10 by decide] using hstep

/-- At the next shallow phase, the exceptional ternary charge has an
exact two-comparison return and the remaining cofactor classes use one edge. -/
theorem triplingClock40_shallowThird {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 54 = 5) (hprice : 36691771565 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 18 * v) := by
  have h9 : v % 9 = 5 := by omega
  have hstart := triplingAgreement_of_mixedEntryBeforePure hp hW (p := 9) (by decide) hv (by omega)
    ((Nat.mul_le_mul_right v (by decide : triplingPositiveBeforePurePrice 9 ≤ 36691771565)).trans hprice) hbelow
  have hstep := clock40ThirdStep hp hW hv hr hprice hbelow
  have hdouble (i : ℕ) (hlo : 10 ≤ i) (hhi : i ≤ 12) : P (3 ^ i * v) ↔ P (3 ^ (i + 2) * v) := by
    have hc : triplingPositiveTwoIndexBase i v < b := by
      unfold triplingPositiveTwoIndexBase
      rw [← mul_assoc]
      exact clock40EntryAffinePrice hv (by interval_cases i <;> decide) hprice
    exact triplingPositive_twoIndexBridge_of_modNine hp hW hlo hhi hv (by omega) (by omega) hc hbelow
  have hc : triplingPositiveMixedProxy 16 v < b := by
    unfold triplingPositiveMixedProxy
    rw [← mul_assoc]
    exact clock40EntryAffinePrice hv (by decide) hprice
  have hend := triplingPositive_protectedPhaseWindow hp hW (i := 14) (j := 16) (e := 0) (f := 1)
    (by decide) (by decide) (by decide) (by decide) hv
    (by simpa only [show max 14 16 = 16 by decide] using hc) hbelow
  have hfinal := hstart.trans (hstep.trans ((hdouble 10 (by decide) (by decide)).trans
    ((hdouble 12 (by decide) (by decide)).trans hend)))
  simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, show 16 + 2 = 18 by decide] using hfinal

#print axioms triplingClock40_shallowFirst
#print axioms triplingClock40_shallowThird

end CollatzConjecture
