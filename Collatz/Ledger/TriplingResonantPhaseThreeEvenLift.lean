import Collatz.Ledger.TriplingResonantPhaseThreePairedRuns

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1800000

private theorem phaseThreeLift_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem phaseThreeLift_double {L q : ℕ} (hq : Odd q) :
    2 * triplingPhaseThreeEvenCoordinate L q = 1 + 27 * (3 ^ L * q) := by
  have hodd := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow (n := L)).mul hq)
  unfold triplingPhaseThreeEvenCoordinate
  omega

/-- The doubled coordinate has the same odd part and moves the upper arm
to an adjacent negative phase. Only the doubled price is paid. -/
theorem triplingAgreement_of_phaseThreeEvenLiftWithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {d L q h w : ℕ} (hd : d = 0 ∨ d = 1) (hq : Odd q)
    (hx : triplingPhaseThreeEvenCoordinate L q = 2 ^ h * w) (hw : Odd w)
    (hphase : (3 ^ h * w) % 4 = 3)
    (hprice : W (2 * triplingPhaseThreeEvenCoordinate L q) < W (2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q))))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q)))) :
    let b := 2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q))
    P b ↔ P (9 * b - 1) := by
  let x := triplingPhaseThreeEvenCoordinate L q
  let Y := 9 * (3 ^ h * w)
  change x = 2 ^ h * w at hx
  have hdouble := phaseThreeLift_double hq (L := L)
  have hpaid := hbelow (2 * x) (by change 0 < 2 * triplingPhaseThreeEvenCoordinate L q; omega)
    (by change (2 * triplingPhaseThreeEvenCoordinate L q) % 9 = 1; omega) hprice
  have hl : P (2 * x) ↔ P x := phaseThreeLift_label hp (shortcutFork_halvings 1 x)
  have hwpos := hw.pos
  have ha := adaptive_odd_shift h (9 * w) (by positivity : 0 < 9 * w)
  have hb := adaptive_odd_shift (h + 1) (9 * w) (by positivity : 0 < 9 * w)
  have ha' : shortcutStep^[h] (9 * x - 1) = Y - 1 := by
    rw [show 2 ^ h * (9 * w) = 9 * x by rw [hx]; ring,
      show 3 ^ h * (9 * w) = Y by dsimp [Y]; ring] at ha
    exact ha
  have hb' : shortcutStep^[h + 1] (9 * (2 * x) - 1) = 3 * Y - 1 := by
    rw [show 2 ^ (h + 1) * (9 * w) = 9 * (2 * x) by rw [pow_succ, hx]; ring,
      show 3 ^ (h + 1) * (9 * w) = 3 * Y by rw [pow_succ]; dsimp [Y]; ring] at hb
    exact hb
  have hfree := adaptive_free_phase hp (x := Y) (by dsimp [Y]; omega : Y % 4 = 3)
  apply (triplingAgreement_iff_phaseThreeEvenPrecision hp hd hq).mpr
  exact hl.symm.trans (hpaid.trans ((phaseThreeLift_label hp hb').trans
    (hfree.symm.trans (phaseThreeLift_label hp ha').symm)))

private theorem phaseThreeLift_ternary {L q : ℕ} (hq : Odd q) (hL : L ≤ 10) (hunit : q % 3 ≠ 0) :
    (2 * triplingPhaseThreeEvenCoordinate L q) % 4782969 ≠ 1 := by
  intro h
  let c := 2 * triplingPhaseThreeEvenCoordinate L q
  have hc : c = 1 + 27 * (3 ^ L * q) := phaseThreeLift_double hq
  have hmod := Nat.mod_add_div c 4782969
  change c % 4782969 = 1 at h
  rw [h] at hmod
  have hs : c - 1 = 4782969 * (c / 4782969) := by
    simpa only [Nat.add_sub_cancel_left] using congrArg (fun n : ℕ => n - 1) hmod.symm
  have hdiv' : 4782969 ∣ c - 1 := ⟨c / 4782969, hs⟩
  have hpow : (3 : ℕ) ^ 14 = 4782969 := by norm_num
  have hdiv : (3 : ℕ) ^ 14 ∣ c - 1 := by rwa [hpow]
  have hd := (Nat.pow_dvd_pow 3 (by omega : L + 4 ≤ 14)).trans hdiv
  have he : c - 1 = 3 ^ (L + 3) * q := by
    rw [hc, Nat.add_sub_cancel_left, pow_add]
    norm_num
    ring
  rw [he, show L + 4 = L + 3 + 1 by omega, pow_succ] at hd
  exact hunit (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd))

private theorem phaseThreeLift_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {L q : ℕ} (hq : Odd q) (hL : L ≤ 10) (hunit : q % 3 ≠ 0)
    (h8 : (2 * triplingPhaseThreeEvenCoordinate L q) % 8 = 4 ∨
      (2 * triplingPhaseThreeEvenCoordinate L q) % 8 = 6) : W (2 * triplingPhaseThreeEvenCoordinate L q) =
      2 * triplingPhaseThreeEvenCoordinate L q := by
  let c := 2 * triplingPhaseThreeEvenCoordinate L q
  change c % 8 = 4 ∨ c % 8 = 6 at h8
  have hc : c = 1 + 27 * (3 ^ L * q) := phaseThreeLift_double hq
  have avoid {m r : ℕ} (hm : 8 ∣ m) (h4 : r % 8 ≠ 4) (h6 : r % 8 ≠ 6) : c % m ≠ r := by
    intro hr
    have he : c % 8 = r % 8 := by rw [← Nat.mod_mod_of_dvd c hm, hr]
    exact h8.elim (fun h => h4 (he.symm.trans h)) (fun h => h6 (he.symm.trans h))
  have h1 : c % 4782969 ≠ 1 := phaseThreeLift_ternary hq hL hunit
  have h17 : c % 4782969 ≠ 4782952 := by
    intro h
    have hc27 : c % 27 = 1 := by omega
    have hm := Nat.mod_mod_of_dvd c (by decide : 27 ∣ 4782969)
    rw [h, hc27] at hm
    contradiction
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h1, h17, ite_false, one_mul,
      avoid (m := 16) (r := 1) (by decide) (by decide) (by decide),
      avoid (m := 8192) (r := 2031) (by decide) (by decide) (by decide),
      avoid (m := 1099511627776) (r := 1099511627759) (by decide) (by decide) (by decide),
      avoid (m := 1099511627776) (r := 1099511627768) (by decide) (by decide) (by decide),
      avoid (m := 1099511627776) (r := 1099511627775) (by decide) (by decide) (by decide),
      avoid (m := 1099511627776) (r := 0) (by decide) (by decide) (by decide)]
  exact le_antisymm (hW.2.2 c he (Or.inl (by omega))
    (avoid (m := 262144) (r := 194543) (by decide) (by decide) (by decide)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

def TriplingPhaseThreeEvenLiftCovered (b : ℕ) : Prop :=
  ∃ d L q : ℕ, (d = 0 ∨ d = 1) ∧ L ≤ 10 ∧ Odd q ∧ q % 3 ≠ 0 ∧
    b = 2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q)) ∧
    let x := triplingPhaseThreeEvenCoordinate L q
    x % 4 = 3 ∨ x % 8 = 2

/-- Both residue conditions supply the free adjacent phase and a protected
numerical price, for every positive cofactor in the indicated ternary units. -/
theorem triplingAgreement_of_phaseThreeEvenLiftCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseThreeEvenLiftCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, L, q, hd, hL, hq, hunit, rfl, hx⟩ := h
  let x := triplingPhaseThreeEvenCoordinate L q
  change x % 4 = 3 ∨ x % 8 = 2 at hx
  have h8 : (2 * x) % 8 = 4 ∨ (2 * x) % 8 = 6 := by omega
  have hw := phaseThreeLift_weight hW hq hL hunit h8
  have hdouble := phaseThreeLift_double hq (L := L)
  have hpow : (3 : ℕ) ^ L ≤ 2 ^ (2 * L + 2) := calc
    _ ≤ 4 ^ L := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (2 * L) := by simp only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul := Nat.mul_le_mul_right q hpow
  have hsmall : 2 * x < 3 + 32 * (2 ^ (2 * L + 2) * q) := by change 2 * triplingPhaseThreeEvenCoordinate L q < _; omega
  have hparent := Nat.le_mul_of_pos_left (3 + 32 * (2 ^ (2 * L + 2) * q)) (by positivity : 0 < (2 : ℕ) ^ d)
  have hprice := hw.le.trans_lt (hsmall.trans_le (hparent.trans ((extendedTriplingWeight_ge _).trans (hW.1 _))))
  rcases hx with hx | hx
  · apply triplingAgreement_of_phaseThreeEvenLiftWithPrice hp hd hq (h := 0) (w := x)
      (by change x = 2 ^ 0 * x; simp) (Nat.odd_iff.mpr (by omega)) (by simpa using hx) hprice hbelow
  · let w := x / 2
    have hxw : x = 2 ^ 1 * w := by dsimp only [w]; rw [pow_one]; omega
    have hwodd : Odd w := Nat.odd_iff.mpr (by dsimp only [w]; omega)
    have hphase : (3 ^ 1 * w) % 4 = 3 := by dsimp only [w]; rw [pow_one]; omega
    exact triplingAgreement_of_phaseThreeEvenLiftWithPrice hp hd hq hxw hwodd hphase hprice hbelow

#print axioms triplingAgreement_of_phaseThreeEvenLiftWithPrice
#print axioms triplingAgreement_of_phaseThreeEvenLiftCovered

end CollatzConjecture
