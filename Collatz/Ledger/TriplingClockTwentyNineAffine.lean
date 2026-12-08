import Collatz.Ledger.TriplingClockTwentyNineDeep
import Collatz.Ledger.TriplingPositiveTailAlternate

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

private theorem clock29AffineLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A rational numerical allowance transfers from the largest theoretical
cofactor profile to every phase through 42. -/
theorem triplingUpperCofactor_budget_of_topProfile {d D g u v A B : ℕ}
    (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hcap : A * 3 ^ 42 ≤ B * 2 ^ (39 + g)) :
    A * v ≤ B * (2 ^ d * u) := by
  have hnum : A * 3 ^ D ≤ B * 2 ^ (d + g) := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (42 - D)) _ (by positivity)
    calc
      _ ≤ A * 3 ^ D * 3 ^ (42 - D) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = A * 3 ^ 42 := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmax]
      _ ≤ B * 2 ^ (39 + g) := hcap
      _ ≤ B * 2 ^ ((d + g) + (42 - D)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [pow_add, ← mul_assoc]
  have hb : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    _ = (A * 3 ^ D) * v := by ring
    _ ≤ (B * 2 ^ (d + g)) * v := Nat.mul_le_mul_right v hnum
    _ ≤ 3 ^ D * (B * (2 ^ d * u)) := by
      rw [show 3 ^ D * (B * (2 ^ d * u)) = B * (3 ^ D * (2 ^ d * u)) by ring, hb, mul_add]
      simpa only [mul_assoc] using Nat.le_add_left (B * (2 ^ (d + g) * v)) (B * 2 ^ d)

private theorem clock29AffineEntryChecked :
    earlySignedCheck ⟨16773860, 76527504⟩ ⟨28305887, 129140163⟩ 0 (4, 0)
      ⟨6290197, 28697814⟩ [⟨50321577, 4, 9, 1, false, 1, 4, false⟩] = true := by decide

/-- The light base `(8v+1)/3` meets the original odd cofactor after four
shortcuts. Its upper arm reaches `(9v+1)/2` at the same clock. -/
theorem triplingClock29_affineEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 28697814 = 6290197) (hprice : (8 * v + 1) / 3 < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((9 * v + 1) / 2) := by
  let j := v / 28697814
  have hv : v = 6290197 + 28697814 * j := by
    rw [← hres]
    exact (Nat.mod_add_div v 28697814).symm
  have hc : (8 * v + 1) / 3 = 16773859 + 76527504 * j := by rw [hv]; omega
  have hY : (9 * v + 1) / 2 = 28305887 + 129140163 * j := by rw [hv]; omega
  have hraw : (⟨16773860, 76527504⟩ : EarlySignedAffine).value j ≤ b := by
    change 16773860 + 76527504 * j ≤ b
    rw [hc] at hprice
    omega
  have h := earlySignedCheck_sound hp hW clock29AffineEntryChecked j hraw hbelow
  change P (6290197 + 28697814 * j) ↔ P (28305887 + 129140163 * j) at h
  rwa [← hv, ← hY] at h

/-- The resulting pair has a common odd run of arbitrary length. The
terminal phase has either a free merge or the indicated smaller gap pair. -/
theorem triplingClock29_affineTerminal {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {v h t : ℕ} (hv : Odd v) (ht : 0 < t) (hshape : 3 * v + 1 = 2 ^ (h + 1) * t)
    (hentry : P v ↔ P ((9 * v + 1) / 2)) :
    (P v ↔ P (9 * v + 2)) ↔ (P (3 ^ (h + 1) * t - 1) ↔ P (3 ^ (h + 2) * t - 1)) := by
  let Y := (9 * v + 1) / 2
  have hv2 := Nat.odd_iff.mp hv
  have hY : Y + 1 = 2 ^ h * (3 * t) := by
    have hs : 3 * v + 1 = 2 * (2 ^ h * t) := by rw [hshape, pow_succ]; ring
    dsimp only [Y]
    rw [show 2 ^ h * (3 * t) = 3 * (2 ^ h * t) by ring]
    omega
  have hr : shortcutStep (9 * v + 2) = 3 * Y + 2 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    dsimp only [Y]
    omega
  have hleft : P Y ↔ P (3 ^ (h + 1) * t - 1) := by
    rw [show Y = 2 ^ h * (3 * t) - 1 by omega, pow_succ, mul_assoc]
    exact clock29AffineLabel hp (adaptive_odd_shift h (3 * t) (by positivity))
  have hright : P (3 * Y + 2) ↔ P (3 ^ (h + 2) * t - 1) := by
    have hs : 3 * Y + 2 = 2 ^ h * (9 * t) - 1 := by
      rw [show 2 ^ h * (9 * t) = 3 * (2 ^ h * (3 * t)) by ring, ← hY]
      omega
    rw [hs, show 3 ^ (h + 2) * t = 3 ^ h * (9 * t) by rw [pow_add]; ring]
    exact clock29AffineLabel hp (adaptive_odd_shift h (9 * t) (by positivity))
  have hpR := hp (9 * v + 2)
  rw [hr] at hpR
  exact iff_congr (hentry.trans hleft) (hpR.trans hright)

private theorem clock29AffineRaw {d D u v : ℕ}
    (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) :
    v % 28697814 = 6290197 ∧ (8 * v + 1) / 3 < 2 ^ d * u := by
  have hres : v % 28697814 = 6290197 :=
    triplingUpperCofactorResidue (m := 15) (r := 6290197) (by omega) (by decide) hshape hv (by decide)
  have hbudget := triplingUpperCofactor_budget_of_topProfile (A := 129) (B := 48) hmax hD hshape (by decide)
  have hbig : 6290197 ≤ v := by rw [← hres]; exact Nat.mod_le _ _
  exact ⟨hres, by omega⟩

private theorem clock29AffineFinish {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hgap : P v ↔ P (9 * v + 2)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  apply triplingAgreement_of_twelveBitScaledClockReturn hp hW hd hmax hD
    (by decide) (k := 0) (E := 2) (A := 2) (by decide) hshape (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, Nat.div_one, show (3 : ℕ) ^ 2 = 9 by decide, Nat.add_comm 2] using hgap.symm

/-- One unit-price comparison covers every favorable secondary cofactor,
including depth zero and arbitrarily high secondary depths. -/
theorem triplingAgreement_of_clockTwentyNineAffineFavorable {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (ht : 0 < t) (hdepth : 3 * v + 1 = 2 ^ (h + 1) * t)
    (hphase : (3 ^ (h + 1) * t) % 4 = 3)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hres, hprice⟩ := clock29AffineRaw hd hmax hD hshape hv
  have hentry := triplingClock29_affineEntry hp hW hres hprice hbelow
  have hf := adaptive_free_phase hp hphase
  rw [show 3 * (3 ^ (h + 1) * t) = 3 ^ (h + 2) * t by rw [pow_succ]; ring] at hf
  exact clock29AffineFinish hp hW hd hmax hD hshape hadm
    ((triplingClock29_affineTerminal hp hv ht hdepth hentry).mpr hf) hbelow

/-- In the opposite phase the normalized pair becomes a positive gap pair
at the explicit integer `(3^(h+1)*t-1)/4`. -/
theorem triplingClock29_affineOpposite {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {v h t w : ℕ} (hv : Odd v) (ht : 0 < t) (hdepth : 3 * v + 1 = 2 ^ (h + 1) * t)
    (hentry : P v ↔ P ((9 * v + 1) / 2)) (hw : 3 ^ (h + 1) * t = 4 * w + 1) :
    (P v ↔ P (9 * v + 2)) ↔ (P w ↔ P (9 * w + 2)) := by
  have hl : P (3 ^ (h + 1) * t - 1) ↔ P w := by
    rw [hw, show 4 * w + 1 - 1 = 2 ^ 2 * w by omega]
    exact clock29AffineLabel hp (shortcutFork_halvings 2 w)
  have hright : 3 ^ (h + 2) * t - 1 = 2 * (6 * w + 1) := by
    rw [show 3 ^ (h + 2) * t = 3 * (3 ^ (h + 1) * t) by rw [pow_succ]; ring, hw]
    omega
  have hr0 : P (3 ^ (h + 2) * t - 1) ↔ P (6 * w + 1) := by
    rw [hright, show (2 : ℕ) = 2 ^ 1 by decide]
    exact clock29AffineLabel hp (shortcutFork_halvings 1 _)
  have hr := hp (6 * w + 1)
  have hstep : shortcutStep (6 * w + 1) = 9 * w + 2 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  rw [hstep] at hr
  exact (triplingClock29_affineTerminal hp hv ht hdepth hentry).trans (iff_congr hl (hr0.trans hr))

/-- Use either the exact quarter helper or the even-six helper at the
reduced opposite phase whenever its true rank price fits. -/
theorem triplingAgreement_of_clockTwentyNineAffineOppositePaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t w c : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (ht : 0 < t) (hdepth : 3 * v + 1 = 2 ^ (h + 1) * t) (hw : 3 ^ (h + 1) * t = 4 * w + 1)
    (hquarter : (w % 8 = 2 ∧ 3 * w + 2 = 8 * c) ∨ (w % 256 = 134 ∧ 9 * w + 10 = 64 * c))
    (hc9 : c % 9 = 1) (hprice : W c < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hres, hcost⟩ := clock29AffineRaw hd hmax hD hshape hv
  have hentry := triplingClock29_affineEntry hp hW hres hcost hbelow
  have hpaid := hbelow c (by omega) hc9 hprice
  have heven : P w ↔ P (9 * w + 2) := by
    rcases hquarter with ⟨hq, hc⟩ | ⟨hq, hc⟩
    · exact (triplingGapTwo_iff_evenQuarter hp hq hc).mpr hpaid
    · exact (triplingGapTwo_iff_evenSix hp hq hc).mpr hpaid
  exact clock29AffineFinish hp hW hd hmax hD hshape hadm
    ((triplingClock29_affineOpposite hp hv ht hdepth hentry hw).mpr heven) hbelow

#print axioms triplingUpperCofactor_budget_of_topProfile
#print axioms triplingClock29_affineEntry
#print axioms triplingClock29_affineTerminal
#print axioms triplingAgreement_of_clockTwentyNineAffineFavorable
#print axioms triplingClock29_affineOpposite
#print axioms triplingAgreement_of_clockTwentyNineAffineOppositePaid

end CollatzConjecture
