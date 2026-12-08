import Collatz.Ledger.GapTwoRationalRestart
import Collatz.Ledger.TriplingDepthThreeAdjacent

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private theorem fiveCycleLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Affine replay keeps the numerator of any odd-denominator rational landing. -/
theorem shortcutRational_lift_numerator {D a z : ℤ} {k H x t e : ℕ} (hD : D % 2 = 1)
    (hx : D * (x : ℤ) = a + 2 ^ (k + H) * (t : ℤ))
    (hland : (shortcutRationalNumeratorStep D)^[k] a = z)
    (hodd : shortcutRationalOddCount D k a = e) :
    D * (shortcutStep^[k] x : ℤ) = z + 2 ^ H * (3 ^ e * (t : ℤ)) := by
  rw [← shortcutRationalNumeratorIterate_mul_nat hD, hx, pow_add, mul_assoc,
    shortcutRationalNumeratorIterate_add_pow, hland, hodd]
  ring

private theorem fiveCycleRepeat (n : ℕ) :
    (shortcutRationalNumeratorStep 5)^[3 * n] 1 = 1 ∧ shortcutRationalOddCount 5 (3 * n) 1 = n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      constructor
      · rw [Nat.mul_succ, iterate_add_apply,
          show (shortcutRationalNumeratorStep 5)^[3] 1 = 1 by decide, ih.1]
      · rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]
        simp only [shortcutRationalOddCount, show (1 : ℤ) % 2 ≠ 0 by decide,
          show (4 : ℤ) % 2 = 0 by decide, show (2 : ℤ) % 2 = 0 by decide, ite_true, ite_false,
          show shortcutRationalNumeratorStep 5 1 = 4 by decide,
          show shortcutRationalNumeratorStep 5 4 = 2 by decide,
          show shortcutRationalNumeratorStep 5 2 = 1 by decide, ih.2, zero_add, Nat.add_comm]

private theorem fiveCyclePhaseForward {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a b h j p q t : ℕ} (ha : 5 * a = 1 + 2 ^ h * (3 ^ p * t))
    (hb : 5 * b = 1 + 2 ^ j * (3 ^ q * t)) (he : h + 3 * p = j + 3 * q) (hpq : p ≤ q) :
    P a ↔ P b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hcast : (5 : ℤ) * (a : ℤ) = 1 + 2 ^ (3 * n + j) * ((3 : ℕ) ^ p * t : ℕ) := by
    rw [show 3 * n + j = h by omega]
    exact_mod_cast ha
  have hr := shortcutRational_lift_numerator (by decide : (5 : ℤ) % 2 = 1)
    hcast (fiveCycleRepeat n).1 (fiveCycleRepeat n).2
  rw [show (3 : ℤ) ^ n * ↑((3 : ℕ) ^ p * t) = 3 ^ (p + n) * (t : ℤ) by
    push_cast; rw [pow_add]; ring] at hr
  have hnat : 5 * shortcutStep^[3 * n] a = 1 + 2 ^ j * (3 ^ (p + n) * t) := by exact_mod_cast hr
  exact fiveCycleLabel hp (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (hnat.trans hb.symm))

/-- The numerator-one cycle at denominator five keeps the index `h+3p`. -/
theorem triplingRationalFive_samePhase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a b h j p q t : ℕ} (ha : 5 * a = 1 + 2 ^ h * (3 ^ p * t))
    (hb : 5 * b = 1 + 2 ^ j * (3 ^ q * t)) (he : h + 3 * p = j + 3 * q) : P a ↔ P b := by
  rcases le_total p q with hle | hle
  · exact fiveCyclePhaseForward hp ha hb he hle
  · exact (fiveCyclePhaseForward hp hb ha he.symm hle).symm

/-- The two rational traces of a comparison that stays on the denominator-five cycle. -/
structure TriplingRationalFiveMixer where
  anchor : ℕ
  leftClock : ℕ
  leftOdds : ℕ
  rightClock : ℕ
  rightOdds : ℕ
  anchorResidue : anchor % 9 = 5
  leftLanding : (shortcutRationalNumeratorStep 5)^[leftClock] (anchor : ℤ) = 1
  leftCount : shortcutRationalOddCount 5 leftClock (anchor : ℤ) = leftOdds
  rightLanding : (shortcutRationalNumeratorStep 5)^[rightClock] (9 * (anchor : ℤ) - 5) = 1
  rightCount : shortcutRationalOddCount 5 rightClock (9 * (anchor : ℤ) - 5) = rightOdds

/-- One cheaper admissible comparison gives the two calculated rational phase labels. -/
theorem triplingRationalFive_paidMixer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (m : TriplingRationalFiveMixer)
    {b c K p t : ℕ} (hc : 5 * c = m.anchor + 2 ^ K * (3 ^ p * t))
    (hp2 : 2 ≤ p) (hL : m.leftClock ≤ K) (hR : m.rightClock ≤ K) (hprice : W c < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    ∃ x y : ℕ,
      5 * x = 1 + 2 ^ (K - m.leftClock) * (3 ^ (p + m.leftOdds) * t) ∧
      5 * y = 1 + 2 ^ (K - m.rightClock) * (3 ^ (p + 2 + m.rightOdds) * t) ∧
      (P x ↔ P y) := by
  have ha := m.anchorResidue
  have hcpos : 0 < c := by omega
  have hdiv : 9 ∣ 2 ^ K * (3 ^ p * t) := dvd_mul_of_dvd_right
    ((show 9 ∣ 3 ^ p from Nat.pow_dvd_pow 3 hp2).trans (dvd_mul_right _ _)) _
  have hc9 : c % 9 = 1 := by have hm := Nat.mod_eq_zero_of_dvd hdiv; omega
  have hQl : (5 : ℤ) * (c : ℤ) = (m.anchor : ℤ) +
      2 ^ (m.leftClock + (K - m.leftClock)) * ((3 : ℕ) ^ p * t : ℕ) := by
    rw [Nat.add_sub_of_le hL]
    exact_mod_cast hc
  have hQr : (5 : ℤ) * ((9 * c - 1 : ℕ) : ℤ) = (9 * (m.anchor : ℤ) - 5) +
      2 ^ (m.rightClock + (K - m.rightClock)) * ((3 : ℕ) ^ (p + 2) * t : ℕ) := by
    rw [Nat.add_sub_of_le hR, Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    have hc' : (5 : ℤ) * (c : ℤ) = (m.anchor : ℤ) + 2 ^ K * (3 ^ p * (t : ℤ)) := by exact_mod_cast hc
    rw [show (5 : ℤ) * (9 * (c : ℤ) - 1) = 9 * (5 * (c : ℤ)) - 5 by ring, hc', pow_add]
    ring
  have hLow := shortcutRational_lift_numerator (by decide : (5 : ℤ) % 2 = 1) hQl m.leftLanding m.leftCount
  have hHigh := shortcutRational_lift_numerator (by decide : (5 : ℤ) % 2 = 1) hQr m.rightLanding m.rightCount
  refine ⟨shortcutStep^[m.leftClock] c, shortcutStep^[m.rightClock] (9 * c - 1), ?_, ?_, ?_⟩
  · rw [show (3 : ℤ) ^ m.leftOdds * ↑((3 : ℕ) ^ p * t) = 3 ^ (p + m.leftOdds) * (t : ℤ) by
      push_cast; rw [pow_add]; ring] at hLow
    exact_mod_cast hLow
  · rw [show (3 : ℤ) ^ m.rightOdds * ↑((3 : ℕ) ^ (p + 2) * t) = 3 ^ (p + 2 + m.rightOdds) * (t : ℤ) by
      push_cast; rw [pow_add _ (p + 2) m.rightOdds]; ring] at hHigh
    exact_mod_cast hHigh
  · exact (fiveCycleLabel hp rfl).symm.trans ((hbelow c hcpos hc9 hprice).trans (fiveCycleLabel hp rfl))

private theorem fiveCycle_helperIntegral {H t a loss p : ℕ} (hl : loss ≤ H)
    (hmod : (2 ^ H * t) % 5 = 1) (ha : (2 ^ loss * a + 3 ^ p) % 5 = 0) :
    ∃ c : ℕ, 5 * c = a + 2 ^ (H - loss) * (3 ^ p * t) := by
  let X := a + 2 ^ (H - loss) * (3 ^ p * t)
  have hX : 2 ^ loss * X = 2 ^ loss * a + 3 ^ p * (2 ^ H * t) := by
    dsimp only [X]
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hl]
    ring
  have hm : Nat.ModEq 5 (2 ^ loss * X) (2 ^ loss * 0) := by
    change (2 ^ loss * X) % 5 = (2 ^ loss * 0) % 5
    rw [hX, Nat.mul_zero, Nat.zero_mod, Nat.add_mod (2 ^ loss * a), Nat.mul_mod (3 ^ p), hmod, Nat.mul_one]
    rw [Nat.mod_mod]
    simpa only [Nat.add_mod (2 ^ loss * a)] using ha
  have hcop : Nat.Coprime 5 (2 ^ loss) := (by decide : Nat.Coprime 5 2).pow_right _
  have hh := hm.cancel_left_of_coprime hcop
  have hdiv : 5 ∣ X := Nat.dvd_of_mod_eq_zero hh
  obtain ⟨c, hc⟩ := hdiv
  exact ⟨c, hc.symm⟩

private theorem fiveCycle_helperPrice {H t a loss p c v : ℕ} (hl : loss ≤ H) (ht : 0 < t)
    (hc : 5 * c = a + 2 ^ (H - loss) * (3 ^ p * t)) (hv : 5 * v + 1 = 2 ^ H * t)
    (hslope : 1048576 * 3 ^ p + 1 < 2 ^ loss) (hconst : 1048576 * a < 2 ^ (H - loss) * t) :
    1048576 * c < v := by
  let X := (2 : ℕ) ^ (H - loss) * t
  have hX : 0 < X := by dsimp [X]; positivity
  have htv : 5 * v + 1 = 2 ^ loss * X := by
    rw [hv]
    dsimp only [X]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hl]
  have htc : 5 * c = a + 3 ^ p * X := by rw [hc]; dsimp [X]; ring
  have hlt : 5 * (1048576 * c) + 1 < 5 * v + 1 := calc
    _ = 1048576 * a + (1048576 * 3 ^ p) * X + 1 := by
      rw [show 5 * (1048576 * c) = 1048576 * (5 * c) by ring, htc]
      ring
    _ ≤ (1048576 * 3 ^ p + 1) * X := by rw [add_mul]; change 1048576 * a < X at hconst; omega
    _ < 2 ^ loss * X := Nat.mul_lt_mul_of_pos_right hslope hX
    _ = _ := htv.symm
  omega

private def rationalFive24 : TriplingRationalFiveMixer :=
  ⟨3524, 23, 7, 50, 22, by decide, by decide, by decide, by decide, by decide⟩

private def rationalFive20 : TriplingRationalFiveMixer :=
  ⟨55184, 54, 24, 76, 36, by decide, by decide, by decide, by decide, by decide⟩

/-- Two rational phase edges pay uniformly throughout the deep minus-one-fifth branch. -/
theorem triplingRationalFive_adjacent_of_long {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v H t : ℕ} (hH : 107 ≤ H) (ht : 0 < t) (hv : 5 * v + 1 = 2 ^ H * t) (hb : v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (v + 1) := by
  have hm : (2 ^ H * t) % 5 = 1 := by rw [← hv]; omega
  obtain ⟨c, hc⟩ := fiveCycle_helperIntegral (a := 3524) (loss := 48) (p := 16) (by omega) hm (by decide)
  obtain ⟨e, he⟩ := fiveCycle_helperIntegral (a := 55184) (loss := 31) (p := 5) (by omega) hm (by decide)
  have hcost {a loss p s : ℕ} (hl : loss ≤ H) (hs : 5 * s = a + 2 ^ (H - loss) * (3 ^ p * t))
      (hsl : 1048576 * 3 ^ p + 1 < 2 ^ loss) (ha : 1048576 * a < 2 ^ (H - loss) * t) : W s < W b :=
    (hW.2.1 s).trans_lt ((fiveCycle_helperPrice hl ht hs hv hsl ha).trans_le
      (hb.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have h1 : 1048576 * 3524 < 2 ^ (H - 48) * t :=
    (by decide : 1048576 * 3524 < (2 : ℕ) ^ 59).trans_le
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ ht))
  have h2 : 1048576 * 55184 < 2 ^ (H - 31) * t :=
    (by decide : 1048576 * 55184 < (2 : ℕ) ^ 76).trans_le
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ ht))
  obtain ⟨x, y, hx, hy, hxy⟩ := triplingRationalFive_paidMixer hp rationalFive24 hc (by decide)
    (by change 23 ≤ H - 48; omega) (by change 50 ≤ H - 48; omega)
    (hcost (by omega) hc (by decide) h1) hbelow
  obtain ⟨w, z, hw, hz, hwz⟩ := triplingRationalFive_paidMixer hp rationalFive20 he (by decide)
    (by change 54 ≤ H - 31; omega) (by change 76 ≤ H - 31; omega)
    (hcost (by omega) he (by decide) h2) hbelow
  have hlShape : (5 : ℤ) * (v : ℤ) = -1 + 2 ^ (1 + (H - 1)) * (t : ℤ) := by
    rw [show 1 + (H - 1) = H by omega]
    have hh : (5 : ℤ) * (v : ℤ) + 1 = 2 ^ H * (t : ℤ) := by exact_mod_cast hv
    omega
  have hrShape : (5 : ℤ) * ((v + 1 : ℕ) : ℤ) = 4 + 2 ^ (2 + (H - 2)) * (t : ℤ) := by
    rw [show 2 + (H - 2) = H by omega]
    have hh : (5 : ℤ) * (v : ℤ) + 1 = 2 ^ H * (t : ℤ) := by exact_mod_cast hv
    push_cast
    omega
  have hl : 5 * shortcutStep^[1] v = 1 + 2 ^ (H - 1) * (3 ^ 1 * t) := by
    exact_mod_cast shortcutRational_lift_numerator (by decide : (5 : ℤ) % 2 = 1)
      hlShape (z := 1) (e := 1) (by decide) (by decide)
  have hr : 5 * shortcutStep^[2] (v + 1) = 1 + 2 ^ (H - 2) * (3 ^ 0 * t) := by
    exact_mod_cast shortcutRational_lift_numerator (by decide : (5 : ℤ) % 2 = 1)
      hrShape (z := 1) (e := 0) (by decide) (by decide)
  have hleft := triplingRationalFive_samePhase hp hl hw (by dsimp [rationalFive20]; omega)
  have hmiddle := triplingRationalFive_samePhase hp hz hy (by dsimp [rationalFive20, rationalFive24]; omega)
  have hright := triplingRationalFive_samePhase hp hx hr (by dsimp [rationalFive24]; omega)
  exact (fiveCycleLabel hp rfl).trans
    (hleft.trans (hwz.trans (hmiddle.trans (hxy.symm.trans (hright.trans (fiveCycleLabel hp rfl).symm)))))

/-- The denominator-five return applies throughout the exact phase-three adjacent strip. -/
def TriplingDepthThreeFiveCycleCovered (b : ℕ) : Prop :=
  ∃ d u v : ℕ, (d = 0 ∨ d = 1) ∧ b = 2 ^ d * u ∧ 27 * u = 1 + 32 * v ∧ 2 ^ 107 ∣ 5 * v + 1

theorem triplingAgreement_of_depthThreeFiveCycleCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingDepthThreeFiveCycleCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, hd, rfl, hshape, t, ht⟩ := hc
  have hv : v ≤ u := by
    clear ht
    omega
  have hpow : 0 < (2 : ℕ) ^ d := by positivity
  have hb : v ≤ 2 ^ d * u := hv.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right u hpow)
  have htpos : 0 < t := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at ht
    omega
  have hphase : 3 = d + 2 ∨ 3 = d + 3 := by
    rcases hd with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact (triplingDepthThree_adjacent_iff hp hphase hshape).mpr
    (triplingRationalFive_adjacent_of_long hp hW (H := 107) (by decide) htpos ht hb hbelow)

#print axioms shortcutRational_lift_numerator
#print axioms triplingRationalFive_samePhase
#print axioms triplingRationalFive_paidMixer
#print axioms triplingRationalFive_adjacent_of_long
#print axioms triplingAgreement_of_depthThreeFiveCycleCovered

end CollatzConjecture
