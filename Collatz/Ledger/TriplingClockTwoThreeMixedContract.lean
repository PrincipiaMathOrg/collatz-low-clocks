import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

private theorem clockTwoMixedContractLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Two shortcuts on each arm consume two binary factors of the excess
above two and replace them with one factor of three. -/
theorem triplingPositive_twoOffsetFold {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (q a : ℕ) : P (2 + 4 ^ q * a) ↔ P (2 + 3 ^ q * a) := by
  induction q generalizing a with
  | zero => rfl
  | succ q ih =>
    have h : shortcutStep^[2] (2 + 4 ^ (q + 1) * a) = 2 + 4 ^ q * (3 * a) := by
      rw [show 2 + 4 ^ (q + 1) * a = 2 + 2 ^ 2 * (4 ^ q * a) by rw [pow_succ]; ring,
        shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
        show shortcutSlope 2 2 = 3 by decide]
      ring
    rw [show 3 ^ (q + 1) * a = 3 ^ q * (3 * a) by rw [pow_succ]; ring]
    exact (clockTwoMixedContractLabel hp h).trans (ih (3 * a))

/-- The protected phase window handles both terminal parities after the
contraction. The price is measured at an independent original base. -/
theorem triplingAgreement_of_mixedMinusFourFolds {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b q e u : ℕ} (hq : 15 ≤ q) (he : e ≤ 1) (hu : Odd u)
    (hprice : triplingPositiveMixedProxy q u < b) (hbelow : TriplingAgreementBelowWith W P b) :
    let v := 2 + 4 ^ q * (2 ^ e * u)
    P v ↔ P (3 * v - 4) := by
  let a := 2 ^ e * u
  change P (2 + 4 ^ q * a) ↔ P (3 * (2 + 4 ^ q * a) - 4)
  have hright : 3 * (2 + 4 ^ q * a) - 4 = 2 + 4 ^ q * (3 * a) := by
    rw [Nat.mul_add, mul_left_comm 3 (4 ^ q) a]
    omega
  rw [hright]
  apply (iff_congr (triplingPositive_twoOffsetFold hp q a) (triplingPositive_twoOffsetFold hp q (3 * a))).mpr
  have hcost (i : ℕ) (hi : i ≤ q) : triplingPositiveMixedProxy i u < b := by
    apply lt_of_le_of_lt _ hprice
    unfold triplingPositiveMixedProxy
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : i - 9 ≤ q - 9)))) _
  have hi0 : q - 2 + 2 = q := by omega
  have hi1 : q - 1 + 2 = q + 1 := by omega
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · have hwindow := triplingPositive_protectedPhaseWindow hp hW (i := q - 2) (j := q - 1)
      (e := 1) (f := 1) (by omega) (by omega) (by decide) (by decide) hu
      (hcost _ (max_le (by omega) (by omega))) hbelow
    simp only [triplingMixedPhaseLabel, one_ne_zero, ite_false, hi0, hi1] at hwindow
    simpa only [a, pow_zero, one_mul, pow_succ, mul_assoc] using hwindow
  · have hleft : 2 + 3 ^ q * a = 2 ^ 1 * (1 + 3 ^ q * u) := by dsimp only [a]; ring
    have hright : 2 + 3 ^ q * (3 * a) = 2 ^ 1 * (1 + 3 ^ (q + 1) * u) := by
      dsimp only [a]
      rw [pow_succ]
      ring
    rw [hleft, hright]
    have hL := triplingRationalBridgePhase hp (X := u) (n := 0) (E := q) (i := q - 1) hu (by omega)
    have hR := triplingRationalBridgePhase hp (X := u) (n := 0) (E := q + 1) (i := q) hu (by omega)
    simp only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] at hL hR
    have hwindow := triplingPositive_protectedPhaseWindow hp hW (i := q - 1) (j := q)
      (e := 0) (f := 0) (by omega) (by omega) (by decide) (by decide) hu
      (hcost _ (max_le (by omega) le_rfl)) hbelow
    simp only [triplingMixedPhaseLabel, ite_true] at hwindow
    exact (clockTwoMixedContractLabel hp (shortcutFork_halvings 1 _)).trans
      (hL.trans (hwindow.trans (hR.symm.trans (clockTwoMixedContractLabel hp (shortcutFork_halvings 1 _)).symm)))

/-- Every sufficiently long contraction fits the protected phase window
when the original excess is at most four times the raw allowance. -/
theorem triplingMixedMinusFour_proxyBudget {b q e u : ℕ} (hq : 29 ≤ q) (hu : 0 < u)
    (hbudget : 4 ^ q * (2 ^ e * u) ≤ 4 * b) : triplingPositiveMixedProxy q u < b := by
  have he : 1 ≤ (2 : ℕ) ^ e := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hfour : 4 ^ q * u ≤ 4 * b :=
    (Nat.mul_le_mul_left _ (by simpa only [one_mul] using Nat.mul_le_mul_right u he)).trans hbudget
  have hscaled : 4 * (4 ^ (q - 1) * u) ≤ 4 * b := by
    rwa [← mul_assoc, ← pow_succ', show q - 1 + 1 = q by omega]
  have hb : 4 ^ (q - 1) * u ≤ b := Nat.le_of_mul_le_mul_left hscaled (by decide : 0 < (4 : ℕ))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hsmall : 172 ≤ 172 * (3 ^ n * u) := Nat.le_mul_of_pos_right _ (by positivity)
  have hseed : (172 + 2 ^ 24 * 3 ^ 20 : ℕ) < 4 ^ 28 := by decide
  calc
    _ = 172 + (2 ^ 24 * 3 ^ 20) * (3 ^ n * u) := by
      unfold triplingPositiveMixedProxy
      rw [show 29 + n - 9 = 20 + n by omega, pow_add]
      ring
    _ ≤ (172 + 2 ^ 24 * 3 ^ 20) * (3 ^ n * u) := by rw [Nat.add_mul]; exact Nat.add_le_add_right hsmall _
    _ < 4 ^ 28 * (3 ^ n * u) := Nat.mul_lt_mul_of_pos_right hseed (by positivity)
    _ ≤ 4 ^ 28 * (4 ^ n * u) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) n))
    _ = 4 ^ (29 + n - 1) * u := by rw [show 29 + n - 1 = 28 + n by omega, pow_add]; ring
    _ ≤ b := hb

/-- On this half of the odd cofactor profile, seven ordinary shortcuts on
each arm of the raw comparison give the pair with shift minus four. -/
theorem triplingClockTwoThree_iff_mixedMinusFour {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (r : ℕ) :
    (P (95 + 128 * r) ↔ P (9 * (95 + 128 * r) - 1)) ↔
      (P (182 + 243 * r) ↔ P (3 * (182 + 243 * r) - 4)) := by
  have hl : shortcutStep^[7] (95 + 128 * r) = 182 + 243 * r := by
    rw [show 128 * r = 2 ^ 7 * r by rfl, shortcutIterate_add_pow,
      show shortcutStep^[7] 95 = 182 by decide, show shortcutSlope 7 95 = 243 by decide]
  have hr : shortcutStep^[7] (9 * (95 + 128 * r) - 1) = 3 * (182 + 243 * r) - 4 := by
    rw [show 9 * (95 + 128 * r) - 1 = 854 + 2 ^ 7 * (9 * r) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[7] 854 = 542 by decide,
      show shortcutSlope 7 854 = 81 by decide]
    omega
  exact iff_congr (clockTwoMixedContractLabel hp hl) (clockTwoMixedContractLabel hp hr)

def TriplingClockTwoThreeLongMixedCovered (b : ℕ) : Prop :=
  ∃ r : ℕ, b = 95 + 128 * r ∧ b % 9 = 1 ∧ 2 ^ 58 ∣ 180 + 243 * r

theorem triplingAgreement_of_clockTwoThreeLongMixedBelow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b r : ℕ} (hraw : 64 * r + 48 ≤ b) (hlong : 2 ^ 58 ∣ 180 + 243 * r)
    (hbelow : TriplingAgreementBelowWith W P b) : P (95 + 128 * r) ↔ P (9 * (95 + 128 * r) - 1) := by
  obtain ⟨k, hk⟩ := hlong
  have hkpos : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, mul_zero] at hk
    omega
  obtain ⟨h, u, hu, hodd⟩ := adaptive_exists_odd_part k hkpos
  let q := 29 + h / 2
  let e := h % 2
  have hq : 29 ≤ q := by dsimp only [q]; omega
  have he : e ≤ 1 := by dsimp only [e]; omega
  have hshape : 180 + 243 * r = 4 ^ q * (2 ^ e * u) := by
    rw [hk, hu, ← mul_assoc, ← pow_add,
      show 58 + h = 2 * q + e by dsimp only [q, e]; omega,
      pow_add, pow_mul]
    rw [← mul_assoc]
    rfl
  have hcost : triplingPositiveMixedProxy q u < b := triplingMixedMinusFour_proxyBudget hq hodd.pos
    (by rw [← hshape]; omega)
  have h := triplingAgreement_of_mixedMinusFourFolds hp hW (q := q) (e := e) (u := u)
    (by omega) he hodd hcost hbelow
  dsimp only at h
  rw [← hshape, show 2 + (180 + 243 * r) = 182 + 243 * r by ring] at h
  exact (triplingClockTwoThree_iff_mixedMinusFour hp r).mpr h

theorem triplingAgreement_of_clockTwoThreeLongMixedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoThreeLongMixedCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨r, hb, _, hlong⟩ := h
  have hraw : 64 * r + 48 ≤ 95 + 128 * r := by clear * - r; omega
  rw [hb] at hbelow ⊢
  exact triplingAgreement_of_clockTwoThreeLongMixedBelow hp hW hraw hlong hbelow

#print axioms triplingPositive_twoOffsetFold
#print axioms triplingAgreement_of_mixedMinusFourFolds
#print axioms triplingMixedMinusFour_proxyBudget
#print axioms triplingAgreement_of_clockTwoThreeLongMixedBelow
#print axioms triplingAgreement_of_clockTwoThreeLongMixedCovered

end CollatzConjecture
