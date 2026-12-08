import Collatz.Ledger.TriplingLowerPhaseThirtyFour149ProtectedTwo

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 700

private theorem nearOne149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Each dyadic positive lift has a single flattened phase index. -/
theorem triplingPositive_flatLiftLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {v a m : ℕ} (hv : Odd v) (ha : 1 ≤ a / 2 + m) :
    P (1 + 2 ^ a * (3 ^ m * v)) ↔ P (triplingPositiveFlatPhase v (a + 2 * m - 2)) := by
  let i := a / 2 + m - 1
  have hi : (a + 2 * m - 2) / 2 = i := by dsimp [i]; omega
  have he : (a + 2 * m - 2) % 2 = a % 2 := by omega
  rw [triplingPositiveFlatPhase, hi, he]
  exact triplingRationalBridgePhase hp hv (by dsimp [i]; omega)

/-- The positive references 1 and 8 differ by one protected phase edge
after lifting the tripling pair at a binary neighborhood of one. -/
theorem triplingAgreement_of_protectedTriplingNearOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b s v : ℕ} (hs : 18 ≤ s) (hv : Odd v)
    (hbudget : triplingPositiveProtectedPhasePrice (s - 1) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 ^ s * v) ↔ P (9 * (1 + 2 ^ s * v) - 1) := by
  have hshape : 9 * (1 + 2 ^ s * v) - 1 = 8 + 2 ^ 3 * (2 ^ (s - 3) * (9 * v)) := by
    have hpow : (2 : ℕ) ^ 3 * (2 ^ (s - 3) * (9 * v)) = 2 ^ s * (9 * v) := by
      rw [← mul_assoc, ← pow_add, show 3 + (s - 3) = s by omega]
    rw [hpow, mul_add, show 9 * 1 = 8 + 1 by decide]
    have he : 9 * (2 ^ s * v) = 2 ^ s * (9 * v) := by ring
    rw [he]
    omega
  have hupper : shortcutStep^[3] (9 * (1 + 2 ^ s * v) - 1) = 1 + 2 ^ (s - 3) * (3 ^ 2 * v) := by
    rw [hshape, shortcutIterate_add_pow, show shortcutStep^[3] 8 = 1 by decide,
      show shortcutSlope 3 8 = 1 by decide, one_mul, show (3 : ℕ) ^ 2 = 9 by decide]
  have hl : P (1 + 2 ^ s * v) ↔ P (triplingPositiveFlatPhase v (s - 2)) := by
    have h := triplingPositive_flatLiftLabel hp (a := s) (m := 0) hv (by omega)
    simpa only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero] using h
  have hu := (nearOne149Label hp hupper).trans (triplingPositive_flatLiftLabel hp hv (by omega))
  have hm := triplingPositive_lightFlatWindow hp hW hv (by omega : 16 ≤ s - 2)
    (by omega : s - 2 ≤ s - 1) hbudget hbelow
  rw [show s - 3 + 2 * 2 - 2 = s - 1 by omega] at hu
  exact hl.trans (hm.trans hu.symm)

/-- In the two-halving secondary branch both ordinary labels become the
tripling pair centered at \((3^h w+1)/8\). -/
theorem triplingLowerPhaseThirtyFour149_secondaryTwoTriplingLabels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w z : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hz : 3 ^ h * w + 1 = 8 * z) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (9 * z - 1)) ∧
      (P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P z) := by
  let A := 3 ^ (h - 1) * w
  let X := A / 4
  have hA : 3 * A + 1 = 8 * z := by
    dsimp only [A]
    rw [← mul_assoc, show 3 * 3 ^ (h - 1) = 3 ^ h by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]]
    exact hz
  have hm : A % 4 = 1 := by omega
  have hX : A = 4 * X + 1 := by
    dsimp only [X]
    have h := Nat.mod_add_div A 4
    omega
  have hpz : 3 * X + 1 = 2 * z := by rw [hX] at hA; omega
  have hodd : ¬ Even X := by rw [Nat.even_iff]; omega
  have hodd' : ¬ Even (3 ^ 2 * X + 2) := by
    rw [Nat.even_iff, show (3 : ℕ) ^ 2 = 9 by decide]
    rw [Nat.even_iff] at hodd
    omega
  have hleft : shortcutStep X = z := by
    rw [shortcutStep, ite_eq_right hodd]
    omega
  have hright : shortcutStep (3 ^ 2 * X + 2) = 9 * z - 1 := by
    rw [shortcutStep, ite_eq_right hodd', show (3 : ℕ) ^ 2 = 9 by decide]
    omega
  obtain ⟨hl, hr⟩ := triplingLowerPhaseThirtyFour149_shortSecondaryLabels hp hW
    hδ ht hh hw hR (Or.inl rfl) (show 3 ^ (h - 1) * w = 4 ^ (2 - 1) * X + 1 from hX)
    hbudget hbelow
  exact ⟨hl.trans (nearOne149Label hp (k := 1) (by simpa only [iterate_one] using hright)),
    hr.trans (nearOne149Label hp (k := 1) (by simpa only [iterate_one] using hleft))⟩

private theorem nearOne149Coefficient {h s : ℕ} (hs : 3 * h + 25 ≤ s) :
    (2 ^ 16 * 3 ^ (s / 2 - 5)) * 3 ^ h ≤ (2 : ℕ) ^ (h + s + 3) := by
  let k := s - (3 * h + 25)
  let p := s / 2 - 5
  have hm : 2 * (p + h) ≤ 5 * h + 15 + k := by dsimp [p, k]; omega
  have hsquared : ((2 ^ 16 * 3 ^ p) * 3 ^ h) ^ 2 ≤ ((2 : ℕ) ^ (h + s + 3)) ^ 2 := calc
    _ = 2 ^ 32 * 3 ^ (2 * (p + h)) := by
      rw [mul_assoc, ← pow_add, mul_pow, ← pow_mul (2 : ℕ) 16 2,
        ← pow_mul (3 : ℕ) (p + h) 2, Nat.mul_comm (p + h) 2]
    _ ≤ 2 ^ 32 * 3 ^ (5 * h + 15 + k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
    _ = (3 ^ 5) ^ h * ((2 ^ 32 * 3 ^ 15) * 3 ^ k) := by rw [pow_add, pow_add, pow_mul]; ring
    _ ≤ (2 ^ 8) ^ h * (2 ^ 56 * (2 ^ 2) ^ k) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by
      rw [← pow_mul (2 : ℕ) (h + s + 3) 2, show (h + s + 3) * 2 = 8 * h + 56 + 2 * k by dsimp [k]; omega,
        pow_add (2 : ℕ) (8 * h + 56) (2 * k), pow_add (2 : ℕ) (8 * h) 56,
        pow_mul (2 : ℕ) 8 h, pow_mul (2 : ℕ) 2 k]
      ring
  by_contra! hfail
  exact (not_lt_of_ge hsquared) (Nat.pow_lt_pow_left hfail (by decide))

theorem triplingLowerPhaseThirtyFour149_nearOneFunding {h s v w : ℕ} (hs : 3 * h + 25 ≤ s)
    (hshape : 3 ^ h * w = 7 + 2 ^ (s + 3) * v) :
    triplingPositiveProtectedPhasePrice (s - 1) * v ≤ 2 ^ h * w := by
  have hx : 2 ^ (s + 3) * v ≤ 3 ^ h * w := by rw [hshape]; exact Nat.le_add_left _ _
  have hcost : (2 ^ 16 * 3 ^ (s / 2 - 5)) * v ≤ 2 ^ h * w := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ (s + 3))
    calc
      _ = (2 ^ 16 * 3 ^ (s / 2 - 5)) * (2 ^ (s + 3) * v) := by ring
      _ ≤ (2 ^ 16 * 3 ^ (s / 2 - 5)) * (3 ^ h * w) := Nat.mul_le_mul_left _ hx
      _ = ((2 ^ 16 * 3 ^ (s / 2 - 5)) * 3 ^ h) * w := by ring
      _ ≤ 2 ^ (h + s + 3) * w := Nat.mul_le_mul_right _ (nearOne149Coefficient hs)
      _ = _ := by rw [show h + s + 3 = (s + 3) + h by omega, pow_add, mul_assoc]
  have hcoef : triplingPositiveProtectedPhasePrice (s - 1) ≤ 2 ^ 16 * 3 ^ (s / 2 - 5) := by
    have h := show ((s - 1) - 1) / 2 - 4 = s / 2 - 5 by omega
    have hpos : 1 ≤ (3 : ℕ) ^ (s / 2 - 5) := Nat.succ_le_of_lt (by positivity)
    rw [triplingPositiveProtectedPhasePrice, h]
    norm_num
    omega
  exact (Nat.mul_le_mul_right _ hcoef).trans hcost

def TriplingLowerPhaseThirtyFour149SecondaryNearOneCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w s v : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ 3 ^ h * w = 7 + 2 ^ (s + 3) * v ∧ Odd v ∧ 3 * h + 25 ≤ s

theorem triplingAgreement_of_lowerPhaseThirtyFour149SecondaryNearOneCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149SecondaryNearOneCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, s, v, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hshape, hv, hs⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hz : 3 ^ h * w + 1 = 8 * (1 + 2 ^ s * v) := by rw [hshape, pow_add]; ring
  obtain ⟨hl, hr⟩ := triplingLowerPhaseThirtyFour149_secondaryTwoTriplingLabels hp hW
    hδ ht.pos hh hw hR hz hbudget hbelow
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRle : 2 ^ h * w ≤ 2 ^ d * u := calc
    _ = triplingLowerPhaseThirtyFour149Neighbor δ t := hR.symm
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  have hprice := (triplingLowerPhaseThirtyFour149_nearOneFunding hs hshape).trans hRle
  have hterm := triplingAgreement_of_protectedTriplingNearOne hp hW (by omega : 18 ≤ s) hv hprice hbelow
  exact hl.trans (hterm.symm.trans hr.symm)

#print axioms triplingPositive_flatLiftLabel
#print axioms triplingAgreement_of_protectedTriplingNearOne
#print axioms triplingLowerPhaseThirtyFour149_secondaryTwoTriplingLabels
#print axioms triplingLowerPhaseThirtyFour149_nearOneFunding
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149SecondaryNearOneCovered

end CollatzConjecture
