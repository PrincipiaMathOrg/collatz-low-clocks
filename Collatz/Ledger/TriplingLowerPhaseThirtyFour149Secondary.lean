import Collatz.Ledger.TriplingLowerPhaseThirtyFour149PhaseOne

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 700

private theorem secondary149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def secondary149Witness (δ : ℕ) : TriplingLowerAffineForm := ⟨383805482, 3 ^ (112 - δ)⟩

private theorem secondary149Chart {δ : ℕ} (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (180 - δ)) (secondary149Witness δ) 23 0
      ⟨1151416451, 3 ^ (113 - δ)⟩
      [⟨⟨1795032190, 2 ^ 26 * 3 ^ (97 - δ)⟩, true, 0, 26, false⟩,
       ⟨⟨2019411208, 2 ^ 23 * 3 ^ (99 - δ)⟩, false, 26, 23, false⟩] = true := by
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

private theorem secondary149KnownLabel {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : 0 < w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P (3 ^ (h - 2) * w - 1) := by
  let U := (secondary149Witness δ).value t
  have hknown : P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P U :=
    triplingLowerAffinePath_labels hp hW (secondary149Chart hδ) ht hbudget hbelow
  have hU : 3 * U + 5 = 4 * (2 ^ (h - 2) * w) := by
    calc
      _ = triplingLowerPhaseThirtyFour149Neighbor δ t := by
        dsimp [U, secondary149Witness, TriplingLowerAffineForm.value, triplingLowerPhaseThirtyFour149Neighbor]
        rw [show 113 - δ = (112 - δ) + 1 by omega, pow_succ]
        ring
      _ = _ := by rw [hR, show (4 : ℕ) = 2 ^ 2 by decide, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hh]
  have htwo : shortcutStep^[2] U = 2 ^ (h - 2) * w - 1 := by
    have ho : ¬ Even U := by rw [Nat.even_iff]; omega
    have hf : shortcutStep U = 2 * (2 ^ (h - 2) * w - 1) := by
      rw [shortcutStep, ite_eq_right ho]
      omega
    rw [iterate_succ_apply', iterate_one, hf]
    exact shortcutFork_halvings 1 _
  exact hknown.trans ((secondary149Label hp htwo).trans
    (secondary149Label hp (adaptive_odd_shift (h - 2) w hw)))

private theorem secondary149Unit {δ t h w s q : ℕ} (hδ : δ ≤ 1) (hh : 2 ≤ h)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hs : 3 ^ (h - 2) * w = 1 + 2 ^ s * q) : q % 3 ≠ 0 := by
  intro he
  have hqmul : (2 ^ s * q) % 3 = 0 := by rw [Nat.mul_mod, he, mul_zero, Nat.zero_mod]
  have hv : (3 ^ (h - 2) * w) % 3 = 1 := by rw [hs, Nat.add_mod, hqmul]
  by_cases htwo : h = 2
  · have hRmod : triplingLowerPhaseThirtyFour149Neighbor δ t % 3 = 2 := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      have hdiv : (3 : ℕ) ∣ 3 ^ (113 - δ) := pow_dvd_pow 3 (by omega : 1 ≤ 113 - δ)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _))]
    rw [htwo, Nat.sub_self, pow_zero, one_mul] at hv
    rw [hR, htwo, Nat.mul_mod, hv] at hRmod
    exact (by decide : (2 ^ 2 % 3 * 1) % 3 ≠ 2) hRmod
  · have hdiv : (3 : ℕ) ∣ 3 ^ (h - 2) := pow_dvd_pow 3 (by omega : 1 ≤ h - 2)
    rw [Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _))] at hv
    contradiction

/-- When the second ternary index has a long binary tail, the raw source
has exactly three terminal halvings and enters a different positive lift. -/
theorem triplingLowerPhaseThirtyFour149_secondaryOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w s q : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w) (hq : Odd q)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ (h - 2) * w = 1 + 2 ^ s * q) (hs : 5 ≤ s)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hnine : 2 ^ 33 * q ≤ b)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase q (s - 2) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  have hsPow : (2 : ℕ) ^ s = 2 ^ 3 * 2 ^ (s - 3) := by rw [← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ s)]
  have hstart : 3 ^ h * w = 1 + 2 ^ 3 * (1 + 2 ^ (s - 3) * (9 * q)) := by
    calc
      _ = 9 * (3 ^ (h - 2) * w) := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hh]
      _ = _ := by rw [hshape, hsPow]; ring
  have hleft : P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (1 + 2 ^ (s - 3) * (9 * q)) := by
    rw [hR]
    refine (secondary149Label hp (adaptive_odd_shift h w hw.pos)).trans ?_
    rw [hstart, Nat.add_comm 1, Nat.add_sub_cancel]
    exact secondary149Label hp (shortcutFork_halvings 3 _)
  have hknown := secondary149KnownLabel hp hW hδ ht hh hw.pos hR hbudget hbelow
  rw [hshape, Nat.add_comm 1, Nat.add_sub_cancel] at hknown
  have hright := hknown.trans (secondary149Label hp (shortcutFork_halvings s q))
  have hunit := secondary149Unit hδ hh hR hshape
  have hpositive := triplingAgreement_of_pricedPositiveHalvingTail hp hW (n := s + 1) (by omega) hq hunit
    hnine (by rw [show s + 1 - 3 = s - 2 by omega]; exact hprice) hbelow
  have hshift : shortcutStep^[4] (1 + 2 ^ (s + 1) * q) = 1 + 2 ^ (s - 3) * (9 * q) := by
    rw [show s + 1 = 4 + (s - 3) by omega, pow_add, mul_assoc, shortcutIterate_add_pow,
      show shortcutStep^[4] 1 = 1 by decide, show shortcutSlope 4 1 = 9 by decide]
    ring
  exact hleft.trans ((hpositive.trans (secondary149Label hp hshift)).symm.trans hright.symm)

private theorem secondary149Cost {h s w q price : ℕ} (hshape : 3 ^ (h - 2) * w = 1 + 2 ^ s * q)
    (hc : price * 3 ^ (h - 2) ≤ 2 ^ (s + h)) : price * q ≤ 2 ^ h * w := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ s)
  have hq : 2 ^ s * q ≤ 3 ^ (h - 2) * w := by rw [hshape]; exact Nat.le_add_left _ _
  calc
    _ = price * (2 ^ s * q) := by ring
    _ ≤ price * (3 ^ (h - 2) * w) := Nat.mul_le_mul_left _ hq
    _ = (price * 3 ^ (h - 2)) * w := by ring
    _ ≤ 2 ^ (s + h) * w := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [pow_add]; ring

private theorem secondary149Coefficient {h s : ℕ} (hh : 2 ≤ h) (hs : 3 * h + 90 ≤ s) :
    (2 ^ 25 * 3 ^ ((s - 2) / 2 - 1)) * 3 ^ (h - 2) ≤ (2 : ℕ) ^ (s + h) := by
  let p := (s - 2) / 2 - 1
  let k := s - (3 * h + 90)
  have hsEq : s = 3 * h + 90 + k := (Nat.add_sub_of_le hs).symm
  have hp : 2 * (p + (h - 2)) ≤ 5 * h + 82 + k := by dsimp [p]; omega
  have hsquared : ((2 ^ 25 * 3 ^ p) * 3 ^ (h - 2)) ^ 2 ≤ ((2 : ℕ) ^ (s + h)) ^ 2 := calc
    _ = 2 ^ 50 * 3 ^ (2 * (p + (h - 2))) := by
      rw [mul_assoc, ← pow_add, mul_pow, ← pow_mul (2 : ℕ) 25 2,
        ← pow_mul (3 : ℕ) (p + (h - 2)) 2, Nat.mul_comm (p + (h - 2)) 2]
    _ ≤ 2 ^ 50 * 3 ^ (5 * h + 82 + k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp)
    _ = (3 ^ 5) ^ h * ((2 ^ 50 * 3 ^ 82) * 3 ^ k) := by rw [pow_add, pow_add, pow_mul]; ring
    _ ≤ (2 ^ 8) ^ h * (2 ^ 180 * (2 ^ 2) ^ k) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by
      rw [← pow_mul (2 : ℕ) (s + h) 2, show (s + h) * 2 = 8 * h + 180 + 2 * k by omega,
        pow_add (2 : ℕ) (8 * h + 180) (2 * k), pow_add (2 : ℕ) (8 * h) 180,
        pow_mul (2 : ℕ) 8 h, pow_mul (2 : ℕ) 2 k]
      ring
  by_contra! hn
  exact (not_lt_of_ge hsquared) (Nat.pow_lt_pow_left hn (by decide))

private theorem secondary149Prices {h s w q : ℕ} (hh : 2 ≤ h) (hs : 3 * h + 90 ≤ s) (hq : 0 < q)
    (hshape : 3 ^ (h - 2) * w = 1 + 2 ^ s * q) :
    2 ^ 33 * q ≤ 2 ^ h * w ∧ 1048576 * triplingPositiveSmallPhaseBase q (s - 2) < 2 ^ h * w := by
  have hnine : (2 : ℕ) ^ 33 * 3 ^ (h - 2) ≤ 2 ^ (s + h) := calc
    _ ≤ 2 ^ 33 * 4 ^ (h - 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2 ^ (33 + 2 * (h - 2)) := by
      rw [pow_add, pow_mul (2 : ℕ) 2 (h - 2), show (2 : ℕ) ^ 2 = 4 by decide]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let p := (s - 2) / 2 - 1
  have hcost := secondary149Cost hshape (secondary149Coefficient hh hs)
  have hsmall : 1048576 * triplingPositiveSmallPhaseBase q (s - 2) < (2 ^ 25 * 3 ^ p) * q := by
    have he : (if (s - 2) % 2 = 0 then 12 else 24) ≤ 24 := by split_ifs <;> decide
    have hpos : 0 < 3 ^ p * q := by positivity
    have hcap : 1048576 * (1 + 24 * (3 ^ p * q)) < 33554432 * (3 ^ p * q) := by omega
    calc
      _ ≤ 1048576 * (1 + 24 * (3 ^ p * q)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)
      _ < 33554432 * (3 ^ p * q) := hcap
      _ = _ := by ring
  exact ⟨secondary149Cost hshape hnine, hsmall.trans_le hcost⟩

/-- The second terminal run determines a new covered part of the exact
three-halving lane. -/
def TriplingLowerPhaseThirtyFour149SecondaryCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w s q : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ 3 ^ (h - 2) * w = 1 + 2 ^ s * q ∧ Odd q ∧ 3 * h + 90 ≤ s

theorem triplingAgreement_of_lowerPhaseThirtyFour149SecondaryCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149SecondaryCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, s, q, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hshape, hq, hs⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hraw : 2 ^ h * w ≤ 2 ^ d * u := calc
    _ = triplingLowerPhaseThirtyFour149Neighbor δ t := hR.symm
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  obtain ⟨hnine, hprice⟩ := secondary149Prices hh hs hq.pos hshape
  exact triplingLowerPhaseThirtyFour149_secondaryOfPrices hp hW hδ ht.pos hh hw hq hR hshape (by omega)
    hbudget (hnine.trans hraw) (hprice.trans_le (hraw.trans ((extendedTriplingWeight_ge _).trans (hW.1 _)))) hbelow

#print axioms triplingLowerPhaseThirtyFour149_secondaryOfPrices
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149SecondaryCovered

end CollatzConjecture
