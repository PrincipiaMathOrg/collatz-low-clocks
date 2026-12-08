import Collatz.Ledger.TriplingLowerPhaseThirtyFour149
import Collatz.Ledger.TriplingPositiveReferenceAlignment

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700

private theorem shortSecondary149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def shortSecondary149Witness (δ : ℕ) : TriplingLowerAffineForm := ⟨383805482, 3 ^ (112 - δ)⟩

private def shortSecondary149Path (δ : ℕ) : List TriplingLowerAffineStep :=
  [⟨⟨1795032190, 2 ^ 26 * 3 ^ (97 - δ)⟩, true, 0, 26, false⟩,
   ⟨⟨2019411208, 2 ^ 23 * 3 ^ (99 - δ)⟩, false, 26, 23, false⟩]

private theorem shortSecondary149PathChecked {δ : ℕ} (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (180 - δ)) (shortSecondary149Witness δ) 23 0
      ⟨1151416451, 3 ^ (113 - δ)⟩ (shortSecondary149Path δ) = true := by
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

private theorem shortSecondary149Supported {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : 0 < w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P (3 ^ (h - 2) * w - 1) := by
  let U := (shortSecondary149Witness δ).value t
  have hknown : P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P U :=
    triplingLowerAffinePath_labels hp hW (shortSecondary149PathChecked hδ) ht hbudget hbelow
  have hU : 3 * U + 5 = triplingLowerPhaseThirtyFour149Neighbor δ t := by
    dsimp [U, shortSecondary149Witness, TriplingLowerAffineForm.value, triplingLowerPhaseThirtyFour149Neighbor]
    rw [show 113 - δ = (112 - δ) + 1 by omega, pow_succ]
    ring
  have hpow₂ : (2 : ℕ) ^ h = 4 * 2 ^ (h - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le hh]
  let y := 2 ^ (h - 2) * w
  have hUy : 3 * U + 5 = 4 * y := by rw [hU, hR, hpow₂, mul_assoc]
  have he : ¬ Even U := by rw [Nat.even_iff]; omega
  have hfst : shortcutStep U = 2 * (y - 1) := by rw [shortcutStep, ite_eq_right he]; omega
  have htwo : shortcutStep^[2] U = y - 1 := by
    rw [iterate_succ_apply', iterate_one, hfst]
    exact shortcutFork_halvings 1 _
  exact hknown.trans ((shortSecondary149Label hp htwo).trans
    (shortSecondary149Label hp (adaptive_odd_shift (h - 2) w hw)))

private theorem shortSecondary149Two {x y : ℕ} (h : 3 * x + 2 = 4 * y) : shortcutStep^[2] x = y := by
  have hx : Even x := by rw [Nat.even_iff]; omega
  have hy : ¬ Even (x / 2) := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply', iterate_one, show shortcutStep x = x / 2 by simp [shortcutStep, hx],
    show shortcutStep (x / 2) = (3 * (x / 2) + 1) / 2 by simp [shortcutStep, hy]]
  omega

/-- Both short secondary runs on their exact next labels. The original
neighbor uses the same paid support, then only ordinary shortcuts. -/
theorem triplingLowerPhaseThirtyFour149_shortSecondaryLabels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w E x : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (he : E = 2 ∨ E = 3) (hshape : 3 ^ (h - 1) * w = 4 ^ (E - 1) * x + 1)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    (P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (3 ^ E * x + 2)) ∧
      (P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P x) := by
  let B := 3 ^ (h - 2) * w - 1
  have hpow : (3 : ℕ) ^ (h - 1) = 3 * 3 ^ (h - 2) := by
    rw [show h - 1 = (h - 2) + 1 by omega, pow_succ']
  have hB : 3 * B + 2 = 4 ^ (E - 1) * x := by
    have hpos : 0 < 3 ^ (h - 2) * w := by have := hw.pos; positivity
    rw [hpow, mul_assoc] at hshape
    dsimp only [B]
    omega
  have hstart : 3 ^ h * w - 1 = 3 * (4 ^ (E - 1) * x) + 2 := by
    rw [show (3 : ℕ) ^ h = 3 * 3 ^ (h - 1) by rw [← pow_succ', show h - 1 + 1 = h by omega],
      mul_assoc, hshape, Nat.mul_add, mul_one]
    omega
  have hleft : P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (3 ^ h * w - 1) := by
    rw [hR]
    exact shortSecondary149Label hp (adaptive_odd_shift h w hw.pos)
  have hsup : P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P B :=
    shortSecondary149Supported hp hW hδ ht hh hw.pos hR hbudget hbelow
  rcases he with rfl | rfl
  · change 3 * B + 2 = 4 * x at hB
    have hright : shortcutStep^[2] (3 ^ h * w - 1) = 3 ^ 2 * x + 2 := by
      rw [hstart, show 3 * (4 ^ (2 - 1) * x) + 2 = 2 + 2 ^ 2 * (3 * x) by ring,
        shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
        show shortcutSlope 2 2 = 3 by decide]
      ring
    exact ⟨hleft.trans (shortSecondary149Label hp hright),
      hsup.trans (shortSecondary149Label hp (shortSecondary149Two hB))⟩
  · rw [show (4 : ℕ) ^ (3 - 1) * x = 4 * (4 * x) by ring] at hB
    have hright : shortcutStep^[4] (3 ^ h * w - 1) = 3 ^ 3 * x + 2 := by
      rw [hstart, show 3 * (4 ^ (3 - 1) * x) + 2 = 2 + 2 ^ 4 * (3 * x) by ring,
        shortcutIterate_add_pow, show shortcutStep^[4] 2 = 2 by decide,
        show shortcutSlope 4 2 = 9 by decide]
      ring
    exact ⟨hleft.trans (shortSecondary149Label hp hright),
      hsup.trans ((shortSecondary149Label hp (shortSecondary149Two hB)).trans
        (shortSecondary149Label hp (shortcutFork_halvings 2 x)))⟩

private def shortSecondary149Left : TriplingPositiveAffineReference := ⟨1, 0, 0, ⟨0, 0, by decide, by decide⟩⟩

private def shortSecondary149Right : ℕ → TriplingPositiveAffineReference
  | 2 => ⟨11, 0, 2, ⟨10, 4, by decide, by decide⟩⟩
  | _ => ⟨29, 0, 3, ⟨13, 5, by decide, by decide⟩⟩

/-- The two short families share the positive reference one. The only
terminal prices come from the two or three consecutive phase edges. -/
theorem triplingAgreement_of_shortSecondaryPositiveLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b n u E : ℕ} (he : E = 2 ∨ E = 3) (hn : 13 ≤ n) (hu : Odd u)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase u (n + E - 3) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 ^ n * u) ↔ P (3 ^ E * (1 + 2 ^ n * u) + 2) := by
  have hl : shortSecondary149Left.Ready n := by
    simp only [TriplingPositiveAffineReference.Ready, shortSecondary149Left, Nat.add_zero,
      Nat.sub_zero, Nat.zero_le, true_and]
    omega
  have hr : (shortSecondary149Right E).Ready n := by
    rcases he with rfl | rfl
    · change 10 ≤ n ∧ 3 ≤ (n - 10) / 2 + 6
      omega
    · change 13 ≤ n ∧ 3 ≤ (n - 13) / 2 + 8
      omega
  have hlast : triplingPositiveReferenceLastEdge shortSecondary149Left (shortSecondary149Right E) n = n + E - 3 := by
    rcases he with rfl | rfl
    · change max (n - 2) (n - 10 + 12 - 2) - 1 = n + 2 - 3
      omega
    · change max (n - 2) (n - 13 + 16 - 2) - 1 = n + 3 - 3
      omega
  have hw : 2 ^ n * u = 2 ^ n * u := rfl
  have h := triplingPositive_alignReferencesWithCap hp hW.2.1 shortSecondary149Left (shortSecondary149Right E)
    hw hu hl hr (Or.inr (by rwa [hlast])) hbelow
  have hvalL : shortSecondary149Left.value (2 ^ n * u) = 1 + 2 ^ n * u := by
    simp [TriplingPositiveAffineReference.value, shortSecondary149Left]
  have hvalR : (shortSecondary149Right E).value (2 ^ n * u) = 3 ^ E * (1 + 2 ^ n * u) + 2 := by
    rcases he with rfl | rfl <;>
      simp only [TriplingPositiveAffineReference.value, shortSecondary149Right, pow_zero, one_mul] <;> ring
  rwa [hvalL, hvalR] at h

theorem triplingLowerPhaseThirtyFour149_shortSecondaryOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w n u E : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w) (he : E = 2 ∨ E = 3)
    (hshape : 3 ^ (h - 1) * w = 4 ^ (E - 1) * (1 + 2 ^ n * u) + 1) (hn : 13 ≤ n) (hu : Odd u)
    (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase u (n + E - 3) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  obtain ⟨hl, hr⟩ := triplingLowerPhaseThirtyFour149_shortSecondaryLabels hp hW hδ ht hh hw hR he hshape hbudget hbelow
  exact hl.trans ((triplingAgreement_of_shortSecondaryPositiveLift hp hW he hn hu hprice hbelow).symm.trans hr.symm)

private theorem shortSecondary149Coefficient {h n : ℕ} (hh : 2 ≤ h) (hn : 3 * h + 96 ≤ n) :
    (2 ^ 25 * 3 ^ (n / 2 - 1)) * 3 ^ (h - 1) ≤ (2 : ℕ) ^ (n + h + 2) := by
  let p := n / 2 - 1
  let k := n - (3 * h + 96)
  have heq : n = 3 * h + 96 + k := (Nat.add_sub_of_le hn).symm
  have hm : 2 * (p + (h - 1)) ≤ 5 * h + 92 + k := by dsimp [p]; omega
  have hsquared : ((2 ^ 25 * 3 ^ p) * 3 ^ (h - 1)) ^ 2 ≤ ((2 : ℕ) ^ (n + h + 2)) ^ 2 := calc
    _ = 2 ^ 50 * 3 ^ (2 * (p + (h - 1))) := by
      rw [mul_assoc, ← pow_add, mul_pow, ← pow_mul (2 : ℕ) 25 2,
        ← pow_mul (3 : ℕ) (p + (h - 1)) 2, Nat.mul_comm (p + (h - 1)) 2]
    _ ≤ 2 ^ 50 * 3 ^ (5 * h + 92 + k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
    _ = (3 ^ 5) ^ h * ((2 ^ 50 * 3 ^ 92) * 3 ^ k) := by rw [pow_add, pow_add, pow_mul]; ring
    _ ≤ (2 ^ 8) ^ h * (2 ^ 196 * (2 ^ 2) ^ k) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by
      rw [← pow_mul (2 : ℕ) (n + h + 2) 2, show (n + h + 2) * 2 = 8 * h + 196 + 2 * k by omega,
        pow_add (2 : ℕ) (8 * h + 196) (2 * k), pow_add (2 : ℕ) (8 * h) 196,
        pow_mul (2 : ℕ) 8 h, pow_mul (2 : ℕ) 2 k]
      ring
  by_contra! hfail
  exact (not_lt_of_ge hsquared) (Nat.pow_lt_pow_left hfail (by decide))

private theorem shortSecondary149Price {h w n u E : ℕ} (hh : 2 ≤ h) (hn : 3 * h + 96 ≤ n)
    (hu : 0 < u) (he : E = 2 ∨ E = 3)
    (hshape : 3 ^ (h - 1) * w = 4 ^ (E - 1) * (1 + 2 ^ n * u) + 1) :
    1048576 * triplingPositiveSmallPhaseBase u (n + E - 3) < 2 ^ h * w := by
  have hx : 2 ^ (n + 2) * u ≤ 3 ^ (h - 1) * w := by
    rw [pow_add, hshape]
    have hc : (4 : ℕ) ≤ 4 ^ (E - 1) := Nat.pow_le_pow_right (show 0 < (4 : ℕ) by decide) (by omega : 1 ≤ E - 1)
    calc
      _ = 4 * (2 ^ n * u) := by ring
      _ ≤ 4 ^ (E - 1) * (1 + 2 ^ n * u) := Nat.mul_le_mul hc (Nat.le_add_left _ _)
      _ ≤ _ := Nat.le_add_right _ _
  have hcost : (2 ^ 25 * 3 ^ (n / 2 - 1)) * u ≤ 2 ^ h * w := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ (n + 2))
    calc
      _ = (2 ^ 25 * 3 ^ (n / 2 - 1)) * (2 ^ (n + 2) * u) := by ring
      _ ≤ (2 ^ 25 * 3 ^ (n / 2 - 1)) * (3 ^ (h - 1) * w) := Nat.mul_le_mul_left _ hx
      _ = ((2 ^ 25 * 3 ^ (n / 2 - 1)) * 3 ^ (h - 1)) * w := by ring
      _ ≤ 2 ^ (n + h + 2) * w := Nat.mul_le_mul_right _ (shortSecondary149Coefficient hh hn)
      _ = _ := by rw [show n + h + 2 = (n + 2) + h by omega, pow_add, mul_assoc]
  have hm : (n + E - 3) / 2 - 1 ≤ n / 2 - 1 := by omega
  have hcoef : (if (n + E - 3) % 2 = 0 then 12 else 24) ≤ 24 := by split_ifs <;> decide
  have hp : 3 ^ ((n + E - 3) / 2 - 1) * u ≤ 3 ^ (n / 2 - 1) * u :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm)
  have hb : 0 < 3 ^ (n / 2 - 1) * u := by positivity
  have hcap : 1048576 * (1 + 24 * (3 ^ (n / 2 - 1) * u)) < 33554432 * (3 ^ (n / 2 - 1) * u) := by omega
  calc
    _ ≤ 1048576 * (1 + 24 * (3 ^ (n / 2 - 1) * u)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul hcoef hp) _)
    _ < 33554432 * (3 ^ (n / 2 - 1) * u) := hcap
    _ = (2 ^ 25 * 3 ^ (n / 2 - 1)) * u := by ring
    _ ≤ _ := hcost

def TriplingLowerPhaseThirtyFour149ShortSecondaryCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w E n v : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ (E = 2 ∨ E = 3) ∧ 3 ^ (h - 1) * w = 4 ^ (E - 1) * (1 + 2 ^ n * v) + 1 ∧
    Odd v ∧ 3 * h + 96 ≤ n

theorem triplingAgreement_of_lowerPhaseThirtyFour149ShortSecondaryCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149ShortSecondaryCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, E, n, v, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, he, hshape, hv, hn⟩ := hc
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
  have hprice := (shortSecondary149Price hh hn hv.pos he hshape).trans_le
    (hraw.trans ((extendedTriplingWeight_ge _).trans (hW.1 _)))
  exact triplingLowerPhaseThirtyFour149_shortSecondaryOfPrices hp hW hδ ht.pos hh hw hR he hshape
    (by omega) hv hbudget hprice hbelow

#print axioms triplingLowerPhaseThirtyFour149_shortSecondaryLabels
#print axioms triplingAgreement_of_shortSecondaryPositiveLift
#print axioms triplingLowerPhaseThirtyFour149_shortSecondaryOfPrices
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149ShortSecondaryCovered

end CollatzConjecture
