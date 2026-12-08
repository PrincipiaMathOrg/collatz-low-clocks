import Collatz.Ledger.TriplingEvenSixGapS2Reset
import Collatz.Ledger.TriplingContractingInterval

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1200000

private theorem evenSixGapS2Contracting_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem evenSixGapS2Contracting_upperReplay {p k : ℕ} (hp : 0 < p)
    (hdiv : 8 ^ k ∣ 5 * p - 1) :
    shortcutStep^[3 * k] (9 * p - 1) = 9 * triplingContractingStep^[k] p - 1 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, ha⟩ := hdiv
    have h₀ : 5 * p - 1 = 8 * (8 ^ k * a) := by rw [ha, pow_succ]; ring
    have hmod : p % 8 = 5 := by omega
    obtain ⟨hpos, _, hmetric⟩ := triplingContractingStep_metric hmod
    have hdiv' : 8 ^ k ∣ 5 * triplingContractingStep p - 1 := by
      refine ⟨3 * a, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      rw [hmetric, h₀]
      ring
    have hstep : shortcutStep^[3] (9 * p - 1) = 9 * triplingContractingStep p - 1 := by
      rw [show 9 * p - 1 = 44 + 2 ^ 3 * (9 * (p / 8)) by omega, shortcutIterate_add_pow,
        show shortcutStep^[3] 44 = 17 by decide, show shortcutSlope 3 44 = 3 by decide]
      unfold triplingContractingStep
      omega
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, iterate_add_apply, hstep,
      ih hpos hdiv', iterate_succ_apply]

private theorem evenSixGapS2Contracting_price {j l z w k B : ℕ} (hcone : j + l + 9 ≤ k)
    (hsize : 2 ^ (l + 2) * z ≤ 3 ^ (l + 5 + 2 * j) * w) (hbase : 44 * (8 ^ j * w) ≤ B) :
    304 * z ≤ 2 ^ k * B := by
  let D := 2 ^ (l + 2)
  have h3 : (3 : ℕ) ^ (l + 5 + 2 * j) = 243 * (9 ^ j * 3 ^ l) := by
    rw [show l + 5 + 2 * j = 5 + 2 * j + l by ring]
    norm_num [pow_add, pow_mul, mul_assoc]
  have h2 : (2 : ℕ) ^ (j + l + 9) * (D * 8 ^ j) = 2048 * (16 ^ j * 4 ^ l) := by
    dsimp [D]
    rw [show (8 : ℕ) = 2 ^ 3 by decide, show (16 : ℕ) = 2 ^ 4 by decide,
      show (4 : ℕ) = 2 ^ 2 by decide, show (2048 : ℕ) = 2 ^ 11 by decide,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hcoeff : 304 * 243 * (9 ^ j * 3 ^ l) ≤ (44 * 2048) * (16 ^ j * 4 ^ l) :=
    Nat.mul_le_mul (by decide)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (9 : ℕ) ≤ 16) j)
        (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) l))
  have hpow : (2 : ℕ) ^ (j + l + 9) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hcone
  refine Nat.le_of_mul_le_mul_left (c := D) ?_ (by dsimp [D]; positivity)
  calc
    _ = 304 * (D * z) := by ring
    _ ≤ 304 * (3 ^ (l + 5 + 2 * j) * w) := Nat.mul_le_mul_left _ hsize
    _ = (304 * 243 * (9 ^ j * 3 ^ l)) * w := by rw [h3]; ring
    _ ≤ ((44 * 2048) * (16 ^ j * 4 ^ l)) * w := Nat.mul_le_mul_right _ hcoeff
    _ = 44 * ((2048 * (16 ^ j * 4 ^ l)) * w) := by ring
    _ = D * (2 ^ (j + l + 9) * (44 * (8 ^ j * w))) := by rw [← h2]; ring
    _ ≤ D * (2 ^ k * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hpow hbase)

def TriplingEvenSixGapS2ContractingCovered (t : ℕ) : Prop :=
  ∃ r j w l a k : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧
    let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
    Odd z ∧ 8 ^ k ∣ 5 * ((3 * z + 1) / 2) - 1 ∧ j + l + 9 ≤ k

/-- An odd gap-two reset enters the paired contraction. A sufficiently long
actual prefix supplies a direct ordinary visitor at the unchanged raw price. -/
theorem triplingAgreement_of_evenSixGapS2ContractingCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapS2ContractingCovered t) (hbudget : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, k, rfl, hv, hw, hx, hl, ha, hz, hdiv, hcone⟩ := h
  let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
  let p := (3 * z + 1) / 2
  let y := triplingContractingStep^[k] p
  obtain ⟨hlow, hupp, _, hsize, hbase⟩ := triplingEvenSixGapS2_outer hp hv hw hx hl ha
  change Odd z at hz
  have hz2 := Nat.odd_iff.mp hz
  have hpPos : 0 < p := by dsimp [p]; have := hz.pos; omega
  have hpSize : p ≤ 2 * z := by dsimp [p]; omega
  have hentry : shortcutStep (9 * z + 2) = 9 * p - 1 := by
    have hodd : Odd (9 * z + 2) := Nat.odd_iff.mpr (by omega)
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    dsimp [p]
    omega
  have hraw := hbase.trans hbudget
  have hprice := evenSixGapS2Contracting_price hcone hsize hraw
  have hsmall : 152 * p ≤ 2 ^ k * b := by
    calc
      _ ≤ 152 * (2 * z) := Nat.mul_le_mul_left _ hpSize
      _ = 304 * z := by ring
      _ ≤ _ := hprice
  have hweight := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hscaled : 152 * 3 ^ k * p ≤ 8 ^ k * W b := by
    calc
      _ = 3 ^ k * (152 * p) := by ring
      _ ≤ 3 ^ k * (2 ^ k * b) := Nat.mul_le_mul_left _ hsmall
      _ = (3 ^ k * 2 ^ k) * b := by ring
      _ ≤ 8 ^ k * b := by
        apply Nat.mul_le_mul_right
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := Nat.mul_le_mul_left _ hweight
  change 8 ^ k ∣ 5 * p - 1 at hdiv
  have hy : 0 < y := (triplingContractingStep_iterateMetric hpPos hdiv).1
  have hvisit : 38 * (4 * y - 1) < W b :=
    triplingContractingInterval_price_of_scaled (by decide : 0 < 38) hpPos hdiv hscaled
  have hresult := TriplingInitialInterval38.initial_interval hp hW hbelow
    (show 0 < 4 * y - 1 by omega) hvisit
  have hcontract := evenSixGapS2Contracting_label hp (evenSixGapS2Contracting_upperReplay hpPos hdiv)
  have hdonor := evenSixGapS2Contracting_label hp (adaptive_odd_shift 2 y hy)
  have hwalk : 38 * w < W b := by
    have hsmall' : 38 * w < 44 * (8 ^ j * w) :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 44) hw.pos).trans_le
        (Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (by positivity)))
    exact hsmall'.trans_le (hraw.trans hweight)
  have hleft := hlow.trans (TriplingInitialInterval38.initial_interval hp hW hbelow hw.pos hwalk)
  have hright := hupp.trans
    ((evenSixGapS2Contracting_label hp (show shortcutStep^[1] _ = _ from hentry)).trans
      (hcontract.trans (hdonor.symm.trans hresult)))
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

#print axioms triplingAgreement_of_evenSixGapS2ContractingCovered

end CollatzConjecture
