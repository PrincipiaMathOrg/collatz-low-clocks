import Collatz.Ledger.TriplingEvenSixGapS2Reset
import Collatz.Ledger.TriplingClockTwoOddCycleAdjacent

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

private theorem evenSixGapOddOrdinary_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k x y : ℕ} (he : shortcutStep^[k] x = y) :
    P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingEvenSixGapOddOrdinaryEntry (z : ℕ) : ℕ := (81 * z + 23) / 8

/-- The formerly blocked odd quarter of the reset has a three-shortcut entry. -/
theorem triplingEvenSixGapOddOrdinary_coordinates {z : ℕ} (hz : z % 8 = 1) :
    shortcutStep^[3] (9 * z + 2) = triplingEvenSixGapOddOrdinaryEntry z := by
  let k := z / 8
  have hz' : z = 1 + 8 * k := by dsimp only [k]; omega
  rw [hz', show 9 * (1 + 8 * k) + 2 = 11 + 2 ^ 3 * (9 * k) by ring,
    shortcutIterate_add_pow, show shortcutStep^[3] 11 = 13 by decide,
    show shortcutSlope 3 11 = 9 by decide]
  unfold triplingEvenSixGapOddOrdinaryEntry
  omega

/-- The ordinary visitor can use a further odd run, halvings, and positive cycle folds. -/
def TriplingEvenSixGapOddOrdinaryVisitor (budget z : ℕ) : Prop :=
  z % 8 = 1 ∧ ∃ v a H i m u : ℕ, 0 < a ∧ triplingEvenSixGapOddOrdinaryEntry z + 1 = 2 ^ v * a ∧
    3 ^ v * a - 1 = 2 ^ H * (i + 4 ^ m * u) ∧ (i = 1 ∨ i = 2) ∧
    38 * (i + 3 ^ m * u) < budget

theorem triplingAgreement_of_evenSixGapOddOrdinaryVisitor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b budget z : ℕ} (h : TriplingEvenSixGapOddOrdinaryVisitor budget z)
    (hbudget : budget ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (9 * z + 2) ↔ P 1 := by
  obtain ⟨hz, v, a, H, i, m, u, ha, hv, hH, hi, hprice⟩ := h
  have hr : triplingEvenSixGapOddOrdinaryEntry z = 2 ^ v * a - 1 := by omega
  have hrun : shortcutStep^[v] (triplingEvenSixGapOddOrdinaryEntry z) = 3 ^ v * a - 1 := by
    rw [hr]
    exact adaptive_odd_shift v a ha
  have hhalves : shortcutStep^[H] (3 ^ v * a - 1) = i + 4 ^ m * u := by
    rw [hH]
    exact shortcutFork_halvings H _
  have hmax : max (i + 3 ^ m * u) (1 + 3 ^ 0 * 0) = i + 3 ^ m * u := by
    apply max_eq_left
    rcases hi with rfl | rfl <;> omega
  have hfinish := triplingAgreement_of_positiveCycleInterval38 hp hW hi (Or.inl rfl)
    (m := m) (n := 0) (u := u) (v := 0)
    (by rw [hmax]; exact hprice.trans_le hbudget) hbelow
  exact (evenSixGapOddOrdinary_label hp (triplingEvenSixGapOddOrdinary_coordinates hz)).trans
    ((evenSixGapOddOrdinary_label hp hrun).trans ((evenSixGapOddOrdinary_label hp hhalves).trans
      (by simpa using hfinish)))

private theorem evenSixGapOddOrdinary_size {j l z w B : ℕ} (hl : 1 ≤ l) (hw : 0 < w)
    (hsize : 2 ^ (l + 2) * z ≤ 3 ^ (l + 5 + 2 * j) * w)
    (hbase : 44 * (8 ^ j * w) ≤ B) :
    494 * z < 2 ^ (j + l + 9) * B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  let D := (2 : ℕ) ^ (1 + k + 2)
  have h3 : (3 : ℕ) ^ (1 + k + 5 + 2 * j) = 729 * (9 ^ j * 3 ^ k) := by
    rw [show 1 + k + 5 + 2 * j = 6 + 2 * j + k by ring, pow_add, pow_add, pow_mul]
    norm_num [mul_assoc]
  have h2 : (2 : ℕ) ^ (j + (1 + k) + 9) * (D * 8 ^ j) = 8192 * (16 ^ j * 4 ^ k) := by
    dsimp only [D]
    rw [show (8 : ℕ) = 2 ^ 3 by decide, show (16 : ℕ) = 2 ^ 4 by decide,
      show (4 : ℕ) = 2 ^ 2 by decide, show (8192 : ℕ) = 2 ^ 13 by decide,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hpow : 9 ^ j * 3 ^ k ≤ (16 : ℕ) ^ j * 4 ^ k :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) j) (Nat.pow_le_pow_left (by decide) k)
  have hwprod : 0 < (16 : ℕ) ^ j * 4 ^ k * w := by positivity
  refine Nat.lt_of_mul_lt_mul_left (a := D) ?_
  calc
    _ = 494 * (D * z) := by ring
    _ ≤ 494 * (3 ^ (1 + k + 5 + 2 * j) * w) := Nat.mul_le_mul_left _ hsize
    _ = (494 * 729) * ((9 ^ j * 3 ^ k) * w) := by rw [h3]; ring
    _ ≤ (494 * 729) * ((16 ^ j * 4 ^ k) * w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
    _ < (44 * 8192) * ((16 ^ j * 4 ^ k) * w) := Nat.mul_lt_mul_of_pos_right (by decide) hwprod
    _ = 44 * ((8192 * (16 ^ j * 4 ^ k)) * w) := by ring
    _ = D * (2 ^ (j + (1 + k) + 9) * (44 * (8 ^ j * w))) := by rw [← h2]; ring
    _ ≤ D * (2 ^ (j + (1 + k) + 9) * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbase)

/-- A long enough actual halving run pays the ordinary visitor after any further odd run. -/
theorem triplingEvenSixGapOddOrdinaryVisitor_of_depth {j l v H z w a q B : ℕ}
    (hz : z % 8 = 1) (hzpos : 2 ≤ z) (hl : 1 ≤ l) (hw : 0 < w) (ha : 0 < a)
    (hsize : 2 ^ (l + 2) * z ≤ 3 ^ (l + 5 + 2 * j) * w)
    (hbase : 44 * (8 ^ j * w) ≤ B) (hv : triplingEvenSixGapOddOrdinaryEntry z + 1 = 2 ^ v * a)
    (hH : 3 ^ v * a - 1 = 2 ^ H * q) (hq : 0 < q) (hdepth : j + l + v + 9 ≤ H) :
    TriplingEvenSixGapOddOrdinaryVisitor B z := by
  have he : triplingEvenSixGapOddOrdinaryEntry z + 1 ≤ 13 * z := by
    unfold triplingEvenSixGapOddOrdinaryEntry
    omega
  have hs := evenSixGapOddOrdinary_size hl hw hsize hbase
  have hpow : 2 ^ (j + l + 9) * 4 ^ v ≤ (2 : ℕ) ^ (H + v) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcost : 38 * q < B := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (H + v)) ?_
    calc
      _ = 38 * (2 ^ v * (2 ^ H * q)) := by rw [pow_add]; ring
      _ = 38 * (2 ^ v * (3 ^ v * a - 1)) := by rw [hH]
      _ ≤ 38 * (2 ^ v * (3 ^ v * a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = 38 * (3 ^ v * (triplingEvenSixGapOddOrdinaryEntry z + 1)) := by rw [hv]; ring
      _ ≤ 38 * (3 ^ v * (13 * z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
      _ = 3 ^ v * (494 * z) := by ring
      _ < 3 ^ v * (2 ^ (j + l + 9) * B) := Nat.mul_lt_mul_of_pos_left hs (by positivity)
      _ ≤ 4 ^ v * (2 ^ (j + l + 9) * B) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) v)
      _ = (2 ^ (j + l + 9) * 4 ^ v) * B := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hpow
  refine ⟨hz, v, a, H, 1, 0, q - 1, ha, hv, ?_, Or.inl rfl, ?_⟩
  · rw [hH, pow_zero, one_mul, show 1 + (q - 1) = q by omega]
  · simpa only [pow_zero, one_mul, show 1 + (q - 1) = q by omega] using hcost

def TriplingEvenSixGapS2OddOrdinaryCovered (t : ℕ) : Prop :=
  ∃ r j w l a : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧
    TriplingEvenSixGapOddOrdinaryVisitor (32 * t - 1) (triplingEvenSixGapS2ResetBase (3 ^ l * a))

theorem triplingAgreement_of_evenSixGapS2OddOrdinaryCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W) {b t : ℕ}
    (h : TriplingEvenSixGapS2OddOrdinaryCovered t) (hbudget : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, rfl, hv, hw, hx, hl, ha, hvisit⟩ := h
  obtain ⟨hlow, hupp, _, _, hbase⟩ := triplingEvenSixGapS2_outer hp hv hw hx hl ha
  have hWb := hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hwalk : 38 * w < W b := by
    have hsmall : 38 * w < 44 * (8 ^ j * w) :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 44) hw.pos).trans_le
        (Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (by positivity)))
    exact hsmall.trans_le (hbase.trans hWb)
  have hleft := hlow.trans (TriplingInitialInterval38.initial_interval hp hW hbelow hw.pos hwalk)
  have hright := hupp.trans (triplingAgreement_of_evenSixGapOddOrdinaryVisitor hp hW hvisit hWb hbelow)
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

theorem triplingEvenSixGapS2OddOrdinaryCovered_of_depth {r j w l a v A H q : ℕ}
    (hv : 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w) (hw : Odd w)
    (hx : 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a) (hl : 1 ≤ l) (ha : Odd a)
    (hz : triplingEvenSixGapS2ResetBase (3 ^ l * a) % 8 = 1) (hA : 0 < A)
    (hR : triplingEvenSixGapOddOrdinaryEntry (triplingEvenSixGapS2ResetBase (3 ^ l * a)) + 1 = 2 ^ v * A)
    (hH : 3 ^ v * A - 1 = 2 ^ H * q) (hq : 0 < q) (hdepth : j + l + v + 9 ≤ H) :
    TriplingEvenSixGapS2OddOrdinaryCovered (4 * r + 2) := by
  let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
  obtain ⟨_, _, hz3, hsize, hbase⟩ := triplingEvenSixGapS2_outer
    (P := fun _ => True) (fun _ => Iff.rfl) hv hw hx hl ha
  have hzpos : 2 ≤ z := by change z % 3 = 2 at hz3; omega
  exact ⟨r, j, w, l, a, rfl, hv, hw, hx, hl, ha,
    triplingEvenSixGapOddOrdinaryVisitor_of_depth hz hzpos hl hw.pos hA hsize hbase hR hH hq hdepth⟩

#print axioms triplingEvenSixGapOddOrdinary_coordinates
#print axioms triplingAgreement_of_evenSixGapOddOrdinaryVisitor
#print axioms triplingEvenSixGapOddOrdinaryVisitor_of_depth
#print axioms triplingAgreement_of_evenSixGapS2OddOrdinaryCovered
#print axioms triplingEvenSixGapS2OddOrdinaryCovered_of_depth

end CollatzConjecture
