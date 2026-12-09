import Collatz.Ledger.TriplingEvenSixGapS2Reset

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1200000

private theorem evenSixGapQuarterReset_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (he : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingGapTwoQuarterResetStep (z : ℕ) : ℕ := 9 * (z / 128)

/-- The quarter's upper arm returns to a much smaller gap-two coordinate
on the width-one class two modulo 128. -/
theorem triplingGapTwoQuarterResetStep_coordinates {z : ℕ} (hz : z % 128 = 2) :
    shortcutStep^[7] (9 * z + 2) = 9 * triplingGapTwoQuarterResetStep z + 2 ∧
      128 * triplingGapTwoQuarterResetStep z ≤ 9 * z ∧
      128 * (119 * triplingGapTwoQuarterResetStep z + 18) = 9 * (119 * z + 18) := by
  let k := z / 128
  have hform : z = 2 + 128 * k := by dsimp [k]; omega
  change shortcutStep^[7] (9 * z + 2) = 9 * (9 * k) + 2 ∧
    128 * (9 * k) ≤ 9 * z ∧ 128 * (119 * (9 * k) + 18) = 9 * (119 * z + 18)
  refine ⟨?_, by omega, by omega⟩
  rw [show 9 * z + 2 = 20 + 2 ^ 7 * (9 * k) by omega, shortcutIterate_add_pow,
    show shortcutStep^[7] 20 = 2 by decide, show shortcutSlope 7 20 = 9 by decide]
  ring

/-- The signed affine coordinate certifies every available quarter reset. -/
theorem triplingGapTwoQuarterResetStep_iterates {z n : ℕ} (hdiv : 128 ^ n ∣ 119 * z + 18) :
    let y := triplingGapTwoQuarterResetStep^[n] z
    shortcutStep^[7 * n] (9 * z + 2) = 9 * y + 2 ∧
      128 ^ n * y ≤ 9 ^ n * z ∧ 128 ^ n * (119 * y + 18) = 9 ^ n * (119 * z + 18) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := hdiv
    have hroot : 119 * z + 18 = 128 * (128 ^ n * a) := by rw [ha, pow_succ]; ring
    obtain ⟨hstep, hbound, hmetric⟩ := triplingGapTwoQuarterResetStep_coordinates (show z % 128 = 2 by omega)
    let q := triplingGapTwoQuarterResetStep z
    have hdiv' : 128 ^ n ∣ 119 * q + 18 := by
      refine ⟨9 * a, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 128)
      rw [show 128 * (119 * q + 18) = 9 * (119 * z + 18) from hmetric, hroot]
      ring
    obtain ⟨hr, hsize, hsizeExact⟩ := ih hdiv'
    dsimp only
    rw [iterate_succ_apply (f := triplingGapTwoQuarterResetStep)]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 7 * (n + 1) = 7 * n + 7 by ring, iterate_add_apply, hstep]
      exact hr
    · rw [pow_succ (128 : ℕ), pow_succ (9 : ℕ)]
      calc
        _ = 128 * (128 ^ n * triplingGapTwoQuarterResetStep^[n] q) := by ring
        _ ≤ 128 * (9 ^ n * q) := Nat.mul_le_mul_left _ hsize
        _ = 9 ^ n * (128 * q) := by ring
        _ ≤ 9 ^ n * (9 * z) := Nat.mul_le_mul_left _ hbound
        _ = _ := by ring
    · rw [pow_succ (128 : ℕ), pow_succ (9 : ℕ)]
      calc
        _ = 128 * (128 ^ n * (119 * triplingGapTwoQuarterResetStep^[n] q + 18)) := by ring
        _ = 128 * (9 ^ n * (119 * q + 18)) := by rw [hsizeExact]
        _ = 9 ^ n * (128 * (119 * q + 18)) := by ring
        _ = 9 ^ n * (9 * (119 * z + 18)) := by rw [show 128 * (119 * q + 18) = _ from hmetric]
        _ = _ := by ring

private theorem evenSixGapQuarterReset_price {j l n z w B : ℕ} (hcone : j + l + 3 ≤ n)
    (hsize : 2 ^ (l + 2) * z ≤ 3 ^ (l + 5 + 2 * j) * w) (hbase : 44 * (8 ^ j * w) ≤ B)
    (hw : 0 < w) : 418 * 9 ^ n * z < 128 ^ n * B := by
  let D := 2 ^ (l + 2)
  have hthree : (9 : ℕ) ^ (j + l + 3) * 3 ^ (l + 5 + 2 * j) =
      3 ^ 11 * (81 ^ j * 27 ^ l) := by
    calc
      _ = 3 ^ (2 * (j + l + 3) + (l + 5 + 2 * j)) := by simp only [pow_add, pow_mul]; rfl
      _ = 3 ^ (11 + (4 * j + 3 * l)) := by congr 1; omega
      _ = _ := by simp only [pow_add, pow_mul]; rfl
  have htwo : (128 : ℕ) ^ (j + l + 3) * (D * 8 ^ j) =
      2 ^ 23 * (1024 ^ j * 256 ^ l) := by
    dsimp [D]
    calc
      _ = 2 ^ (7 * (j + l + 3) + (l + 2 + 3 * j)) := by simp only [pow_add, pow_mul]; rfl
      _ = 2 ^ (23 + (10 * j + 8 * l)) := by congr 1; omega
      _ = _ := by simp only [pow_add, pow_mul]; rfl
  have hcoeff : 418 * 3 ^ 11 * (81 ^ j * 27 ^ l) < 44 * 2 ^ 23 * (1024 ^ j * 256 ^ l) := by
    calc
      _ < (44 * 2 ^ 23) * (81 ^ j * 27 ^ l) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide) j) (Nat.pow_le_pow_left (by decide) l))
  have hstart : 418 * 9 ^ (j + l + 3) * z < 128 ^ (j + l + 3) * B := by
    have he : D * (418 * 9 ^ (j + l + 3) * z) < D * (128 ^ (j + l + 3) * B) := by
      calc
        _ = (418 * 9 ^ (j + l + 3)) * (D * z) := by ring
        _ ≤ (418 * 9 ^ (j + l + 3)) * (3 ^ (l + 5 + 2 * j) * w) := Nat.mul_le_mul_left _ hsize
        _ = (418 * (9 ^ (j + l + 3) * 3 ^ (l + 5 + 2 * j))) * w := by ring
        _ = (418 * 3 ^ 11 * (81 ^ j * 27 ^ l)) * w := by rw [hthree]; ring
        _ < (44 * 2 ^ 23 * (1024 ^ j * 256 ^ l)) * w := Nat.mul_lt_mul_of_pos_right hcoeff hw
        _ = 44 * ((2 ^ 23 * (1024 ^ j * 256 ^ l)) * w) := by ring
        _ = D * (128 ^ (j + l + 3) * (44 * (8 ^ j * w))) := by rw [← htwo]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbase)
    exact Nat.lt_of_mul_lt_mul_left he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcone
  rw [pow_add (9 : ℕ), pow_add (128 : ℕ)]
  calc
    _ = 9 ^ k * (418 * 9 ^ (j + l + 3) * z) := by ring
    _ < 9 ^ k * (128 ^ (j + l + 3) * B) := Nat.mul_lt_mul_of_pos_left hstart (by positivity)
    _ ≤ 128 ^ k * (128 ^ (j + l + 3) * B) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ring

def TriplingEvenSixGapS2QuarterResetCovered (t : ℕ) : Prop :=
  ∃ r j w l a n : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧ j + l + 3 ≤ n ∧
    128 ^ n ∣ 119 * triplingEvenSixGapS2ResetBase (3 ^ l * a) + 18

/-- An arbitrary run of the quarter reset gives an ordinary smaller visitor
at the original raw allowance, including at width one with zero paired contractions. -/
theorem triplingAgreement_of_evenSixGapS2QuarterResetCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapS2QuarterResetCovered t) (hbudget : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, n, rfl, hv, hw, hx, hl, ha, hcone, hd⟩ := h
  let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
  let y := triplingGapTwoQuarterResetStep^[n] z
  obtain ⟨hlow, hupp, _, hsize, hbase⟩ := triplingEvenSixGapS2_outer hp hv hw hx hl ha
  obtain ⟨hiter, hym, hmetric⟩ := triplingGapTwoQuarterResetStep_iterates hd
  have hy : 0 < y := by
    by_contra! he
    have hzero : y = 0 := by omega
    change 128 ^ n * (119 * y + 18) = 9 ^ n * (119 * z + 18) at hmetric
    rw [hzero, mul_zero, zero_add] at hmetric
    have hdiv : 81 ∣ 128 ^ n * 18 := by
      rw [hmetric]
      exact (Nat.pow_dvd_pow 9 (by omega : 2 ≤ n)).trans (dvd_mul_right _ _)
    exact (by decide : ¬ (81 : ℕ) ∣ 18) (((by decide : Nat.Coprime 81 128).pow_right n).dvd_of_dvd_mul_left hdiv)
  have hweight := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hprice := evenSixGapQuarterReset_price hcone hsize (hbase.trans (hbudget.trans hweight)) hw.pos
  have hsmall : 418 * y < W b := by
    have he : 128 ^ n * (418 * y) < 128 ^ n * W b := by
      calc
        _ = 418 * (128 ^ n * y) := by ring
        _ ≤ 418 * (9 ^ n * z) := Nat.mul_le_mul_left _ hym
        _ < _ := by simpa only [mul_assoc] using hprice
    exact Nat.lt_of_mul_lt_mul_left he
  have hvisit : 38 * (9 * y + 2) < W b :=
    (show 38 * (9 * y + 2) ≤ 418 * y by omega).trans_lt hsmall
  have hwalk : 38 * w < W b := by
    have hs : 38 * w < 44 * (8 ^ j * w) :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 44) hw.pos).trans_le
        (Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (by positivity)))
    exact hs.trans_le (hbase.trans (hbudget.trans hweight))
  have hleft := hlow.trans (TriplingInitialInterval38.initial_interval hp hW hbelow hw.pos hwalk)
  have hright := hupp.trans ((evenSixGapQuarterReset_label hp hiter).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow (by positivity) hvisit))
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

#print axioms triplingGapTwoQuarterResetStep_coordinates
#print axioms triplingGapTwoQuarterResetStep_iterates
#print axioms triplingAgreement_of_evenSixGapS2QuarterResetCovered

end CollatzConjecture
