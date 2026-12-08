import Collatz.Ledger.TriplingEvenSixGapS2Reset
import Collatz.Ledger.TriplingContractingInterval

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1800000

private theorem evenSixGapShort_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (h : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem evenSixGapShort_oneOdd {z : ℕ} (hz : Odd z) :
    shortcutStep^[1] (9 * z + 2) = 9 * ((3 * z + 1) / 2) - 1 := by
  have h := Nat.odd_iff.mp hz
  have ho : Odd (9 * z + 2) := Nat.odd_iff.mpr (by omega)
  rw [iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  omega

private theorem evenSixGapShort_quarter {z : ℕ} (hz : z % 8 = 2) :
    shortcutStep^[3] (9 * z + 2) = 9 * ((3 * z + 2) / 8) - 1 := by
  let j := z / 8
  have he : z = 8 * j + 2 := by dsimp [j]; omega
  have hshape : 9 * z + 2 = 2 ^ 2 * (18 * j + 5) := by omega
  have ho : Odd (18 * j + 5) := ⟨9 * j + 2, by omega⟩
  rw [show (3 : ℕ) = 1 + 2 by decide, iterate_add_apply, hshape, shortcutFork_halvings,
    iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  omega

private theorem evenSixGapShort_fourteen {z : ℕ} (hz : z % 16 = 14) :
    shortcutStep^[4] (9 * z + 2) = 9 * ((z + 2) / 16) - 1 := by
  rw [show 9 * z + 2 = 2 ^ 4 * (9 * ((z + 2) / 16) - 1) by omega]
  exact shortcutFork_halvings _ _

private theorem evenSixGapShort_four {z : ℕ} (hz : z % 4 = 0) :
    shortcutStep^[2] (9 * z + 2) = 9 * (3 * z / 4) + 2 := by
  let j := z / 4
  have he : z = 4 * j := by dsimp [j]; omega
  have ho : Odd (18 * j + 1) := ⟨9 * j, by omega⟩
  rw [show (2 : ℕ) = 1 + 1 by decide, iterate_add_apply,
    show 9 * z + 2 = 2 ^ 1 * (18 * j + 1) by omega, shortcutFork_halvings, iterate_one,
    shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  omega

def triplingGapTwoUpperSixStep (z : ℕ) : ℕ := (3 * z - 2) / 16

/-- The longer shrinking word of the upper-only gap-two reset. -/
theorem triplingGapTwoUpperSixStep_coordinates {z : ℕ} (hz : z % 16 = 6) :
    shortcutStep^[4] (9 * z + 2) = 9 * triplingGapTwoUpperSixStep z + 2 ∧
      0 < triplingGapTwoUpperSixStep z ∧ 16 * (13 * triplingGapTwoUpperSixStep z + 2) =
        3 * (13 * z + 2) := by
  let j := z / 16
  have he : z = 16 * j + 6 := by dsimp [j]; omega
  have hf : triplingGapTwoUpperSixStep z = 3 * j + 1 := by
    unfold triplingGapTwoUpperSixStep
    omega
  have ho : Odd (18 * j + 7) := ⟨9 * j + 3, by omega⟩
  refine ⟨?_, by omega, by omega⟩
  rw [show (4 : ℕ) = 1 + 3 by decide, iterate_add_apply,
    show 9 * z + 2 = 2 ^ 3 * (18 * j + 7) by omega, shortcutFork_halvings, iterate_one,
    shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho), hf]
  omega

/-- Every positive upper gap-two label reaches a positive comparison arm.
While it has not reached one, its gap coordinate strictly shrinks. -/
theorem triplingGapTwoUpper_comparisonEntry {z : ℕ} (hz : 0 < z) :
    ∃ n c : ℕ, 0 < c ∧ c ≤ 2 * z ∧ shortcutStep^[n] (9 * z + 2) = 9 * c - 1 := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases zo : Odd z
    · exact ⟨1, (3 * z + 1) / 2, by omega, by omega, evenSixGapShort_oneOdd zo⟩
    have hz2 : z % 2 = 0 := by
      have hh := Nat.mod_lt z (by decide : 0 < 2)
      by_contra! he
      exact zo (Nat.odd_iff.mpr (by omega))
    by_cases h4 : z % 4 = 0
    · have hlt : 3 * z / 4 < z := by omega
      have hpos : 0 < 3 * z / 4 := by omega
      obtain ⟨n, c, hc, hsize, hreplay⟩ := ih (3 * z / 4) hlt hpos
      refine ⟨n + 2, c, hc, hsize.trans (by omega), ?_⟩
      rw [iterate_add_apply, evenSixGapShort_four h4, hreplay]
    by_cases h8 : z % 8 = 2
    · exact ⟨3, (3 * z + 2) / 8, by omega, by omega, evenSixGapShort_quarter h8⟩
    by_cases h16 : z % 16 = 14
    · exact ⟨4, (z + 2) / 16, by omega, by omega, evenSixGapShort_fourteen h16⟩
    · have h6 : z % 16 = 6 := by omega
      obtain ⟨hstep, hpos, hmetric⟩ := triplingGapTwoUpperSixStep_coordinates h6
      have hlt : triplingGapTwoUpperSixStep z < z := by omega
      obtain ⟨n, c, hc, hsize, hreplay⟩ := ih _ hlt hpos
      refine ⟨n + 4, c, hc, hsize.trans (by omega), ?_⟩
      rw [iterate_add_apply, hstep, hreplay]

/-- After the exact width-one exit, the resulting comparison base never
exceeds the starting gap coordinate. -/
theorem triplingGapTwoUpper_shortComparisonEntry {z : ℕ} (hz : z % 4 = 2) :
    ∃ n c : ℕ, 0 < c ∧ c ≤ z ∧ shortcutStep^[n] (9 * z + 2) = 9 * c - 1 := by
  by_cases h8 : z % 8 = 2
  · exact ⟨3, (3 * z + 2) / 8, by omega, by omega, evenSixGapShort_quarter h8⟩
  by_cases h16 : z % 16 = 14
  · exact ⟨4, (z + 2) / 16, by omega, by omega, evenSixGapShort_fourteen h16⟩
  · obtain ⟨hstep, hpos, hmetric⟩ := triplingGapTwoUpperSixStep_coordinates (show z % 16 = 6 by omega)
    obtain ⟨n, c, hc, hsize, hreplay⟩ := triplingGapTwoUpper_comparisonEntry hpos
    refine ⟨n + 4, c, hc, hsize.trans (by omega), ?_⟩
    rw [iterate_add_apply, hstep, hreplay]

/-- The exact signed coordinate certifies an arbitrary number of the longer
upper resets. Each replay multiplies the gap coordinate by at most 3/16. -/
theorem triplingGapTwoUpperSixStep_iterates {z n : ℕ} (hz : 0 < z) (hd : 16 ^ n ∣ 13 * z + 2) :
    let y := triplingGapTwoUpperSixStep^[n] z
    shortcutStep^[4 * n] (9 * z + 2) = 9 * y + 2 ∧ 0 < y ∧ 16 ^ n * y ≤ 3 ^ n * z := by
  induction n generalizing z with
  | zero => simp [hz]
  | succ n ih =>
    obtain ⟨a, ha⟩ := hd
    have hroot : 13 * z + 2 = 16 * (16 ^ n * a) := by rw [ha, pow_succ]; ring
    obtain ⟨hstep, hpos, hmetric⟩ := triplingGapTwoUpperSixStep_coordinates (show z % 16 = 6 by omega)
    let q := triplingGapTwoUpperSixStep z
    have hdiv : 16 ^ n ∣ 13 * q + 2 := by
      refine ⟨3 * a, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
      rw [show 16 * (13 * q + 2) = 3 * (13 * z + 2) from hmetric, hroot]
      ring
    obtain ⟨hr, hqpos, hsize⟩ := ih hpos hdiv
    have hbound : 16 * q ≤ 3 * z := by dsimp [q]; omega
    dsimp only
    rw [iterate_succ_apply (f := triplingGapTwoUpperSixStep)]
    refine ⟨?_, hqpos, ?_⟩
    · rw [show 4 * (n + 1) = 4 * n + 4 by ring, iterate_add_apply, hstep]
      exact hr
    · rw [pow_succ (16 : ℕ), pow_succ (3 : ℕ)]
      calc
        _ = 16 * (16 ^ n * triplingGapTwoUpperSixStep^[n] q) := by ring
        _ ≤ 16 * (3 ^ n * q) := Nat.mul_le_mul_left _ hsize
        _ = 3 ^ n * (16 * q) := by ring
        _ ≤ 3 ^ n * (3 * z) := Nat.mul_le_mul_left _ hbound
        _ = _ := by ring

private theorem evenSixGapShort_sixPrice {j l z w n B : ℕ} (hcone : j + l + 4 ≤ n)
    (hsize : 2 ^ (l + 2) * z ≤ 3 ^ (l + 5 + 2 * j) * w) (hbase : 44 * (8 ^ j * w) ≤ B)
    (hw : 0 < w) : 418 * 3 ^ n * z < 16 ^ n * B := by
  let D := 2 ^ (l + 2)
  have hthree : (3 : ℕ) ^ (j + l + 4) * 3 ^ (l + 5 + 2 * j) =
      3 ^ 9 * (27 ^ j * 9 ^ l) := by
    rw [← pow_add, show j + l + 4 + (l + 5 + 2 * j) = 9 + 3 * j + 2 * l by ring]
    norm_num [pow_add, pow_mul, mul_assoc]
  have htwo : (16 : ℕ) ^ (j + l + 4) * (D * 8 ^ j) =
      2 ^ 18 * (128 ^ j * 32 ^ l) := by
    dsimp [D]
    calc
      _ = 2 ^ (4 * (j + l + 4) + (l + 2 + 3 * j)) := by
        simp only [pow_add, pow_mul] <;> rfl
      _ = 2 ^ (18 + (7 * j + 5 * l)) := by congr 1; omega
      _ = _ := by simp only [pow_add, pow_mul] <;> rfl
  have hcoeff : 418 * 3 ^ 9 * (27 ^ j * 9 ^ l) < 44 * 2 ^ 18 * (128 ^ j * 32 ^ l) := by
    calc
      _ < (44 * 2 ^ 18) * (27 ^ j * 9 ^ l) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) j)
        (Nat.pow_le_pow_left (by decide) l))
  have hstart : 418 * 3 ^ (j + l + 4) * z < 16 ^ (j + l + 4) * B := by
    have he : D * (418 * 3 ^ (j + l + 4) * z) < D * (16 ^ (j + l + 4) * B) := by
      calc
        _ = (418 * 3 ^ (j + l + 4)) * (D * z) := by ring
        _ ≤ (418 * 3 ^ (j + l + 4)) * (3 ^ (l + 5 + 2 * j) * w) :=
          Nat.mul_le_mul_left _ hsize
        _ = (418 * (3 ^ (j + l + 4) * 3 ^ (l + 5 + 2 * j))) * w := by ring
        _ = (418 * 3 ^ 9 * (27 ^ j * 9 ^ l)) * w := by rw [hthree]; ring
        _ < (44 * 2 ^ 18 * (128 ^ j * 32 ^ l)) * w := Nat.mul_lt_mul_of_pos_right hcoeff hw
        _ = 44 * ((2 ^ 18 * (128 ^ j * 32 ^ l)) * w) := by ring
        _ = D * (16 ^ (j + l + 4) * (44 * (8 ^ j * w))) := by rw [← htwo]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbase)
    exact Nat.lt_of_mul_lt_mul_left he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcone
  rw [pow_add (3 : ℕ), pow_add (16 : ℕ)]
  calc
    _ = 3 ^ k * (418 * 3 ^ (j + l + 4) * z) := by ring
    _ < 3 ^ k * (16 ^ (j + l + 4) * B) := Nat.mul_lt_mul_of_pos_left hstart (by positivity)
    _ ≤ 16 ^ k * (16 ^ (j + l + 4) * B) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ring

def TriplingEvenSixGapS2SixCovered (t : ℕ) : Prop :=
  ∃ r j w l a n : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧ j + l + 4 ≤ n ∧
    16 ^ n ∣ 13 * triplingEvenSixGapS2ResetBase (3 ^ l * a) + 2

/-- An arbitrary run of the short-even reset yields an ordinary visitor
whose size fits the original allowance. -/
theorem triplingAgreement_of_evenSixGapS2SixCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapS2SixCovered t) (hbudget : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, n, rfl, hv, hw, hx, hl, ha, hcone, hd⟩ := h
  let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
  let y := triplingGapTwoUpperSixStep^[n] z
  obtain ⟨hlow, hupp, hz3, hsize, hbase⟩ := triplingEvenSixGapS2_outer hp hv hw hx hl ha
  change z % 3 = 2 at hz3
  obtain ⟨hiter, hy, hym⟩ := triplingGapTwoUpperSixStep_iterates (show 0 < z by omega) hd
  change 0 < y at hy
  have hweight := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hprice := evenSixGapShort_sixPrice hcone hsize (hbase.trans (hbudget.trans hweight)) hw.pos
  have hsmall : 418 * y < W b := by
    have he : 16 ^ n * (418 * y) < 16 ^ n * W b := by
      calc
        _ = 418 * (16 ^ n * y) := by ring
        _ ≤ 418 * (3 ^ n * z) := Nat.mul_le_mul_left _ hym
        _ < _ := by simpa only [mul_assoc] using hprice
    exact Nat.lt_of_mul_lt_mul_left he
  have hvisit : 38 * (9 * y + 2) < W b :=
    (show 38 * (9 * y + 2) ≤ 418 * y by omega).trans_lt hsmall
  have hwalk : 38 * w < W b := by
    have hsmall' : 38 * w < 44 * (8 ^ j * w) :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 44) hw.pos).trans_le
        (Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (by positivity)))
    exact hsmall'.trans_le (hbase.trans (hbudget.trans hweight))
  have hleft := hlow.trans (TriplingInitialInterval38.initial_interval hp hW hbelow hw.pos hwalk)
  have hright := hupp.trans ((evenSixGapShort_label hp hiter).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow (by positivity) hvisit))
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

private theorem evenSixGapShort_contractReplay {c k : ℕ} (hc : 0 < c)
    (hdiv : 8 ^ k ∣ 5 * c - 1) :
    shortcutStep^[3 * k] (9 * c - 1) = 9 * triplingContractingStep^[k] c - 1 := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, ha⟩ := hdiv
    have he : 5 * c - 1 = 8 * (8 ^ k * a) := by rw [ha, pow_succ]; ring
    have hmod : c % 8 = 5 := by omega
    obtain ⟨hp, _, hmetric⟩ := triplingContractingStep_metric hmod
    have hdiv' : 8 ^ k ∣ 5 * triplingContractingStep c - 1 := by
      refine ⟨3 * a, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      rw [hmetric, he]
      ring
    have hstep : shortcutStep^[3] (9 * c - 1) = 9 * triplingContractingStep c - 1 := by
      rw [show 9 * c - 1 = 44 + 2 ^ 3 * (9 * (c / 8)) by omega, shortcutIterate_add_pow,
        show shortcutStep^[3] 44 = 17 by decide, show shortcutSlope 3 44 = 3 by decide]
      unfold triplingContractingStep
      omega
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, iterate_add_apply, hstep,
      ih hp hdiv', iterate_succ_apply]

private theorem evenSixGapShort_contractPrice {j l z w k B : ℕ} (hcone : j + l + 8 ≤ k)
    (hsize : 2 ^ (l + 2) * z ≤ 3 ^ (l + 5 + 2 * j) * w) (hbase : 44 * (8 ^ j * w) ≤ B) :
    152 * z ≤ 2 ^ k * B := by
  let D := 2 ^ (l + 2)
  have hthree : (3 : ℕ) ^ (l + 5 + 2 * j) = 243 * (9 ^ j * 3 ^ l) := by
    rw [show l + 5 + 2 * j = 5 + 2 * j + l by ring]
    norm_num [pow_add, pow_mul, mul_assoc]
  have htwo : (2 : ℕ) ^ (j + l + 8) * (D * 8 ^ j) = 1024 * (16 ^ j * 4 ^ l) := by
    dsimp [D]
    calc
      _ = 2 ^ ((j + l + 8) + (l + 2 + 3 * j)) := by
        simp only [pow_add, pow_mul] <;> rfl
      _ = 2 ^ (10 + (4 * j + 2 * l)) := by congr 1; omega
      _ = _ := by simp only [pow_add, pow_mul] <;> rfl
  have hcoeff : 152 * 243 * (9 ^ j * 3 ^ l) ≤ 44 * 1024 * (16 ^ j * 4 ^ l) :=
    Nat.mul_le_mul (by decide) (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) j)
      (Nat.pow_le_pow_left (by decide) l))
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hcone
  refine Nat.le_of_mul_le_mul_left (c := D) ?_ (by dsimp [D]; positivity)
  calc
    _ = 152 * (D * z) := by ring
    _ ≤ 152 * (3 ^ (l + 5 + 2 * j) * w) := Nat.mul_le_mul_left _ hsize
    _ = (152 * 243 * (9 ^ j * 3 ^ l)) * w := by rw [hthree]; ring
    _ ≤ (44 * 1024 * (16 ^ j * 4 ^ l)) * w := Nat.mul_le_mul_right _ hcoeff
    _ = 44 * ((1024 * (16 ^ j * 4 ^ l)) * w) := by ring
    _ = D * (2 ^ (j + l + 8) * (44 * (8 ^ j * w))) := by rw [← htwo]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hpow hbase)

def TriplingEvenSixGapS2ShortContractCovered (t : ℕ) : Prop :=
  ∃ r j w l a n c k : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧
    let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
    z % 4 = 2 ∧ 0 < c ∧ c ≤ z ∧ shortcutStep^[n] (9 * z + 2) = 9 * c - 1 ∧
      j + l + 8 ≤ k ∧ 8 ^ k ∣ 5 * c - 1

/-- The comparison entry after a short even gap has an ordinary visitor
whenever its actual contracting prefix pays the original allowance. -/
theorem triplingAgreement_of_evenSixGapS2ShortContractCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapS2ShortContractCovered t) (hbudget : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, n, c, k, rfl, hv, hw, hx, hl, ha, _, hc, hle, hstep, hcone, hdiv⟩ := h
  let y := triplingContractingStep^[k] c
  obtain ⟨hlow, hupp, _, hsize, hbase⟩ := triplingEvenSixGapS2_outer hp hv hw hx hl ha
  have hweight := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hprice := evenSixGapShort_contractPrice hcone hsize (hbase.trans (hbudget.trans hweight))
  have hsmall := (Nat.mul_le_mul_left 152 hle).trans hprice
  have hscaled : 152 * 3 ^ k * c ≤ 8 ^ k * W b := by
    calc
      _ = 3 ^ k * (152 * c) := by ring
      _ ≤ 3 ^ k * (2 ^ k * W b) := Nat.mul_le_mul_left _ hsmall
      _ = (3 ^ k * 2 ^ k) * W b := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
  have hy : 0 < y := (triplingContractingStep_iterateMetric hc hdiv).1
  have hvisit : 38 * (4 * y - 1) < W b :=
    triplingContractingInterval_price_of_scaled (by decide : 0 < 38) hc hdiv hscaled
  have hresult := TriplingInitialInterval38.initial_interval hp hW hbelow
    (show 0 < 4 * y - 1 by omega) hvisit
  have hwalk : 38 * w < W b := by
    have hs : 38 * w < 44 * (8 ^ j * w) :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 44) hw.pos).trans_le
        (Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (by positivity)))
    exact hs.trans_le (hbase.trans (hbudget.trans hweight))
  have hleft := hlow.trans (TriplingInitialInterval38.initial_interval hp hW hbelow hw.pos hwalk)
  have hright := hupp.trans ((evenSixGapShort_label hp hstep).trans
    ((evenSixGapShort_label hp (evenSixGapShort_contractReplay hc hdiv)).trans
      ((evenSixGapShort_label hp (adaptive_odd_shift 2 y hy)).symm.trans hresult)))
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

#print axioms triplingGapTwoUpper_comparisonEntry
#print axioms triplingGapTwoUpper_shortComparisonEntry
#print axioms triplingGapTwoUpperSixStep_iterates
#print axioms triplingAgreement_of_evenSixGapS2SixCovered
#print axioms triplingAgreement_of_evenSixGapS2ShortContractCovered

end CollatzConjecture
