import Collatz.Ledger.TriplingDepthThreeAdjacent
import Collatz.Ledger.TriplingPositiveClockOffset

namespace CollatzConjecture

open Function

/-- An affine reference retains its binary and ternary scales and a
certified ordinary path from its integer seed to one. -/
structure TriplingPositiveAffineReference where
  seed : ℕ
  twos : ℕ
  threes : ℕ
  trace : TriplingPositiveOneAnchor seed

namespace TriplingPositiveAffineReference

def value (r : TriplingPositiveAffineReference) (w : ℕ) : ℕ :=
  r.seed + 2 ^ r.twos * (3 ^ r.threes * w)

def Ready (r : TriplingPositiveAffineReference) (e : ℕ) : Prop :=
  r.trace.clock ≤ e + r.twos ∧
    3 ≤ (e + r.twos - r.trace.clock) / 2 + (r.threes + r.trace.odds)

def phaseIndex (r : TriplingPositiveAffineReference) (e : ℕ) : ℕ :=
  e + r.twos - r.trace.clock + 2 * (r.threes + r.trace.odds) - 2

private theorem ready_mono {r : TriplingPositiveAffineReference} {G e : ℕ}
    (hG : r.Ready G) (he : G ≤ e) : r.Ready e := by
  unfold Ready at hG ⊢
  omega

private theorem phaseIndex_min {r : TriplingPositiveAffineReference} {e : ℕ}
    (h : r.Ready e) : 4 ≤ r.phaseIndex e := by
  unfold Ready at h
  unfold phaseIndex
  omega

private theorem phaseIndex_add_two {r : TriplingPositiveAffineReference} {e : ℕ}
    (h : r.Ready e) : r.phaseIndex (e + 2) = r.phaseIndex e + 2 := by
  have hm := phaseIndex_min h
  unfold Ready at h
  unfold phaseIndex at hm ⊢
  omega

end TriplingPositiveAffineReference

private theorem positiveReferenceIterateLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a z clock : ℕ} (h : shortcutStep^[clock] a = z) : P a ↔ P z := by
  subst z
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem positiveReference_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a : TriplingPositiveAffineReference) {w e t : ℕ} (hw : w = 2 ^ e * t) (ht : Odd t)
    (hready : a.Ready e) :
    P (a.value w) ↔ P (triplingMixedPhaseLabel t (a.phaseIndex e / 2) (a.phaseIndex e % 2)) := by
  let bits := e + a.twos - a.trace.clock
  let excess := a.threes + a.trace.odds
  let i := bits / 2 + excess - 1
  have hbits : e + a.twos = a.trace.clock + bits := by
    have hclock := hready.1
    dsimp only [bits]
    omega
  have hscale : 2 ^ a.twos * (3 ^ a.threes * (2 ^ e * t)) =
      2 ^ a.trace.clock * (2 ^ bits * (3 ^ a.threes * t)) := by
    calc
      _ = 2 ^ (e + a.twos) * (3 ^ a.threes * t) := by rw [pow_add]; ring
      _ = _ := by rw [hbits, pow_add]; ring
  have hland : shortcutStep^[a.trace.clock] (a.value w) = 1 + 2 ^ bits * (3 ^ excess * t) := by
    rw [TriplingPositiveAffineReference.value, hw, hscale, shortcutIterate_add_pow,
      a.trace.destination, a.trace.slope]
    dsimp only [excess]
    rw [pow_add]
    ring
  have hi : bits / 2 + excess = i + 1 := by
    have h := hready.2
    dsimp [bits, excess, i] at *
    omega
  have hindex : a.phaseIndex e = 2 * i + bits % 2 := by
    unfold TriplingPositiveAffineReference.phaseIndex
    dsimp [bits, excess] at hi ⊢
    omega
  rw [hindex, show (2 * i + bits % 2) / 2 = i by omega,
      show (2 * i + bits % 2) % 2 = bits % 2 by omega]
  exact (positiveReferenceIterateLabel hp hland).trans (triplingRationalBridgePhase hp ht hi)

/-- The last edge of the interval of positive phases between the two references. -/
def triplingPositiveReferenceLastEdge (a z : TriplingPositiveAffineReference) (e : ℕ) : ℕ :=
  max (a.phaseIndex e) (z.phaseIndex e) - 1

/-- Independent affine scales and clocks can meet for free at the same
index. Otherwise the strict price at the last edge funds the entire interval. -/
theorem triplingPositive_alignReferencesWithCap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    (a z : TriplingPositiveAffineReference) {b w e t : ℕ} (hw : w = 2 ^ e * t) (ht : Odd t)
    (ha : a.Ready e) (hz : z.Ready e)
    (hprice : a.phaseIndex e = z.phaseIndex e ∨
      1048576 * triplingPositiveSmallPhaseBase t (triplingPositiveReferenceLastEdge a z e) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (a.value w) ↔ P (z.value w) := by
  have hl := positiveReference_label hp a hw ht ha
  have hr := positiveReference_label hp z hw ht hz
  by_cases he : a.phaseIndex e = z.phaseIndex e
  · rw [he] at hl
    exact hl.trans hr.symm
  · have hcost := hprice.resolve_left he
    rcases lt_or_gt_of_ne he with h | h
    · have hc := triplingPositive_smallPhaseCapWindow hp hcap ht
        (TriplingPositiveAffineReference.phaseIndex_min ha) h
        (by simpa only [triplingPositiveReferenceLastEdge, max_eq_right h.le] using hcost) hbelow
      exact hl.trans (hc.trans hr.symm)
    · have hc := triplingPositive_smallPhaseCapWindow hp hcap ht
        (TriplingPositiveAffineReference.phaseIndex_min hz) h
        (by simpa only [triplingPositiveReferenceLastEdge, max_eq_left h.le] using hcost) hbelow
      exact hl.trans (hc.symm.trans hr.symm)

/-- The full-cap coefficient per odd cofactor at the last paid edge. -/
def triplingPositiveReferenceCoefficient (a z : TriplingPositiveAffineReference) (e : ℕ) : ℕ :=
  1048576 * triplingPositiveSmallPhaseBase 1 (triplingPositiveReferenceLastEdge a z e)

private theorem positiveReference_base_add_two (t k : ℕ) (hk : 2 ≤ k) :
    triplingPositiveSmallPhaseBase t (k + 2) ≤ 3 * triplingPositiveSmallPhaseBase t k := by
  unfold triplingPositiveSmallPhaseBase
  rw [show (k + 2) % 2 = k % 2 by omega,
    show (k + 2) / 2 - 1 = (k / 2 - 1) + 1 by omega, pow_succ]
  let factor := if k % 2 = 0 then 12 else 24
  change 1 + factor * (3 ^ (k / 2 - 1) * 3 * t) ≤ 3 * (1 + factor * (3 ^ (k / 2 - 1) * t))
  rw [show factor * (3 ^ (k / 2 - 1) * 3 * t) = 3 * (factor * (3 ^ (k / 2 - 1) * t)) by ring]
  omega

private theorem positiveReference_coefficient_add_two {a z : TriplingPositiveAffineReference} {e : ℕ}
    (ha : a.Ready e) (hz : z.Ready e) :
    triplingPositiveReferenceCoefficient a z (e + 2) ≤ 3 * triplingPositiveReferenceCoefficient a z e := by
  have hphaseA := TriplingPositiveAffineReference.phaseIndex_add_two ha
  have hphaseZ := TriplingPositiveAffineReference.phaseIndex_add_two hz
  have hmin := TriplingPositiveAffineReference.phaseIndex_min ha
  have hlast : 2 ≤ triplingPositiveReferenceLastEdge a z e := by
    have := le_max_left (a.phaseIndex e) (z.phaseIndex e)
    unfold triplingPositiveReferenceLastEdge
    omega
  have hj : triplingPositiveReferenceLastEdge a z (e + 2) = triplingPositiveReferenceLastEdge a z e + 2 := by
    unfold triplingPositiveReferenceLastEdge
    rw [hphaseA, hphaseZ]
    by_cases h : a.phaseIndex e ≤ z.phaseIndex e
    · rw [max_eq_right h, max_eq_right (Nat.add_le_add_right h 2)]
      omega
    · have h' : z.phaseIndex e ≤ a.phaseIndex e := by omega
      rw [max_eq_left h', max_eq_left (Nat.add_le_add_right h' 2)]
      omega
  unfold triplingPositiveReferenceCoefficient
  rw [hj, show (3 : ℕ) * (1048576 * triplingPositiveSmallPhaseBase 1
      (triplingPositiveReferenceLastEdge a z e)) = 1048576 * (3 * triplingPositiveSmallPhaseBase 1
      (triplingPositiveReferenceLastEdge a z e)) by ring]
  exact Nat.mul_le_mul_left _ (positiveReference_base_add_two _ _ hlast)

private theorem positiveReference_base_le_coefficient (k : ℕ) {t : ℕ} (ht : 0 < t) :
    triplingPositiveSmallPhaseBase t k ≤ triplingPositiveSmallPhaseBase 1 k * t := by
  unfold triplingPositiveSmallPhaseBase
  rw [mul_one, add_mul, one_mul, mul_assoc]
  exact Nat.add_le_add ht le_rfl

/-- Two exact coefficient tests at consecutive precisions imply the whole
high-precision tail. A two-bit increase costs at most a factor of three
and multiplies the available cofactor budget by four. -/
theorem triplingPositive_alignReferencesAbove {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    (a z : TriplingPositiveAffineReference) {b w G numerator denominator : ℕ}
    (ha : a.Ready G) (hz : z.Ready G)
    (hcost₀ : denominator * triplingPositiveReferenceCoefficient a z G < numerator * 2 ^ G)
    (hcost₁ : denominator * triplingPositiveReferenceCoefficient a z (G + 1) < numerator * 2 ^ (G + 1))
    (hw : 0 < w) (hg : 2 ^ G ∣ w) (hprice : numerator * w ≤ denominator * W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (a.value w) ↔ P (z.value w) := by
  obtain ⟨e, t, heq, ht⟩ := adaptive_exists_odd_part w hw
  have he : G ≤ e := le_of_not_gt fun hs => adaptive_not_dvd_of_short hs ht (heq ▸ hg)
  have hcost (n : ℕ) : denominator * triplingPositiveReferenceCoefficient a z (G + n) <
      numerator * 2 ^ (G + n) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa only [add_zero] using hcost₀
    | one => exact hcost₁
    | more n ih _ =>
      have hn : G ≤ G + n := Nat.le_add_right _ _
      have hstep := positiveReference_coefficient_add_two
        (TriplingPositiveAffineReference.ready_mono ha hn) (TriplingPositiveAffineReference.ready_mono hz hn)
      rw [show G + (n + 2) = G + n + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
      calc
        _ ≤ denominator * (3 * triplingPositiveReferenceCoefficient a z (G + n)) :=
          Nat.mul_le_mul_left _ hstep
        _ = 3 * (denominator * triplingPositiveReferenceCoefficient a z (G + n)) := by ring
        _ < 3 * (numerator * 2 ^ (G + n)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ numerator * (2 ^ (G + n) * 4) := by
          rw [show numerator * (2 ^ (G + n) * 4) = 4 * (numerator * 2 ^ (G + n)) by ring]
          exact Nat.mul_le_mul_right _ (by decide)
  have hrate : denominator * triplingPositiveReferenceCoefficient a z e < numerator * 2 ^ e := by
    rw [← Nat.add_sub_of_le he]
    exact hcost (e - G)
  let edge := triplingPositiveReferenceLastEdge a z e
  have hstrict : denominator * (1048576 * triplingPositiveSmallPhaseBase t edge) < denominator * W b := by
    calc
      _ ≤ denominator * (1048576 * (triplingPositiveSmallPhaseBase 1 edge * t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (positiveReference_base_le_coefficient _ ht.pos))
      _ = (denominator * triplingPositiveReferenceCoefficient a z e) * t := by
        unfold triplingPositiveReferenceCoefficient
        change denominator * (1048576 * (triplingPositiveSmallPhaseBase 1 edge * t)) =
          (denominator * (1048576 * triplingPositiveSmallPhaseBase 1 edge)) * t
        ring
      _ < (numerator * 2 ^ e) * t := Nat.mul_lt_mul_of_pos_right hrate ht.pos
      _ = numerator * w := by rw [heq, mul_assoc]
      _ ≤ _ := hprice
  exact triplingPositive_alignReferencesWithCap hp hcap a z heq ht
    (TriplingPositiveAffineReference.ready_mono ha he) (TriplingPositiveAffineReference.ready_mono hz he)
    (Or.inr (Nat.lt_of_mul_lt_mul_left hstrict)) hbelow

private def positiveReferenceFour : TriplingPositiveAffineReference :=
  ⟨4, 1, 0, ⟨2, 0, by decide, by decide⟩⟩

private def positiveReferenceSeven : TriplingPositiveAffineReference :=
  ⟨7, 1, 0, ⟨11, 5, by decide, by decide⟩⟩

private def positiveReferenceSevenTimesNine : TriplingPositiveAffineReference :=
  ⟨7, 1, 2, ⟨11, 5, by decide, by decide⟩⟩

private def positiveReferenceFiveTimesNine : TriplingPositiveAffineReference :=
  ⟨5, 1, 2, ⟨4, 1, by decide, by decide⟩⟩

/-- The high-precision normalized clock-83 lane. -/
theorem triplingLateClock83_positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (hbits : 2 ^ 10 ∣ w) (hprice : 2 ^ 21 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 4) ↔ P (18 * w + 7) := by
  have h := triplingPositive_alignReferencesAbove hp hcap positiveReferenceFour positiveReferenceSevenTimesNine
    (G := 10) (numerator := 2 ^ 21) (denominator := 1)
    (by unfold TriplingPositiveAffineReference.Ready; decide)
    (by unfold TriplingPositiveAffineReference.Ready; decide) (by decide) (by decide)
    hw hbits (by simpa only [one_mul] using hprice) hbelow
  simpa [TriplingPositiveAffineReference.value, positiveReferenceFour, positiveReferenceSevenTimesNine,
    Nat.add_comm, ← mul_assoc] using h

/-- The same alignment covers the high-precision normalized clock-82 lane. -/
theorem triplingLateClock82_positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (hbits : 2 ^ 10 ∣ w) (hprice : 2 ^ 20 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 7) ↔ P (18 * w + 5) := by
  have h := triplingPositive_alignReferencesAbove hp hcap positiveReferenceSeven positiveReferenceFiveTimesNine
    (G := 10) (numerator := 2 ^ 20) (denominator := 1)
    (by unfold TriplingPositiveAffineReference.Ready; decide)
    (by unfold TriplingPositiveAffineReference.Ready; decide) (by decide) (by decide)
    hw hbits (by simpa only [one_mul] using hprice) hbelow
  simpa [TriplingPositiveAffineReference.value, positiveReferenceSeven, positiveReferenceFiveTimesNine,
    Nat.add_comm, ← mul_assoc] using h

#print axioms triplingPositive_alignReferencesWithCap
#print axioms triplingPositive_alignReferencesAbove
#print axioms triplingLateClock83_positiveTail
#print axioms triplingLateClock82_positiveTail

end CollatzConjecture
