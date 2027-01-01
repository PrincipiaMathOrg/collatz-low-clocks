import Collatz.Community.Ledger.ThreeBatchSeedRank
import Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods
import Collatz.Community.Ledger.Row314CostlyTerminalLift

namespace CollatzConjecture.Row314ShieldLapPaid

open Row314CommonRank (parent Paid)
open Row314SeedLapDescent (buyer helper)
open Row314PositiveSeedNeighborhoods (Ready OnCycle)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314TwoFamilyIndependentPointed (fee)
open Row314BatchPointed (Discounted)
open Row314FootRank (low factor idx)
open Row314OwnOneFullGradeTable (grade)
open private loop_of_cycle from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods

noncomputable local instance : DecidablePred Discounted :=
  fun c => Classical.propDecidable (Discounted c)
noncomputable local instance : DecidablePred Shield :=
  fun c => Classical.propDecidable (Shield c)

/-- The fee at an even (own height-one) parent: `low = 2^30` inside Shield,
otherwise the grade factor.  This is mali's price formula (n-905b2aa5fc §1),
read off `Row314TwoFamilyPrice.price` / `Row314FlexiblePrice.price`. -/
theorem fee_even {h : ℕ} (even : h % 2 = 0) :
    fee (parent h) = if Shield (parent h) then low else factor (grade (idx (parent h))) := by
  classical
  have one : parent h % 576 = 82 := by unfold parent; omega
  have off : parent h % 4608 ≠ 946 := by unfold parent; omega
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade off]
  by_cases hit : Shield (parent h)
  · rw [Row314FlexiblePrice.at_low grade one hit, if_pos hit]
  · rw [Row314FlexiblePrice.at_grade grade one hit, if_neg hit]

/-- `own_one_price`: the exact Batch-rank weight of an even parent.
Discounted parents cost themselves; otherwise `K` times the fee above.
Here `W = ThreeBatchSeedRank.W`, `K = Row314CostedPointed.K`,
`low = 2^30`, `factor g = 2^(96+32*min 15 g)`. -/
theorem own_one_price {h : ℕ} (even : h % 2 = 0) :
    ThreeBatchSeedRank.W (parent h) =
      if Discounted (parent h) then parent h
      else Row314CostedPointed.K *
        ((if Shield (parent h) then low else factor (grade (idx (parent h)))) * parent h) := by
  classical
  by_cases disc : Discounted (parent h)
  · rw [if_pos disc]
    exact Row314CostlyTerminalLift.at_discount disc
  · rw [if_neg disc]
    have retained := Row314CostlyTerminalLift.at_retained (L := ThreeRow224Closed.scale)
      (fee := fee) (C := Row314TariffBottom.ceiling Row314FootRank.high)
      (K := Row314CostedPointed.K) disc
    rw [show ThreeBatchSeedRank.W (parent h) =
        Row314OwnTwoLift.subsetWeight Discounted ThreeRow224Closed.scale fee
          (Row314TariffBottom.ceiling Row314FootRank.high) Row314CostedPointed.K
          (parent h) from rfl, retained]
    have live : ThreeRow224Price.Live (parent h) :=
      Row314OwnOneTwinVariableClock.own1_live even
    rw [ThreeRow314Price.at_open314 live (by unfold parent; omega), fee_even even]

/-- A Shield (or Discounted) even helper costs at most `K * 2^30 * c`. -/
theorem weight_le_of_shield {h : ℕ} (even : h % 2 = 0)
    (hit : Shield (parent h) ∨ Discounted (parent h)) :
    ThreeBatchSeedRank.W (parent h) ≤ Row314CostedPointed.K * low * parent h := by
  classical
  rw [own_one_price even]
  by_cases disc : Discounted (parent h)
  · rw [if_pos disc]
    have kpos : 0 < Row314CostedPointed.K := by
      unfold Row314CostedPointed.K; omega
    have lpos : 0 < low := by unfold low; positivity
    calc parent h = 1 * parent h := (one_mul _).symm
      _ ≤ Row314CostedPointed.K * low * parent h :=
        Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp kpos) (Nat.pos_iff_ne_zero.mp lpos)))
  · rw [if_neg disc]
    rcases hit with shield | disc'
    · rw [if_pos shield]; exact le_of_eq (by ring)
    · exact absurd disc' disc

/-- A non-Discounted even buyer costs at least `K * 2^30 * B`:
the fee is `low` in Shield and at least `low` at every grade. -/
theorem weight_ge_of_not_discounted {h : ℕ} (even : h % 2 = 0)
    (nd : ¬ Discounted (parent h)) :
    Row314CostedPointed.K * low * parent h ≤ ThreeBatchSeedRank.W (parent h) := by
  classical
  rw [own_one_price even, if_neg nd]
  have fee_ge : low ≤ (if Shield (parent h) then low
      else factor (grade (idx (parent h)))) := by
    by_cases hit : Shield (parent h)
    · rw [if_pos hit]
    · rw [if_neg hit]
      unfold low factor
      apply Nat.pow_le_pow_right (by decide)
      omega
  calc Row314CostedPointed.K * low * parent h
      = Row314CostedPointed.K * (low * parent h) := by ring
    _ ≤ Row314CostedPointed.K *
        ((if Shield (parent h) then low else factor (grade (idx (parent h)))) * parent h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ fee_ge)

/-- `shield_lap_paid` (mali n-18e19cd098 §4): one seed lap (`r = 1`)
already pays at the Batch rank when the helper parent is in Shield
(or Discounted) and the buyer parent is not Discounted.  Contrast
`Row314PositiveSeedNeighborhoods.punctured`, which needs `r = 1947`
laps to beat the worst-case fee ratio without the Shield hypothesis. -/
theorem shield_lap_paid {a j t : ℕ} (even : a % 2 = 0) (hj : 3 ≤ j)
    (ready : Ready a j) (ht : 0 < t)
    (hc : Shield (parent (helper a j 1 t)) ∨ Discounted (parent (helper a j 1 t)))
    (nd : ¬ Discounted (parent (buyer a j 1 t))) :
    Paid ThreeBatchSeedRank.W (buyer a j 1 t) := by
  have pow_even : 2 ^ j % 2 = 0 := by
    obtain ⟨m, hm⟩ : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    omega
  have helper_even : helper a j 1 t % 2 = 0 := by
    unfold helper
    have : (2 ^ j * (3 ^ 1 * t)) % 2 = 0 := by
      rw [Nat.mul_mod, pow_even]; simp
    omega
  have buyer_even : buyer a j 1 t % 2 = 0 := by
    unfold buyer
    have pow2 : 2 ^ (j + 2 * 1) % 2 = 0 := by
      obtain ⟨m, hm⟩ : 2 ∣ 2 ^ (j + 2 * 1) := dvd_pow_self 2 (by omega)
      omega
    have : (2 ^ (j + 2 * 1) * t) % 2 = 0 := by
      rw [Nat.mul_mod, pow2]; simp
    omega
  apply Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2)
  have smaller := Row314SeedLapDescent.smaller a j 1 t (by decide) ht
  have kpos : 0 < Row314CostedPointed.K * low := by
    unfold Row314CostedPointed.K low; positivity
  calc ThreeBatchSeedRank.W (parent (helper a j 1 t))
      ≤ Row314CostedPointed.K * low * parent (helper a j 1 t) :=
        weight_le_of_shield helper_even hc
    _ < Row314CostedPointed.K * low * parent (buyer a j 1 t) :=
        Nat.mul_lt_mul_of_pos_left smaller kpos
    _ ≤ ThreeBatchSeedRank.W (parent (buyer a j 1 t)) :=
        weight_ge_of_not_discounted buyer_even nd

set_option maxRecDepth 100000 in
/-- The `a = 6050` seed is Ready at clock 66: both arms are at 2. -/
theorem ready_6050 : Ready 6050 66 := by decide +kernel

/-- Mali's `a = 6050` instance (n-18e19cd098 §4, Family B): for every
`j ≥ 66` in the Ready range used there (`j = 66` here) and every `t ≥ 1`,
the one-lap buyer `6050 + 2^(j+2) * t` is Paid at the Batch rank,
provided the helper parent is in Shield (mali's class
`b ≡ 1742482 mod 2^24 * 9`, i.e. `h ≡ 6050 mod 2^19`, for large `b`)
and the buyer parent is not Discounted.  The Shield membership of the
helper class itself is the remaining certificate; it is a hypothesis
here, not proved. -/
theorem shield_lap_paid_6050 {t : ℕ} (ht : 0 < t)
    (hc : Shield (parent (helper 6050 66 1 t)) ∨
      Discounted (parent (helper 6050 66 1 t)))
    (nd : ¬ Discounted (parent (buyer 6050 66 1 t))) :
    Paid ThreeBatchSeedRank.W (buyer 6050 66 1 t) :=
  shield_lap_paid (by decide) (by decide) ready_6050 ht hc nd

#print axioms fee_even
#print axioms own_one_price
#print axioms weight_le_of_shield
#print axioms weight_ge_of_not_discounted
#print axioms shield_lap_paid
#print axioms ready_6050
#print axioms shield_lap_paid_6050

end CollatzConjecture.Row314ShieldLapPaid
