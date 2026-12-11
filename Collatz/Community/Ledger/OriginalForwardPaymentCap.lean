import Collatz.Community.Ledger.RowZeroResidualShare
import Collatz.Community.Ledger.TiedInheritedLiveness
import Collatz.Community.Ledger.TowerJumpIsCollatz

/-! A whole-band cap for forward payments at the original tariff. The upper
forward clock may be extended by nineteen steps. For large bands, the same
cap also allows any upper inverse receipt through clock 43. -/
namespace CollatzConjecture.OriginalForwardPaymentCap

open Function Finset
open RegistryParentCover RegistryRowZeroWordCount FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource upper_floor)
open OriginalSinglePairReduction (upper)
open TriplingOneFamilySparseRequests (drops)
open TowerJumpIsCollatz (ss_even ss_odd)
open Classical

private theorem step_halving (x : ℕ) : x ≤ 2 * shortcutStep x := by
  by_cases even : x%2=0
  · rw [ss_even _ even]
    omega
  · rw [ss_odd _ (by omega)]
    omega

private theorem clock_halving (j x : ℕ) : x ≤ 2^j * shortcutStep^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      x ≤ 2^j * shortcutStep^[j] x := ih
      _ ≤ 2^j * (2 * shortcutStep (shortcutStep^[j] x)) :=
        Nat.mul_le_mul_left _ (step_halving _)
      _ = 2^(j+1) * shortcutStep^[j+1] x := by
        rw [pow_succ, Nat.mul_assoc, iterate_succ_apply']

/-- A live row-zero upper source cannot cross the price floor at or before
its original parent horizon plus nineteen further ordinary clocks. -/
theorem extended_upper_miss {B j : ℕ} (row : RowZero B)
    (clock : j ≤ B.log2+20) : B < 196609 * shortcutStep^[j] (upper B) := by
  obtain ⟨large,profile,pos,alive⟩ := row
  have live : drops (rowSource B) (rowSource B).size (rowSource B) = false := by
    change drops (4*B-1) (4*B-1).size (4*B-1) = false
    rw [RegistryCensusBelowTwenty.size_eq_log2_succ pos]
    exact (live_iff_drops pos).mp ⟨pos,alive⟩
  let i := min j (B.log2+1)
  have ilim : i ≤ B.log2+1 := min_le_right ..
  have gap : j-i ≤ 19 := by dsimp [i]; omega
  have floor := upper_floor large profile live ilim
  have iter := clock_halving (j-i) (shortcutStep^[i] (upper B))
  rw [← iterate_add_apply, show j-i+i=j by omega] at iter
  have power := Nat.pow_le_pow_right (n:=2) (by decide) gap
  have bound := floor.trans (iter.trans (Nat.mul_le_mul_right _ power))
  change 4*B-1 ≤ 2^19 * shortcutStep^[j] (upper B) at bound
  norm_num at bound
  by_contra! cost
  omega

def Forward (B : ℕ) : Prop :=
  ∃ j ≤ B.log2+20, 196609 * shortcutStep^[j] (upper B) ≤ B

def ShortInverse (B : ℕ) : Prop :=
  ∃ j ≤ 43, ∃ y, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[j] y=upper B

/-- The finite cardinal inequality charges unique parents in the literal
sparse band. A proof of rejection on row zero suffices. -/
private theorem cap_of_row {L : ℕ} (Pay : ℕ → Prop)
    (miss : ∀ B ∈ rowZeroBand L, ¬ Pay B) :
    131247233*((actual L).filter Pay).card ≤ 130247233*(actual L).card := by
  have subset : rowZeroBand L ⊆ (actual L).filter (fun B => ¬ Pay B) := by
    intro B mem
    obtain ⟨inBand, large, profile, pos, alive⟩ := mem_filter.mp mem
    have source := (live_iff_drops pos).mp ⟨pos,alive⟩
    rw [← RegistryCensusBelowTwenty.size_eq_log2_succ pos] at source
    have sparse : TriplingMersenneSupport.S B := TiedInheritedLiveness.sparse_of_live_zero profile large source
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨inBand,sparse⟩,miss B mem⟩
  have card := card_le_card subset
  have split := Finset.card_filter_add_card_filter_not (s := actual L) Pay
  have ratio := RegistryOriginalComparison.unconditional L
  omega

/-- A constant fraction of the original sparse parents misses upper forward
payment in every band, even with nineteen more clocks than `forwardCheck`. -/
theorem forward_cap (L : ℕ) :
    131247233*((actual L).filter Forward).card ≤ 130247233*(actual L).card := by
  apply cap_of_row (L := L) Forward
  intro B mem hit
  obtain ⟨j,clock,fee⟩ := hit
  exact (not_le_of_gt (extended_upper_miss (mem_filter.mp mem).2 clock)) fee

def Combined (B : ℕ) : Prop := Forward B ∨ ShortInverse B

/-- The same bound holds for payment that combines the extended forward test
with every short upper inverse route. The share is about 0.76 percent. -/
theorem forward_or_short_inverse_cap {L : ℕ} (large : 35 ≤ L) :
    131247233*((actual L).filter Combined).card ≤
      130247233*(actual L).card := by
  apply cap_of_row (L := L) Combined
  intro B mem hit
  obtain ⟨band, row⟩ := mem_filter.mp mem
  change Forward B ∨ ShortInverse B at hit
  rcases hit with ⟨j,clock,fee⟩ | ⟨j,clock,route⟩
  · exact (not_le_of_gt (extended_upper_miss row clock)) fee
  · have size := (Nat.pow_le_pow_right (n:=2) (by decide) large).trans (mem_Ico.mp band).1
    exact RowZeroClockFloor.no_early_paid size row.2.1 clock route

#print axioms extended_upper_miss
#print axioms forward_cap
#print axioms forward_or_short_inverse_cap
end CollatzConjecture.OriginalForwardPaymentCap
