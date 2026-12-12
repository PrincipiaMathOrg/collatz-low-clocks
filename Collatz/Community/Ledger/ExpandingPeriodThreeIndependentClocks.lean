import Collatz.Community.Ledger.ExpandingPeriodThreeClockEnvelope
import Collatz.Community.Ledger.ExpandingPeriodThreeMeetings

/-! Independent forward clocks for the whole expanding period-three chart. -/
namespace CollatzConjecture.ExpandingPeriodThreeIndependentClocks

set_option maxRecDepth 3000

open Function
open ExpandingPeriodThreeClockSupport
open ExpandingPeriodThreeClockEnvelope
open ExpandingPeriodThreeMeetings

private theorem period_of_ordered_meeting {x y i j J : ℕ} (hi : i ≤ J) (hj : j ≤ J)
    (first : i ≤ j) (meet : shortcutStep^[i] x=shortcutStep^[j] y)
    (last : shortcutStep^[J] x=shortcutStep^[J] y) :
    shortcutStep^[j-i] (shortcutStep^[J] x)=shortcutStep^[J] x := by
  have xEnd : shortcutStep^[J] x=shortcutStep^[J-i] (shortcutStep^[i] x) := by
    rw [←iterate_add_apply,Nat.sub_add_cancel hi]
  have yEnd : shortcutStep^[J] y=shortcutStep^[J-j] (shortcutStep^[j] y) := by
    rw [←iterate_add_apply,Nat.sub_add_cancel hj]
  calc
    _ = shortcutStep^[j-i] (shortcutStep^[J] y) := congrArg (shortcutStep^[j-i]) last
    _ = shortcutStep^[j-i] (shortcutStep^[J-j] (shortcutStep^[j] y)) := congrArg _ yEnd
    _ = shortcutStep^[J-i] (shortcutStep^[i] x) := by
      rw [←iterate_add_apply,←meet,show j-i+(J-j)=J-i by omega]
    _ = _ := xEnd.symm

private theorem independent_pair (p : Pair) {m u : ℕ} (many : 1000 ≤ m) (hu : 0 < u)
    (endMeet : shortcutStep^[H m+p.exit] (p.lo.start m u)=
      shortcutStep^[H m+p.exit] (p.hi.start m u))
    (noEarly : ∀ t < H m+p.exit, shortcutStep^[t] (p.lo.start m u) ≠
      shortcutStep^[t] (p.hi.start m u))
    {i j : ℕ} (hi : i ≤ H m+p.exit) (hj : j ≤ H m+p.exit)
    (meet : shortcutStep^[i] (p.lo.start m u)=shortcutStep^[j] (p.hi.start m u)) :
    i=H m+p.exit ∧ j=H m+p.exit := by
  let J := H m+p.exit
  have tailBound := p.exit_le
  have mainBound : 192 ≤ H m := by dsimp [H]; omega
  have same : i=j := by
    by_contra different
    have atLeastOne : ¬(i ≤ H m-7 ∧ j ≤ H m-7) :=
      fun both => different (early_equal_clocks p m hu both.1 both.2 meet)
    have iLate : H m-192 < i := by
      by_contra! small
      have jLarge : H m-6 ≤ j := by omega
      have low := early_small p.lo many hu small
      have high := late_large p.hi many hu jLarge (by omega : j ≤ H m+7)
      rw [meet] at low
      exact (not_lt_of_ge high) low
    have jLate : H m-192 < j := by
      by_contra! small
      have iLarge : H m-6 ≤ i := by omega
      have low := late_large p.lo many hu iLarge (by omega : i ≤ H m+7)
      have high := early_small p.hi many hu small
      rw [meet] at low
      exact (not_lt_of_ge low) high
    let z := shortcutStep^[J] (p.lo.start m u)
    have largeZ : Q m u ≤ 256*z :=
      late_large p.lo many hu (by dsimp [J]; omega) (by dsimp [J]; omega)
    have qLarge := large_mass many hu
    have zpos : 0 < z := by omega
    have noPeriod {d : ℕ} (dp : 0 < d) (ds : d ≤ 200) (returns : shortcutStep^[d] z=z) : False := by
      have low := periodic_bound dp zpos returns
      have upper := low.trans (Nat.pow_le_pow_right (by decide : (0:ℕ)<6) ds)
      exact (not_lt_of_ge (largeZ.trans (Nat.mul_le_mul_left 256 upper))) qLarge
    by_cases less : i < j
    · exact noPeriod (d := j-i) (by omega) (by omega)
        (period_of_ordered_meeting hi hj less.le meet endMeet)
    · have backwards := period_of_ordered_meeting hj hi (by omega : j ≤ i) meet.symm endMeet.symm
      exact noPeriod (d := i-j) (by omega) (by omega) (by simpa only [z,J,←endMeet] using backwards)
  subst j
  have atEnd : i=H m+p.exit := by
    by_contra ne
    exact noEarly i (by omega) meet
  exact ⟨atEnd,atEnd⟩

/-- The physical one-family pair has no earlier meeting in its whole independent clock square. -/
theorem physical_independent (m u B : ℕ) (many : 1000 ≤ m) (hu : 0 < u)
    (parent : B=2^(15+3*m)*u-150) (phase : 3^(7+2*m)*u%128=31)
    {i j : ℕ} (hi : i ≤ 22+3*m) (hj : j ≤ 22+3*m)
    (meet : shortcutStep^[i] B=shortcutStep^[j] (9*B-1)) :
    i=22+3*m ∧ j=22+3*m := by
  have minMass := center_lt_mass Arm.physicalLower m hu
  change 150 < 2^(H m)*u*1 at minMass
  have lo : Pair.physical.lo.start m u=B := by
    simpa [Pair.lo,Arm.start,Arm.center,Arm.scale,H] using parent.symm
  have up : Pair.physical.hi.start m u=9*B-1 := by
    change 2^(H m)*u*9-1351=9*B-1
    change B=2^(H m)*u-150 at parent
    omega
  have clock : H m+Pair.physical.exit=22+3*m := by dsimp [H,Pair.exit]; omega
  have endMeet : shortcutStep^[H m+Pair.physical.exit] (Pair.physical.lo.start m u)=
      shortcutStep^[H m+Pair.physical.exit] (Pair.physical.hi.start m u) := by
    rw [clock,lo,up]
    exact physical_meeting m u B hu parent phase
  have noEarly (t : ℕ) (ht : t < H m+Pair.physical.exit) :
      shortcutStep^[t] (Pair.physical.lo.start m u) ≠ shortcutStep^[t] (Pair.physical.hi.start m u) := by
    rw [lo,up]
    exact physical_first m u B hu parent phase t (by rwa [clock] at ht)
  have target : shortcutStep^[i] (Pair.physical.lo.start m u)=
      shortcutStep^[j] (Pair.physical.hi.start m u) := by simpa only [lo,up] using meet
  simpa only [clock] using independent_pair Pair.physical many hu endMeet noEarly
    (by simpa only [clock] using hi) (by simpa only [clock] using hj) target

/-- Both canonical tower comparisons have the same independent-clock uniqueness.
Each uses the whole cofactor chart. -/
theorem canonical_independent (m u c : ℕ) (many : 1000 ≤ m) (hu : 0 < u)
    (cofactor : c=2^(15+3*m)*u-111) (phase : 3^(7+2*m)*u%16=15) :
    (∀ i j : ℕ, i ≤ 19+3*m → j ≤ 19+3*m →
      shortcutStep^[i] (c-1)=shortcutStep^[j] (3*c-1) → i=19+3*m ∧ j=19+3*m) ∧
    (∀ i j : ℕ, i ≤ 19+3*m → j ≤ 19+3*m →
      shortcutStep^[i] (c-1)=shortcutStep^[j] (9*c-1) → i=19+3*m ∧ j=19+3*m) := by
  have minMass := center_lt_mass Arm.towerLower m hu
  change 112 < 2^(H m)*u*1 at minMass
  change c=2^(H m)*u-111 at cofactor
  have lo : Arm.towerLower.start m u=c-1 := by
    change 2^(H m)*u*1-112=c-1
    omega
  have up3 : Arm.towerThree.start m u=3*c-1 := by
    change 2^(H m)*u*3-334=3*c-1
    omega
  have up9 : Arm.towerNine.start m u=9*c-1 := by
    change 2^(H m)*u*9-1000=9*c-1
    omega
  have clock3 : H m+Pair.towerThree.exit=19+3*m := by dsimp [H,Pair.exit]; omega
  have clock9 : H m+Pair.towerNine.exit=19+3*m := by dsimp [H,Pair.exit]; omega
  obtain ⟨last3,last9⟩ := canonical_meeting m u c hu cofactor phase
  have end3 : shortcutStep^[H m+Pair.towerThree.exit] (Pair.towerThree.lo.start m u)=
      shortcutStep^[H m+Pair.towerThree.exit] (Pair.towerThree.hi.start m u) := by
    rwa [clock3,Pair.lo,Pair.hi,lo,up3]
  have end9 : shortcutStep^[H m+Pair.towerNine.exit] (Pair.towerNine.lo.start m u)=
      shortcutStep^[H m+Pair.towerNine.exit] (Pair.towerNine.hi.start m u) := by
    rwa [clock9,Pair.lo,Pair.hi,lo,up9]
  have early3 (t : ℕ) (ht : t < H m+Pair.towerThree.exit) :
      shortcutStep^[t] (Pair.towerThree.lo.start m u) ≠ shortcutStep^[t] (Pair.towerThree.hi.start m u) := by
    rw [Pair.lo,Pair.hi,lo,up3]
    exact (canonical_first m u c hu cofactor phase t (by simpa only [clock3] using ht)).1
  have early9 (t : ℕ) (ht : t < H m+Pair.towerNine.exit) :
      shortcutStep^[t] (Pair.towerNine.lo.start m u) ≠ shortcutStep^[t] (Pair.towerNine.hi.start m u) := by
    rw [Pair.lo,Pair.hi,lo,up9]
    exact (canonical_first m u c hu cofactor phase t (by simpa only [clock9] using ht)).2
  constructor
  · intro i j hi hj meeting
    have target : shortcutStep^[i] (Pair.towerThree.lo.start m u)=
        shortcutStep^[j] (Pair.towerThree.hi.start m u) := by simpa only [Pair.lo,Pair.hi,lo,up3] using meeting
    simpa only [clock3] using independent_pair Pair.towerThree many hu end3 early3
      (by simpa only [clock3] using hi) (by simpa only [clock3] using hj) target
  · intro i j hi hj meeting
    have target : shortcutStep^[i] (Pair.towerNine.lo.start m u)=
        shortcutStep^[j] (Pair.towerNine.hi.start m u) := by simpa only [Pair.lo,Pair.hi,lo,up9] using meeting
    simpa only [clock9] using independent_pair Pair.towerNine many hu end9 early9
      (by simpa only [clock9] using hi) (by simpa only [clock9] using hj) target

#print axioms physical_independent
#print axioms canonical_independent

end CollatzConjecture.ExpandingPeriodThreeIndependentClocks
