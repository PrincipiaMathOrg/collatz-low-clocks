import Collatz.Community.Ledger.OriginalRelativeMeetingWindow
import Collatz.Community.Ledger.OriginalSplicedMeetingClock
import Collatz.Community.Ledger.WidePaidSeparation

/-! # A literal first meeting at a positive fraction of input length

The two original trajectories have a common state. Their clocks at
minimum total time are uniquely determined, even when the clocks can
be chosen independently.
-/
namespace CollatzConjecture.OriginalFirstMeetingAtScale

open OriginalRelativeMeetingWindow (Words Exact)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
set_option Elab.async false

theorem words : Words := by
  intro k
  obtain ⟨b,bp,bs,profile,sub⟩:=OriginalSplicedMeetingClock.cylinder k
  refine ⟨b,bp,bs,profile,?_⟩
  intro B inClass
  have p:=sub inClass
  exact ⟨p.head,p.meeting,p.apart⟩

/-- For every bound on input size and every desired meeting delay, the
historical fourth residual contains a parent realizing both bounds. -/
theorem late (D L : ℕ) : ∃ B>L, S B ∧ Residual4 B ∧ ∃ r>D, Exact B r := by
  obtain ⟨B,large,sp,res,r,g⟩:=OriginalRelativeMeetingWindow.cofinal words
    (WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23) (max L (2^(4*D)))
  have power := (le_max_right L (2^(4*D))).trans_lt large
  have room : 4*D≤B.log2 := (Nat.le_log2 ((by positivity : 0<(2:ℕ)^(4*D)).trans power).ne').mpr power.le
  have length:=g.length.2
  exact ⟨B,(le_max_left ..).trans_lt large,sp,res,r,by omega,g⟩

#print axioms late
end CollatzConjecture.OriginalFirstMeetingAtScale
