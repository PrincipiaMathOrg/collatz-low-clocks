import Collatz.Community.Ledger.TriplingInitialInterval38

/-!
# A physical clock change that reverses the helper ranking
Multiplication by 64 keeps the shortcut labels of the parent and helper.
It removes a ternary surcharge from the parent and introduces a binary
surcharge at the helper. Both parents and both helpers are admitted.
-/
namespace CollatzConjecture.TriplingClockRankTransport

private def B : ℕ := 43851135075328
private def C : ℕ := 68719476736
private def u : ℕ := 42823374097

/-- The same odd factor gives clocks 13 and 3 on the two phase-two parents. -/
theorem physicalRankExample :
    43851135075328=2^10*42823374097 ∧ 64*43851135075328=2^16*42823374097 ∧
    3^12*42823374097=1+2^13*2778087982603 ∧
    3^18*42823374097=1+2^3*2073831566661209179 ∧
    2778087982603%2=1 ∧ 2073831566661209179%2=1 ∧
    43851135075328%9=1 ∧ (64*43851135075328)%9=1 ∧
    68719476736%9=1 ∧ (64*68719476736)%9=1 ∧ 68719476736<43851135075328 := by
  decide +kernel

/-- This actual rank comparison reverses for every compatible weight. -/
theorem timesSixtyFourReversesFundedComparison {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) :
    W 68719476736<W 43851135075328 ∧ W (64*43851135075328)<W (64*68719476736) := by
  change W C<W B ∧ W (64*B)<W (64*C)
  have p := hw.1 B
  rw [show extendedTriplingWeight B=1048576*B by decide +kernel] at p
  have c := hw.2.1 C
  have upper := hw.2.2 (64*B) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel)
  have lower := hw.1 (64*C)
  rw [show extendedTriplingWeight (64*C)=1048576*(64*C) by decide +kernel] at lower
  exact ⟨c.trans_lt ((by decide +kernel : 1048576*C<1048576*B).trans_le p),
    upper.trans_lt ((by decide +kernel : 64*B<1048576*(64*C)).trans_le lower)⟩

#print axioms physicalRankExample
#print axioms timesSixtyFourReversesFundedComparison
end CollatzConjecture.TriplingClockRankTransport
