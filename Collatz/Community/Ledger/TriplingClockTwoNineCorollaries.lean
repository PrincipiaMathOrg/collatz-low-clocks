import Collatz.Community.Ledger.TriplingClockTwoNineVerified

/-! A compact explicit arithmetic-family entry point for the complete (2;3,6)
comparison, under the original M9 parent. The underlying complete proof is
TriplingClockTwoNineVerified.clock_two_depth_three. -/
namespace CollatzConjecture.TriplingClockTwoNineCorollaries

/-- Every cofactor of the (2;3,6) family, with no extra interval premise. -/
theorem affine_profile236 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : Nat)
    (below : TriplingAgreementBelowWith TriplingClockTwoNine.rank P (424+576*k)) :
    P (53+72*k) ↔ P (9659+13122*k) := by
  have odd : Odd (9659+13122*k) := by
    refine ⟨4829+6561*k,?_⟩
    omega
  have admit : (8*(53+72*k))%9=1 := by omega
  have shape : 729*(53+72*k)=1+4*(9659+13122*k) := by omega
  have parent : 8*(53+72*k)=424+576*k := by omega
  have original : TriplingAgreementBelowWith TriplingClockTwoNine.rank P (8*(53+72*k)) := by
    rw [parent]
    exact below
  exact TriplingClockTwoNineVerified.clock_two_depth_three hp odd admit shape original

#print axioms affine_profile236
end CollatzConjecture.TriplingClockTwoNineCorollaries
