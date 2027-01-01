import Collatz.Community.Ledger.OneFamilySparse15280Trits

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Every natural lift in any of the six original ternary classes pays its original buyer. -/
theorem six_original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (hit : t%94143178827 ∈ ([40690708265, 28848533400, 75096796169, 54018098790, 70563518982, 37972448055] : List ℕ))
    (below : TriplingAgreementBelowWith V P (buyer t)) : Q P (buyer t) := by
  have apply_at (a : ℕ) (h : t%94143178827 = a)
      (row : ∀ j, TriplingAgreementBelowWith V P (buyer (a+94143178827*j)) → Q P (buyer (a+94143178827*j))) :
      Q P (buyer t) := by
    have address : a+94143178827*(t/94143178827) = t := by
      rw [← h]
      exact Nat.mod_add_div t 94143178827
    have price : TriplingAgreementBelowWith V P (buyer (a+94143178827*(t/94143178827))) := by
      simpa only [address] using below
    simpa only [address] using row (t/94143178827) price
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with h | h | h | h | h | h
  · exact apply_at _ h (original_40690708265 inv)
  · exact apply_at _ h (original_28848533400 inv)
  · exact apply_at _ h (original_75096796169 inv)
  · exact apply_at _ h (original_54018098790 inv)
  · exact apply_at _ h (original_70563518982 inv)
  · exact apply_at _ h (original_37972448055 inv)

#print axioms six_original

end CollatzConjecture.OneFamilySparse15280
