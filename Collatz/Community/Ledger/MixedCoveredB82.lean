import Collatz.Community.Ledger.Row314BatchMixedPrice
import Collatz.Community.Ledger.Row314ExternalFrontier
import Collatz.Community.Ledger.Row314H2ResetEndpoint

/-! MixedPrice.Covered cannot fire on B=82+576*2^23*t for small t (n-4db2f94394).
Covered b needs a donor c with K*stock c < b and M*2^(max 75 _)*v ≤ stock c for some v>0,
so b > K*M*2^75. Hence ¬Covered b whenever b ≤ K*M*2^75, with K = cap+1 and M = 729*2^60.
On the family this covers every t < 2^430, in particular every t < 81*2^106.
At t=0, Row314ExternalFrontier.Gap 82 holds: previous 82 ≤ old 82 ≤ 2^4096*82 < intervalCost,
so the interval in Gap is empty. -/
namespace CollatzConjecture.MixedCoveredB82
open Row314BatchMixedPrice (Covered)
set_option exponentiation.threshold 2048

theorem not_covered_of_le {b : ℕ}
    (hb : b ≤ Row314BatchRetainedShield.K*(Row314BatchFloorDoubling.M*2^75)) : ¬Covered b := by
  rintro ⟨c,d,v,i,j,_,_,_,_,vp,costC,_,cash,_⟩
  have e : 2^75 ≤ 2^(max 75 (58+max i j)) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have s : Row314BatchFloorDoubling.M*2^75 ≤ Row314BatchRetainedShield.stock c :=
    le_trans (Nat.mul_le_mul_left _ e) (le_trans (Nat.le_mul_of_pos_right _ vp) cash)
  have k := Nat.mul_le_mul_left Row314BatchRetainedShield.K s
  exact absurd (lt_of_lt_of_le costC hb) (not_lt.mpr k)

theorem not_covered_family {t : ℕ} (ht : t < 2^430) : ¬Covered (82+576*2^23*t) := by
  apply not_covered_of_le
  have big : 82+576*2^23*2^430 ≤ Row314BatchRetainedShield.K*(Row314BatchFloorDoubling.M*2^75) := by
    decide +kernel
  have m := Nat.mul_le_mul_left (576*2^23) ht.le
  omega

/-- The requested range t < 81*2^106. -/
theorem not_covered_requested {t : ℕ} (ht : t < 81*2^106) : ¬Covered (82+576*2^23*t) :=
  not_covered_family (lt_of_lt_of_le ht (by norm_num))

/-- Gap at the first member B=82 (t=0): the interval below previous 82 / intervalCost is empty. -/
theorem gap_zero : Row314ExternalFrontier.Gap 82 := by
  have h1 : Row314ExternalBudget.previous 82 ≤ 2^4096*82 :=
    (Row314PrepaidRank.le_old _ 82).trans (Row314H2ResetEndpoint.old_price 82)
  have h2 : 2^4096*82 < Row314ExternalFrontier.intervalCost :=
    (Nat.mul_lt_mul_left (by positivity)).mpr (by norm_num)
  have h0 : Row314ExternalBudget.previous 82 / Row314ExternalFrontier.intervalCost = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt h1 h2)
  show (∀ a, 0<a → a ≤ Row314ExternalBudget.previous 82/Row314ExternalFrontier.intervalCost → ¬_) ∨ _
  exact Or.inl (fun a ha hle => absurd (h0 ▸ hle) (by omega))

#print axioms gap_zero
#print axioms not_covered_of_le
#print axioms not_covered_requested
end CollatzConjecture.MixedCoveredB82
