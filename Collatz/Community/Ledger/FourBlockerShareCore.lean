import Collatz.Community.Ledger.GateFreeSubcellCore

/- Factored Four-blocker catalogue, 25 Floor classes
   (lean-a6673924e598), staged core. Exact share arithmetic,
   complement count, and a promoted-iff interface. NOT
   established here: the factored table data, the typed
   Shield/SixDonor/FiveDonor/LowDonors membership
   equivalences, the Row314Floor127PromotionAudit.promoted_iff
   connection, or the successor rank. Per the critic note, a
   finite book at fixed clocks is not a chain link. Collatz
   is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.FourBlockerShareCore

/-- Common denominator of the two exact shares. -/
def D : ℕ := 400462455528887418880

/-- Conditional promoted share numerator. -/
def promotedNum : ℕ := 383275563082152480927

/-- Fee-one share numerator. -/
def feeOneNum : ℕ := 17186892446734937953

/-- The two numerators exhaust the denominator. -/
theorem numerators_sum : promotedNum + feeOneNum = D := by
  unfold promotedNum feeOneNum D; norm_num

/-- Hence the two rational shares sum to one. -/
theorem shares_sum_one :
    (promotedNum : ℚ) / D + (feeOneNum : ℚ) / D = 1 := by
  have hD : (D : ℚ) ≠ 0 := by unfold D; norm_num
  rw [← add_div]
  have h : ((promotedNum + feeOneNum : ℕ) : ℚ) = D := by
    rw [numerators_sum]
  rw [Nat.cast_add] at h
  rw [h]
  exact div_self hD

/-- Each share lies strictly between zero and one. -/
theorem shares_in_range :
    0 < (promotedNum : ℚ) / D ∧ (promotedNum : ℚ) / D < 1 ∧
    0 < (feeOneNum : ℚ) / D ∧ (feeOneNum : ℚ) / D < 1 := by
  unfold promotedNum feeOneNum D
  norm_num

/-- Complement count: 845 Selected leaves plus the 76-cell
    ternary complement. -/
theorem complement_count : 845 + 76 = 921 ∧ 921 - 76 = 845 := by
  norm_num

/-- Promoted-iff interface: if catalogue membership is
    equivalent to promotion (caller hypothesis, the
    promoted_iff connection) and a class is in the catalogue,
    then it is promoted. -/
theorem promoted_of_catalogue {α : Type}
    {catalogue promoted : α → Prop}
    (hiff : ∀ x, catalogue x ↔ promoted x)
    {x : α} (hx : catalogue x) : promoted x :=
  (hiff x).mp hx

/-- Four-blocker interface: if none of the four blocker
    predicates holds and that implies catalogue membership
    (caller hypothesis), then promotion follows. -/
theorem promoted_of_no_blocker {α : Type}
    {shield six five low catalogue promoted : α → Prop}
    (hcat : ∀ x, ¬ shield x → ¬ six x → ¬ five x → ¬ low x →
      catalogue x)
    (hiff : ∀ x, catalogue x ↔ promoted x)
    {x : α} (h1 : ¬ shield x) (h2 : ¬ six x)
    (h3 : ¬ five x) (h4 : ¬ low x) : promoted x :=
  promoted_of_catalogue hiff (hcat x h1 h2 h3 h4)

end CollatzConjecture.FourBlockerShareCore
