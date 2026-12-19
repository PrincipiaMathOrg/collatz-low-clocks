import Collatz.Community.Ledger.Row314BatchSeedCriterion
import Collatz.Community.Ledger.Row314MiddleQuarterCriterion
import Collatz.Community.Ledger.Row314UnmarkedPurchases

set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

namespace CollatzConjecture.Row314BatchQuarterTransport

open Row314CommonRank (parent Below Guard Paid)
open Row314BatchPointed (Discounted Callback weight)
open Row314TwoFamilyIndependentPointed (fee)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

private noncomputable local instance : DecidablePred Discounted :=
  fun c => Classical.propDecidable (Discounted c)

noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight scale

private theorem admissible : Row314OwnTwoLift.Admissible Discounted :=
  Row314CostlyTerminalLift.admissible

/-- Every old below-caller comparison is available at an unmarked Batch caller,
including an old chain that needs several independently priced helpers. -/
theorem stock_below {P : ℕ → Prop} {b : ℕ} (unmarked : ¬ Discounted b)
    (below : Below weight P b) : Below stock P b :=
  Row314OwnTwoLift.subset_old_below admissible (Nat.succ_pos _)
    (fun h _ => positive (parent h)) unmarked below

theorem stock_paid {h : ℕ} (unmarked : ¬ Discounted (parent h))
    (paid : Paid stock h) : Paid weight h :=
  Row314UnmarkedPurchases.paid_of_order
    (Row314UnmarkedPurchases.strict_at_unmarked admissible (Nat.succ_pos _)
      (fun a _ => positive (parent a)) unmarked) paid

/-- Exact comparison at a marked Batch buyer. A marked helper competes at
its physical size; an unmarked helper keeps the full scaled stock charge. -/
theorem marked_order_iff {b c : ℕ} (buyer : Discounted b) :
    weight c < weight b ↔
      (Discounted c ∧ c<b) ∨ (¬Discounted c ∧ Row314CostedPointed.K*stock c<b) := by
  change Row314OwnTwoLift.subsetWeight Discounted scale fee
    (Row314TariffBottom.ceiling Row314FootRank.high) Row314CostedPointed.K c <
    Row314OwnTwoLift.subsetWeight Discounted scale fee
      (Row314TariffBottom.ceiling Row314FootRank.high) Row314CostedPointed.K b ↔ _
  rw [Row314OwnTwoLift.subset_at_cheap admissible buyer]
  by_cases helper : Discounted c
  · rw [Row314OwnTwoLift.subset_at_cheap admissible helper]
    simp [helper]
  · rw [Row314OwnTwoLift.subset_at_protected helper]
    simp [helper]

theorem marked_small_order {b c : ℕ} (buyer : Discounted b)
    (small : b ≤ Row314CostedPointed.K) (pos : 0 < stock c) :
    weight c < weight b ↔ Discounted c ∧ c<b := by
  rw [marked_order_iff buyer]
  constructor
  · rintro (ok | ⟨_,lt⟩)
    · exact ok
    · exact ((small.trans (Nat.le_mul_of_pos_right _ pos)).not_gt lt).elim
  · exact Or.inl

def ChildPhase (s : ℕ) : Prop := s%9 ∈ [3,6] ∨
    s%27 ∈ [2,9,17,18,19,23,25] ∨
    s%81 ∈ [0,1,5,14,32,35,37,38,43,54,59,65] ∨
    s%243 ∈ [7,16,22,27,28,41,55,67,74,88,94,115,122,136,148,149,175,178,188,202,215,236,242]

def Child (h : ℕ) : Prop := ∃ s : ℕ, ChildPhase s ∧ parent h = 8297248978+10871635968*s

/-- The same 44 children are paid at the actual Batch weight whenever the
caller is unmarked. The original affine child is the buyer throughout. -/
theorem child_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (child : Child h) (unmarked : ¬ Discounted (parent h))
    (below : Below weight P (parent h)) : Q P (parent h) := by
  obtain ⟨s,phase,eq⟩ := child
  have old := stock_below unmarked below
  have noPromotion : Row314MiddleRaise.weight (fun _ => False) scale = stock := by
    funext c
    exact Row314MiddleRaise.weight_eq (fun hit => hit.2.2.2.2) scale
  have priced : Below (Row314MiddleRaise.weight (fun _ => False) scale) P (8297248978+10871635968*s) := by
    rw [noPromotion,←eq]
    exact old
  rw [eq]
  exact Row314MiddleQuarterCriterion.children_of_middle_below inv s phase priced

abbrev RetainedChild (h : ℕ) : Prop := Child h ∧ ¬ Discounted (parent h)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬ RetainedChild h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BatchSeedCriterion.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h guard callback unpaid seed _ below
    exact prior h guard callback unpaid seed below
  · intro rest h guard callback unpaid seed below
    by_cases child : RetainedChild h
    · exact child_pay inv child.1 child.2 below
    · exact rest h guard callback unpaid seed child below

theorem collatz_iff : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314BatchSeedCriterion.collatz_iff.trans (remaining_iff invariant)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchSeedCriterion.open_steps_iff.trans (remaining_iff invariant)

#print axioms marked_order_iff
#print axioms child_pay
#print axioms open_steps_iff

end CollatzConjecture.Row314BatchQuarterTransport
