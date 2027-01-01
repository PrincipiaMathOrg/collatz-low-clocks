import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314RunOneSourceOriginal

namespace CollatzConjecture.Row314SignedTailGuardRoutes
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Physical buyer and stride in the 24 unbounded signed tail progressions. -/
def buyers : List (ℕ × ℕ) := [
  (35897442706,38654705664),
  (65856165202,77309411328),
  (509530258,603979776),
  (1449874,37748736),
  (1193046418,1207959552),
  (9527698,301989888),
  (58409362,75497472),
  (4686021010,4831838208),
  (49709458,2415919104),
  (7688520082,38654705664),
  (1222869394,2415919104),
  (371163538,19327352832),
  (479691154,603979776),
  (92766610,4831838208),
  (224887186,301989888),
  (187138450,1207959552),
  (111640978,603979776),
  (4188504466,4831838208),
  (1470595474,4831838208),
  (5698453906,9663676416),
  (4490494354,9663676416),
  (2074575250,9663676416),
  (6906413458,19327352832),
  (132534206866,154618822656)
]

private def ownCheck (p : ℕ × ℕ) : Bool := decide
  (p.1%576=82 ∧ p.2%576=0 ∧ p.1%147456≠65170 ∧ p.2%147456=0)

private theorem all_own : buyers.all ownCheck = true := by decide +kernel

theorem own {p : ℕ × ℕ} (member : p ∈ buyers) (n : ℕ) :
    Row314OwnTwoLift.OwnOne (p.1+p.2*n) := by
  have ok := List.all_eq_true.mp all_own p member
  unfold ownCheck at ok
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true ok
  constructor
  · simpa [Nat.add_mod, Nat.mul_mod, h2] using h1
  · simpa [Nat.add_mod, Nat.mul_mod, h4] using h3

/-- The original guard classifier has precisely two remaining per-chart conclusions. -/
theorem off {p : ℕ × ℕ} (member : p ∈ buyers) (n : ℕ)
    (outside : ¬Row314TwoFamilyIndependentFootprints.Shield (p.1+p.2*n))
    (unmarked : ¬Row314NestedSiblingRule.Mark Extra (p.1+p.2*n))
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P (p.1+p.2*n)) : Q P (p.1+p.2*n) :=
  Row314OwnerFloorDiscount.unmarked_unshielded inv (own member n) outside unmarked prior

#print axioms off
end CollatzConjecture.Row314SignedTailGuardRoutes
