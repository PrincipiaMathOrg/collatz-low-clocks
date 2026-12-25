import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314RunOneSourceOriginal

namespace CollatzConjecture.Row314LegacyGuardRoutes
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Physical buyer and stride in the original 27-row guard-only register. -/
def buyers : List (ℕ × ℕ) := [
  (324359506, 603979776),
  (7874106706, 38654705664),
  (132042898, 150994944),
  (56545426, 301989888),
  (10887058, 18874368),
  (60584338, 150994944),
  (136081810, 301989888),
  (85025170, 150994944),
  (653689234, 1207959552),
  (289767826, 301989888),
  (138772882, 603979776),
  (2856681874, 9663676416),
  (17352196498, 19327352832),
  (165904786, 301989888),
  (618889618, 1207959552),
  (975143314, 1207959552),
  (1579123090, 2415919104),
  (2787082642, 4831838208),
  (5203001746, 9663676416),
  (394756498, 603979776),
  (696746386, 1207959552),
  (489128338, 603979776),
  (1168605586, 1207959552),
  (564625810, 2415919104),
  (262635922, 2415919104),
  (3282534802, 4831838208),
  (16570089874, 77309411328)]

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

private theorem invariant {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (h x : ℕ) : P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem same {a s h out step : ℕ} (pos : 0<a)
    (lo : Row314AffineWordReplay.run h a s = some (out,step))
    (hi : Row314AffineWordReplay.run h (9*a-1) (9*s) = some (out,step))
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (n : ℕ) :
    Q P (a+s*n) := by
  have upper : 9*(a+s*n)-1=(9*a-1)+(9*s)*n := by rw [Nat.mul_add,←Nat.mul_assoc]; omega
  have eqn := (Row314AffineWordReplay.sound h a s out step lo n).trans
    (Row314AffineWordReplay.sound h _ _ out step hi n).symm
  rw [← upper] at eqn
  exact (invariant inv h _).trans (eqn ▸ (invariant inv h _).symm)

/-- Original gate-free leaf GUARDED-UNIFORM:50:26:58138266. -/
theorem merged_1 {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (n : ℕ) :
    Q P (45295566771984800671907218+52284565958806815041912832*n) :=
  same (h:=68) (out:=80316774202906731684108826334243) (step:=92709463147897837085761925410587) (by decide) (by decide +kernel) (by decide +kernel) inv n

/-- Original gate-free leaf 25-exact:440:11. -/
theorem merged_2 {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (n : ℕ) :
    Q P (32155648436457306514+149587343098087735296*n) :=
  same (h:=48) (out:=211688678100960899336) (step:=984770902183611232881) (by decide) (by decide +kernel) (by decide +kernel) inv n

/-- Original gate-free leaf 25-exact:760:10. -/
theorem merged_3 {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (n : ℕ) :
    Q P (55528670795533515154+74793671549043867648*n) :=
  same (h:=47) (out:=731118263134300308947) (step:=984770902183611232881) (by decide) (by decide +kernel) (by decide +kernel) inv n

#print axioms own
#print axioms off
#print axioms merged_1
#print axioms merged_2
#print axioms merged_3
end CollatzConjecture.Row314LegacyGuardRoutes
