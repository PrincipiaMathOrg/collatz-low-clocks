import Collatz.Community.Ledger.Row314D7Floor

/-!
# The greatest transition-closed Interior discount on the joint Floor tariff

The extension in @ryansandford's Row314D7Shield is one member of this class.
The union works without choosing a different rank at each caller. A forward
reachability criterion characterizes the resulting Shield and gives a local
rule for admitting families. Comparisons at every unchecked caller transfer
from *each* member of the class to this single rank.
-/

set_option maxRecDepth 40000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.Row314D7Kernel

open Original54CrossedRank (Swapped)
open Row314CommonRank (Paid)
open Row314ShieldFloorDiscount (fee weight weight_eq_of_out)
open Row314TariffBottom (parent)
open Row314TwoFamilyIndependentFootprints (Checked)
open ThreeRow224Price (Live)

/-- Enlarging the discount set can only lower the fee. -/
theorem discount_fee_le {A C : ℕ → Prop} (subset : ∀ ⦃n⦄, A n → C n) (n : ℕ) :
    fee C n ≤ fee A n := by
  classical
  by_cases old : A n
  · simp [fee, Row314InteriorDiscount.fee, old, subset old]
  rw [show fee A n = Row314ShieldFloor.price' Row314MiddleFootprints.Allowed n from
    Row314InteriorDiscount.fee_eq_of_out _ old]
  exact Row314InteriorDiscount.fee_le C _ n

/-- Helpers at the larger discount have weakly lower weights everywhere. -/
theorem discount_weight_le {A C : ℕ → Prop} (subset : ∀ ⦃n⦄, A n → C n) (L n : ℕ) :
    weight C L n ≤ weight A L n := by
  change ThreeRow314Price.weight L (fee C) _ n ≤ ThreeRow314Price.weight L (fee A) _ n
  by_cases active : Live n ∧ n % 288 = 82
  · rw [ThreeRow314Price.at_open314 active.1 active.2,
      ThreeRow314Price.at_open314 active.1 active.2]
    exact Nat.mul_le_mul_right n (discount_fee_le subset n)
  · rw [ThreeRow314Price.at_protected active, ThreeRow314Price.at_protected active]

theorem discount_weight_eq_of_out {A C : ℕ → Prop} (subset : ∀ ⦃n⦄, A n → C n)
    (L : ℕ) {n : ℕ} (outside : ¬C n) : weight C L n = weight A L n :=
  (weight_eq_of_out L outside).trans (weight_eq_of_out L (fun hit => outside (subset hit))).symm

/-- An unlisted buyer's budget stays fixed when all new discounts are at listed parents. -/
theorem discount_weight_eq_of_unchecked {A C : ℕ → Prop} (subset : ∀ ⦃n⦄, A n → C n)
    (checked : ∀ ⦃j⦄, C (parent j) → Checked j) (L : ℕ) {h : ℕ} (unlisted : ¬Checked h) :
    weight C L (parent h) = weight A L (parent h) :=
  discount_weight_eq_of_out subset L (fun hit => unlisted (checked hit))

theorem discount_carry_order {A C : ℕ → Prop} (subset : ∀ ⦃n⦄, A n → C n)
    (checked : ∀ ⦃j⦄, C (parent j) → Checked j) (L : ℕ) {h : ℕ} (unlisted : ¬Checked h)
    (c : ℕ) (less : weight A L c < weight A L (parent h)) :
    weight C L c < weight C L (parent h) := by
  rw [discount_weight_eq_of_unchecked subset checked L unlisted]
  exact Nat.lt_of_le_of_lt (discount_weight_le subset L c) less

theorem discount_carry_paid {A C : ℕ → Prop} (subset : ∀ ⦃n⦄, A n → C n)
    (checked : ∀ ⦃j⦄, C (parent j) → Checked j) {L h : ℕ} (unlisted : ¬Checked h)
    (old : Paid (weight A L) h) : Paid (weight C L) h :=
  Row314GradedTransport.paid_of_order (discount_carry_order subset checked L unlisted) old

theorem discount_carry_swapped {A C : ℕ → Prop} (subset : ∀ ⦃n⦄, A n → C n)
    (checked : ∀ ⦃j⦄, C (parent j) → Checked j) {L h : ℕ} (unlisted : ¬Checked h)
    (old : Swapped (weight A L) (parent h)) : Swapped (weight C L) (parent h) := by
  obtain ⟨d, i, j, k, l, pos, row, less, left, right⟩ := old
  exact ⟨d, i, j, k, l, pos, row, discount_carry_order subset checked L unlisted d less, left, right⟩

#print axioms discount_carry_order
#print axioms discount_carry_paid
#print axioms discount_carry_swapped

end CollatzConjecture.Row314D7Kernel
namespace CollatzConjecture.Row314D7Kernel

open Row314TariffBottom (parent Protected Purchases)
open Row314ConditionalInterior (Transition)
open Row314ShieldFloorDiscount (ShieldPlus)
open Row314TwoFamilyIndependentFootprints (Shield)

set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

/-- The hypotheses for an Interior discount on the joint Shield Floor. -/
structure Admissible (A : ℕ → Prop) : Prop where
  phase : ∀ ⦃n⦄, A n → n % 576 = 82
  inside : ∀ ⦃h⦄, A (parent h) → Row314JointInterior.Interior h
  closed : ∀ x y, ShieldPlus A x → Transition x y → ShieldPlus A y

/-- The union of the admissible Interior extensions of Shield. -/
def Safe (b : ℕ) : Prop := ∃ A : ℕ → Prop, Admissible A ∧ A b

abbrev Splus := ShieldPlus Safe

noncomputable abbrev weight (L : ℕ) := Row314ShieldFloorDiscount.weight Safe L

theorem d7_admissible : Admissible Row314D7Shield.Added where
  phase := fun _ hit => Row314D7Shield.added_phase hit
  inside := fun _ hit => Row314D7Shield.interior_of_added hit
  closed := fun _ _ hit step => Row314D7Shield.closed hit step

theorem subset_safe {A : ℕ → Prop} {b : ℕ} (admissible : Admissible A) (hit : A b) :
    Safe b :=
  ⟨A, admissible, hit⟩

theorem added_subset_safe {b : ℕ} (hit : Row314D7Shield.Added b) : Safe b :=
  subset_safe d7_admissible hit

theorem safe_phase {n : ℕ} (hit : Safe n) : n % 576 = 82 := by
  obtain ⟨A, admissible, held⟩ := hit
  exact admissible.phase held

theorem safe_inside {h : ℕ} (hit : Safe (parent h)) : Row314JointInterior.Interior h := by
  obtain ⟨A, admissible, held⟩ := hit
  exact admissible.inside held

theorem safe_closed (x y : ℕ) (hit : Splus x) (step : Transition x y) : Splus y := by
  obtain ⟨A, admissible, held⟩ : ∃ A : ℕ → Prop, Admissible A ∧ ShieldPlus A x := by
    rcases hit with shield | ⟨A, admissible, added⟩
    · exact ⟨Row314D7Shield.Added, d7_admissible, Or.inl shield⟩
    · exact ⟨A, admissible, Or.inr added⟩
  rcases admissible.closed x y held step with shield | added
  · exact Or.inl shield
  · exact Or.inr (subset_safe admissible added)

theorem safe_admissible : Admissible Safe where
  phase := fun _ hit => safe_phase hit
  inside := fun _ hit => safe_inside hit
  closed := safe_closed

theorem protected_tariff : Protected Row314FootRank.high (Row314ShieldFloorDiscount.fee Safe) :=
  Row314ShieldFloorDiscount.protected_tariff safe_admissible.phase

theorem interior_menu (L : ℕ) : Row314ConditionalInterior.Menu Splus (weight L) :=
  Row314ShieldFloorDiscount.interior_menu L safe_admissible.phase safe_closed

/-- Every existing joint Floor purchase replays under the greatest admissible Interior discount. -/
theorem lift_purchases {L : ℕ} {K Extra P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Purchases (Row314ShieldFloor.joint L) Shield K Extra P) :
    Purchases (weight L) Splus K Extra P :=
  Row314InteriorDiscount.lift_purchases (S := Shield) (A := Safe)
    (old := Row314ShieldFloor.price' Row314MiddleFootprints.Allowed)
    (L := L) (K := K) (Extra := Extra) (P := P)
    safe_admissible.inside inv (interior_menu L) prior

end CollatzConjecture.Row314D7Kernel

namespace CollatzConjecture.Row314D7Kernel

open Row314TwoFamilyIndependentFootprints (Checked Shield)
open Row314ConditionalInterior (Transition)
open Row314TariffBottom (parent Tight)
open Row314ShieldFloor (Kept')
open Row314ShieldFloorDiscount (ShieldPlus)
open Original54CrossedRank (Swapped)
open Row314CommonRank (Paid)

def Eligible (x : ℕ) : Prop :=
  x % 576 = 82 ∧ ∀ h, x = parent h → Row314JointInterior.Interior h

theorem safe_eligible {x : ℕ} (hit : Safe x) : Eligible x :=
  ⟨safe_phase hit, fun _ eq => safe_inside (eq ▸ hit)⟩

theorem safe_checked {h : ℕ} (hit : Safe (parent h)) : Checked h :=
  Or.inr (Or.inr (Or.inl (safe_inside hit)))

/-- An unbounded forward test. A path may enter the old Shield permanently.
Before that point every state must be an eligible Interior caller. -/
theorem reachable_iff {x : ℕ} : Splus x ↔
    ∀ y, Relation.ReflTransGen Transition x y → Shield y ∨ Eligible y := by
  constructor
  · intro hit y path
    have last : Splus y := by
      induction path with
      | refl => exact hit
      | tail _ step ih => exact safe_closed _ _ ih step
    exact last.imp_right safe_eligible
  intro stays
  let A : ℕ → Prop := fun y => Relation.ReflTransGen Transition x y ∧ Eligible y
  have ok : Admissible A := by
    refine ⟨fun _ hit => hit.2.1, fun h hit => hit.2.2 h rfl, ?_⟩
    intro y z old step
    rcases old with base|inc
    · exact Or.inl (.next base step)
    have path := inc.1.tail step
    exact (stays z path).imp_right (fun eligible => ⟨path, eligible⟩)
  exact (stays x .refl).imp_right (fun elig => subset_safe ok ⟨.refl, elig⟩)

/-- A one-step introduction rule, including sources with no own-one receipt. -/
theorem safe_iff {x : ℕ} : Safe x ↔
    Eligible x ∧ ∀ y, Transition x y → Splus y := by
  constructor
  · exact fun hit => ⟨safe_eligible hit, fun y step => safe_closed x y (Or.inr hit) step⟩
  rintro ⟨elig, nexts⟩
  let A : ℕ → Prop := fun y => Safe y ∨ y = x
  have admissible : Admissible A := by
    refine ⟨?_,?_,?_⟩
    · rintro y (old|rfl)
      · exact safe_phase old
      · exact elig.1
    · rintro h (old|eq)
      · exact safe_inside old
      · exact elig.2 h eq.symm
    intro y z hit step
    have inside : Splus z := by
      rcases hit with base|old|eq
      · exact safe_closed y z (Or.inl base) step
      · exact safe_closed y z (Or.inr old) step
      · exact nexts z (eq ▸ step)
    exact inside.imp_right Or.inl
  exact subset_safe admissible (Or.inr rfl)

theorem carry_order {A : ℕ → Prop} (ok : Admissible A) (L : ℕ)
    {h : ℕ} (outside : ¬Checked h) (c : ℕ)
    (before : Row314ShieldFloorDiscount.weight A L c <
      Row314ShieldFloorDiscount.weight A L (parent h)) :
    weight L c < weight L (parent h) :=
  discount_carry_order (fun _ hit => subset_safe ok hit)
    (fun _ hit => safe_checked hit) L outside c before

/-- Retain both rank-dependent semantic exclusions from every admissible
discount. The enlarged Shield cannot introduce a new unchecked callback. -/
theorem residual_subset {A : ℕ → Prop} (ok : Admissible A) {L h : ℕ}
    (hit : Row314D7Floor.Residual L (weight L) Splus h) :
    Row314D7Floor.Residual L (Row314ShieldFloorDiscount.weight A L) (ShieldPlus A) h := by
  obtain ⟨tight, sp, six, unpaid, out, uncrossed⟩ := hit
  have off : ¬Checked h := fun yes => out (Or.inl (Or.inl (Or.inl yes)))
  have tight' : Tight (ShieldPlus A) Kept' h := by
    rcases tight with ⟨even,base|inc⟩|five
    · exact Or.inl ⟨even,Or.inl base⟩
    · exact (off (safe_checked inc)).elim
    · exact Or.inr five
  refine ⟨tight',sp,six,fun paid => unpaid ?_,out,fun cross => uncrossed ?_⟩
  · exact discount_carry_paid (A:=A) (C:=Safe) (L:=L) (fun _ h => subset_safe ok h)
      (fun _ h => safe_checked h) off paid
  · exact discount_carry_swapped (A:=A) (C:=Safe) (L:=L) (fun _ h => subset_safe ok h)
      (fun _ h => safe_checked h) off cross

#print axioms safe_iff
#print axioms reachable_iff
#print axioms residual_subset
#print axioms lift_purchases

end CollatzConjecture.Row314D7Kernel
