import Collatz.Community.Ledger.Row314CrossedFloorShieldCuts
import Collatz.Community.Ledger.Row314TwoDonorCuts

namespace CollatzConjecture.Row314BatchTwoDonorCatalogue
open Row314CommonRank (Below Guard Paid parent)
open Row314BatchRetainedShield (stock)
open Row314BatchPointed (weight)
open Row314BatchShieldCrossed (cost)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open ThreeLowPairRank (Q)
open TwoHelperCatalog (B D)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

/-- On every costed rank using the companion graph, the older extra excluded
congruence suffices for the entire first height-one catalogue caller. -/
theorem unmarked {s : ℕ} {rate : ℕ → ℕ} {F keep extra : ℕ → Prop} (t : ℕ) :
    ¬Row314CostedPointed.Discounted s rate F keep extra (B 1 t) := by
  rintro ⟨_,h,_,_,_,⟨z,_,used,_⟩,_⟩
  apply (Row314BatchTerminalGeometry.terminals Row314BatchTerminalProof.safe used).2
  change (47980069502283154+115422332637413376*t)%1019215872=238775698
  omega

/-- The final helper merges, so the two-helper catalogue path gives a stock
purchase with just its first helper. Both physical sites are in Shield. -/
theorem swapped (t : ℕ) : Original54CrossedRank.Swapped stock (B 1 t) := by
  have dr := (TwoHelperCatalogCarry.residues 1 t).1
  have sh := (TwoHelperCatalogCarry.donor_shields (R:=CheapSix) (fun _ h => Or.inl h) 1 t).1
  have one : B 1 t % 576 = 82 := by
    change (47980069502283154+115422332637413376*t)%576=82
    omega
  have cheap : stock (D 1 t) < stock (B 1 t) := by
    rw [show stock (D 1 t)=2^30*D 1 t from shield_stock dr sh,
      show stock (B 1 t)=2^30*B 1 t from shield_stock one (Row314TwoDonorCuts.caller_shield t)]
    change 2^30*(632549744414866+1521681143169024*t)<2^30*(47980069502283154+115422332637413376*t)
    omega
  exact Row314AssignedFreeMerger.one_donor (W:=stock) t cheap

/-- This payment is valid for every choice of the residual-owner predicate. -/
theorem pay {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : Below (cost extra) P (B 1 t)) : Q P (B 1 t) := by
  classical
  apply Original54CrossedRank.buy inv (swapped t)
  exact Row314OwnTwoLift.subset_old_below Row314CostlyTerminalLift.admissible
    (Nat.succ_pos _) (fun _ _ => positive _) (unmarked (extra:=extra) t) below

theorem only_row_one {h : ℕ} (one : parent h % 576 = 82) (hit : Row314TwoDonorCuts.Cut h) :
    ∃ t, parent h = B 1 t := by
  obtain ⟨i,_,t,eq⟩ := hit
  change parent h=B i t at eq
  by_cases row : i=1
  · exact ⟨t,row ▸ eq⟩
  · have five := (TwoHelperIndependentFloor.height_two row t).1
    rw [eq] at one
    omega

theorem catalogue_pay {extra P : ℕ → Prop} {h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (one : parent h % 576 = 82) (hit : Row314TwoDonorCuts.Cut h)
    (below : Below (cost extra) P (parent h)) : Q P (parent h) := by
  obtain ⟨t,eq⟩ := only_row_one one hit
  rw [eq] at below ⊢
  exact pay inv t below

/-- The earlier long and short three-Floor purchases occupy two even
subprogressions of the newly purchased full row. -/
theorem selected_subset {h : ℕ} (hit : Row314MiddleThreeFloorCuts.Selected h) :
    Row314TwoDonorCuts.Cut h := by
  rcases hit with ⟨z,rfl|rfl⟩
  · refine ⟨1,by decide,402+2^515*z,?_⟩
    change 82+288*(161276936769939098+(2^554*3^6)*z)=
      47980069502283154+115422332637413376*(402+2^515*z)
    omega
  · refine ⟨1,by decide,25356+2^502*z,?_⟩
    change 82+288*(10162141133415818906+(2^541*3^6)*z)=
      47980069502283154+115422332637413376*(25356+2^502*z)
    omega

def index (t : ℕ) := 166597463549594+400771988324352*t

theorem parent_index (t : ℕ) : parent (index t)=B 1 t := by
  change 82+288*(166597463549594+400771988324352*t)=47980069502283154+115422332637413376*t
  omega

theorem odd_new (u : ℕ) : Row314TwoDonorCuts.Cut (index (1+2*u)) ∧
    ¬Row314MiddleThreeFloorCuts.Selected (index (1+2*u)) ∧
    ¬Row314Cell28ThreeGates.Whole (index (1+2*u)) := by
  refine ⟨⟨1,by decide,1+2*u,parent_index _⟩,?_,?_⟩
  · rintro ⟨z,eq|eq⟩
    · unfold index Row314AssignedThreeFloor.index at eq; omega
    · unfold index Row314ShorterAssignedThreeFloor.index at eq; omega
  · rintro ⟨z,eq⟩
    unfold index Row314Cell28ThreeGates.index at eq
    omega

/-- At the publicly landed crossed-floor rank the retained option excludes the
stock purchase, while the marked option is impossible on this graph-free ray. -/
theorem successor_no_catalogue {h : ℕ} (hit : Row314TwoDonorCuts.Cut h) : ¬Callback h := by
  intro cb
  obtain ⟨t,eq⟩ := only_row_one (Row314CostedPointed.only_height_one cb).1 hit
  rcases cb with ⟨res,_⟩ | marked
  · apply res.2.2.2.2
    right; right
    obtain ⟨d,i,j,k,l,dp,dr,lt,up,low⟩ := swapped t
    refine ⟨d,dp,dr,?_,?_,?_⟩ <;> rw [eq]
    · exact lt
    · exact ⟨k,l,low⟩
    · exact ⟨i,j,up⟩
  · rw [eq] at marked
    exact unmarked t marked

/-- The complete two-donor catalogue replaces the older two selected
three-Floor subprogressions. The other previous cuts are kept. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Row314BatchPointed.Callback h → ¬Paid weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314Cell28ThreeGates.Whole h →
    ¬Row314TwoDonorCuts.Cut h → ¬Row314BatchSiblingCircuits.Cut (parent h) →
    ¬Row314BatchShieldCrossed.Cut h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BatchShieldCrossed.Remaining P ↔ Remaining P := by
  constructor
  · intro full h g cb np seed whole catalogue sibling crossed below
    exact full h g cb np seed whole (fun sel => catalogue (selected_subset sel)) sibling crossed below
  · intro residual h g cb np seed whole _ sibling crossed below
    by_cases hit : Row314TwoDonorCuts.Cut h
    · exact catalogue_pay (extra:=Row314BatchPointed.Extra) inv (Row314BatchPointed.only_height_one cb).1 hit below
    exact residual h g cb np seed whole hit sibling crossed below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchShieldCrossed.open_steps_iff.trans (remaining_iff invariant)

#print axioms swapped
#print axioms catalogue_pay
#print axioms selected_subset
#print axioms odd_new
#print axioms successor_no_catalogue
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchTwoDonorCatalogue
