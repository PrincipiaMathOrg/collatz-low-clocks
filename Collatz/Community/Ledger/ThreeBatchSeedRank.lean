import Collatz.Community.Ledger.Row314BatchSeedCriterion

namespace CollatzConjecture.ThreeBatchSeedRank

open ThreeLowPairRank (Q)
open Row314CommonRank (Guard Below Paid parent)
open Row314BatchPointed (Callback Discounted Residual)
open Row314TwoFamilyIndependentPointed (fee)
open ThreeRow224Closed (scale)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private extended_purchases from Collatz.Community.Ledger.Row314BatchPointed
open private oldPaid five from Collatz.Community.Ledger.Row314CostedPointed
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
open private retained from Collatz.Community.Ledger.ThreeLowPairRank
open private inherits from Collatz.Community.Ledger.ThreeRow224Price
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048
noncomputable local instance : DecidablePred Discounted := fun c => Classical.propDecidable (Discounted c)

noncomputable abbrev W := Row314BatchPointed.weight

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid W h → ¬Row314BatchSeedCriterion.Covered h →
    Below W P (parent h) → Q P (parent h)

/-- Tracker export of the existing Batch criterion. -/
theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔ Remaining P :=
  (Row314BatchPointed.criterion inv).trans (Row314BatchSeedCriterion.remaining_iff inv)

theorem remaining_height_one {h : ℕ} (hit : Callback h) :
    Row314OwnTwoLift.OwnOne (parent h) ∧ h%2=0 ∧ ¬4 ∣ (46+162*h) := by
  have own := Row314BatchPointed.only_height_one hit
  have row := own.1
  unfold parent at row
  exact ⟨own, by omega, by omega⟩

theorem seed_purchase {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (covered : Row314BatchSeedCriterion.Covered h) :
    Below W P (parent h) → Q P (parent h) := Row314BatchSeedCriterion.cover covered inv

private noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight scale

private theorem old_below {P : ℕ → Prop} {b : ℕ} (keep : ¬Discounted b) (below : Below W P b) :
    Below stock P b :=
  Row314OwnTwoLift.subset_old_below Row314CostlyTerminalLift.admissible
    (Nat.succ_pos _) (fun _ _ => positive _) keep below

private theorem prior {P : ℕ → Prop} {b : ℕ} (off : ¬(ThreeRow224Price.Live b ∧ b%288=82))
    (below : Below stock P b) : Below ThreeRow224Closed.weight P b :=
  ThreeRow314Price.below_preserved (Nat.lt_of_lt_of_le (positive 0) (tariff.bounded 0)) tariff.bounded off below

theorem row224 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    Below W P (244+288*k) → Q P (244+288*k) := by
  intro below
  apply ThreeRow224Closed.row224 inv k
  apply prior (by rintro ⟨_,row⟩; omega)
  apply old_below _ below
  intro hit
  have row := hit.1.1
  omega

theorem row303 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ) :
    Below W P (91+144*i) → Q P (91+144*i) := by
  intro below
  apply ThreeRow224Closed.row303 inv i
  apply prior (by rintro ⟨_,row⟩; omega)
  apply old_below _ below
  intro hit
  have row := hit.1.1
  omega

/-- The complete row-314 purchase at every own valuation at least two. -/
theorem row314_from_two {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (high : 4 ∣ 46+162*h) (below : Below W P (parent h)) : Q P (parent h) := by
  have notOne : ¬Row314OwnTwoLift.OwnOne (parent h) := by
    rintro ⟨row,_⟩
    unfold parent at row
    omega
  have keep : ¬Discounted (parent h) := fun hit => notOne hit.1
  have old := old_below keep below
  by_cases gd : Guard h
  · by_cases res : Residual h
    · have branch := (Row314CostedPointed.classify gd res).resolve_left notOne
      apply five inv branch
      intro c terminal own size
      by_cases small : stock c < stock (parent h)
      · obtain ⟨k,eq,_⟩ := ownOne_admissible c own
        exact old c (by rw [eq]; unfold parent; omega) (by rw [eq]; unfold parent; omega) small
      · exact Row314OwnTwoLift.subset_buy Row314CostlyTerminalLift.admissible
          (Nat.lt_succ_self Row314CostedPointed.cap) gd keep (positive _) below c
          ⟨own,h,gd,res,branch,terminal,Nat.le_of_not_gt small⟩ size
    · exact oldPaid inv tariff (extended_purchases inv) gd res old
  · have closed : ¬ThreeLowPairRank.Open (parent h) := by
      rintro (⟨j,e,_⟩ | ⟨j,e,_⟩ | ⟨j,e,guard⟩) <;> unfold parent at e
      · omega
      · omega
      · have eq : j=h := by omega
        exact gd (eq ▸ guard)
    have inactive : ¬ThreeRow224Price.Live (parent h) := fun live => closed live.1
    have base := prior (fun hit => inactive hit.1) old
    apply retained inv (Or.inr (Or.inr (by unfold parent; omega))) closed
    exact inherits (by decide +kernel : 0 < scale^4)
      (fun n => Nat.pow_le_pow_right (by decide : 0 < scale) (Row224FourHeights.grade_le n)) inactive base

theorem minimal_row_heights :
    (∀ k : ℕ, 2^3 ∣ 56+72*k) ∧ ¬(2^4 ∣ (56:ℕ)) ∧
    (∀ i : ℕ, 2^4 ∣ 272+432*i) ∧ ¬(2^5 ∣ (272:ℕ)) := by
  refine ⟨fun k => ?_, by decide, fun i => ?_, by decide⟩ <;> omega

#print axioms W
#print axioms residue_agreement_iff_remaining
#print axioms remaining_height_one
#print axioms seed_purchase
#print axioms row224
#print axioms row303
#print axioms row314_from_two
#print axioms minimal_row_heights
end CollatzConjecture.ThreeBatchSeedRank
