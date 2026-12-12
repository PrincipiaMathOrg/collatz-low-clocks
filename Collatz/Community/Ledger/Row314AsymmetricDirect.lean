import Collatz.Community.Ledger.Row314DirectShieldCrossings

namespace CollatzConjecture.Row314AsymmetricDirect

open Row314RepriceLower (DirectImages)
open Row314CommonRank (parent)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open Row314BatchPointed (Discounted weight)
open Original54CrossedRank (Swapped)
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private admissible from Collatz.Community.Ledger.Row314BatchQuarterTransport
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private join_eq from Collatz.Community.Ledger.Row314PublicPairedContacts
open private upper_value mod_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

structure Cell where
  buyer : TriplingLowerAffineForm
  helper : TriplingLowerAffineForm
  buyerLow : ℕ
  helperHigh : ℕ
  buyerHigh : ℕ
  helperLow : ℕ

def Cell.Valid (f : Cell) : Prop :=
  f.buyer.seed%576=82 ∧ f.buyer.stride%576=0 ∧ f.helper.seed%576=82 ∧ f.helper.stride%576=0 ∧
  0 < f.helper.seed ∧ f.helper.seed < f.buyer.seed ∧ f.helper.stride ≤ f.buyer.stride ∧
  f.buyer.Joins f.helper.upper f.buyerLow f.helperHigh ∧
  f.buyer.upper.Joins f.helper f.buyerHigh f.helperLow

instance (f : Cell) : Decidable f.Valid := by
  unfold Cell.Valid
  infer_instance

private theorem addr {f : TriplingLowerAffineForm} (hs : f.seed%576=82) (hd : f.stride%576=0) (v : ℕ) :
    f.value v%576=82 := by
  exact (mod_value f (Nat.dvd_of_mod_eq_zero hd) v).trans hs

private theorem live_of_phase {b : ℕ} (phase : b%576=82) : Live b := by
  have eq : b=parent (2*(b/576)) := by unfold parent; omega
  rw [eq]
  exact Row314OwnOneTwinVariableClock.own1_live (by omega)

theorem contacts {f : Cell} (ok : f.Valid) (v : ℕ) :
    shortcutStep^[f.buyerLow] (f.buyer.value v) = shortcutStep^[f.helperHigh] (9*f.helper.value v-1) ∧
    shortcutStep^[f.buyerHigh] (9*f.buyer.value v-1) = shortcutStep^[f.helperLow] (f.helper.value v) := by
  obtain ⟨_,_,_,_,pc,small,_,low,high⟩ := ok
  have lo := join_eq low v
  have hi := join_eq high v
  rw [upper_value pc] at lo
  rw [upper_value (pc.trans small)] at hi
  exact ⟨lo,hi⟩

theorem comparison {f : Cell} (ok : f.Valid) (v : ℕ) {W : ℕ → ℕ}
    (price : W (f.helper.value v) < W (f.buyer.value v)) : Swapped W (f.buyer.value v) := by
  have p := addr ok.2.2.1 ok.2.2.2.1 v
  have geom := contacts ok v
  refine ⟨f.helper.value v,f.buyerHigh,f.helperLow,f.buyerLow,f.helperHigh,?_,by omega,price,geom.2,geom.1⟩
  change 0 < f.helper.seed+f.helper.stride*v
  have hp := ok.2.2.2.2.1
  omega

theorem promoted_order {f : Cell} (ok : f.Valid) (v : ℕ)
    (helper : DirectImages (f.helper.value v)) (E : ℕ → Prop) (L : ℕ) :
    Row314MiddleRaise.weight E L (f.helper.value v) < Row314MiddleRaise.weight E L (f.buyer.value v) := by
  obtain ⟨bp,bd,cp,cd,_,small,slopes,_,_⟩ := ok
  have b := addr bp bd v
  have c := addr cp cd v
  apply Row314CrossedH1Circuits.ownOne_shield_weight_lt E L b c (live_of_phase b) (live_of_phase c)
    (Row314CarrySixShield.direct helper)
  change f.helper.seed+f.helper.stride*v < f.buyer.seed+f.buyer.stride*v
  have cmp := Nat.mul_le_mul_right v slopes
  omega

theorem purchase_promoted {f : Cell} (ok : f.Valid) (v : ℕ)
    (helper : DirectImages (f.helper.value v)) (E : ℕ → Prop) (L : ℕ) :
    Swapped (Row314MiddleRaise.weight E L) (f.buyer.value v) :=
  comparison ok v (promoted_order ok v helper E L)

private noncomputable local instance : DecidablePred Discounted :=
  fun b => Classical.propDecidable (Discounted b)

theorem purchase_batch {f : Cell} (ok : f.Valid) (v : ℕ)
    (helper : DirectImages (f.helper.value v)) (unmarked : ¬Discounted (f.buyer.value v)) :
    Swapped weight (f.buyer.value v) := by
  have old := promoted_order ok v helper (fun _ => False) scale
  rw [empty_promotion] at old
  exact comparison ok v (Row314UnmarkedPurchases.strict_at_unmarked admissible (Nat.succ_pos _)
    (fun h _ => positive (parent h)) unmarked _ old)

def zeroCell : Cell := ⟨⟨99038781586,2821109907456⟩,⟨82439231698,2348273369088⟩,2,16,16,30⟩
def oneCell : Cell := ⟨⟨1039408750738,2821109907456⟩,⟨865197021394,2348273369088⟩,2,16,16,30⟩
def sixCell : Cell := ⟨⟨192874882457746,228509902503936⟩,⟨160547786119378,190210142896128⟩,2,16,16,30⟩

theorem zero_valid : zeroCell.Valid := by decide +kernel
theorem one_valid : oneCell.Valid := by decide +kernel
theorem six_valid : sixCell.Valid := by decide +kernel

theorem zero_helper (v : ℕ) : DirectImages (zeroCell.helper.value v) := by
  convert DirectImages.ray0 (574+16384*v) using 1 <;>
    simp only [zeroCell,TriplingLowerAffineForm.value] <;> omega

theorem one_helper (v : ℕ) : DirectImages (oneCell.helper.value v) := by
  convert DirectImages.ray1 (6035+16384*v) using 1 <;>
    simp only [oneCell,TriplingLowerAffineForm.value] <;> omega

theorem six_helper (v : ℕ) : DirectImages (sixCell.helper.value v) := by
  convert DirectImages.ray6 (13827+16384*v) using 1 <;>
    simp only [sixCell,TriplingLowerAffineForm.value] <;> omega

inductive Named : Cell → Prop where
  | zero : Named zeroCell
  | one : Named oneCell
  | six : Named sixCell

theorem named_valid {f : Cell} : Named f → f.Valid
  | .zero => zero_valid
  | .one => one_valid
  | .six => six_valid

theorem named_helper {f : Cell} (hit : Named f) (v : ℕ) : DirectImages (f.helper.value v) := by
  cases hit with
  | zero => exact zero_helper v
  | one => exact one_helper v
  | six => exact six_helper v

theorem named_promoted {f : Cell} (hit : Named f) (v : ℕ) (E : ℕ → Prop) (L : ℕ) :
    Swapped (Row314MiddleRaise.weight E L) (f.buyer.value v) :=
  purchase_promoted (named_valid hit) v (named_helper hit v) E L

theorem named_batch {f : Cell} (hit : Named f) (v : ℕ) (unmarked : ¬Discounted (f.buyer.value v)) :
    Swapped weight (f.buyer.value v) :=
  purchase_batch (named_valid hit) v (named_helper hit v) unmarked

#print axioms zero_valid
#print axioms one_valid
#print axioms six_valid
#print axioms named_promoted
#print axioms named_batch
end CollatzConjecture.Row314AsymmetricDirect
