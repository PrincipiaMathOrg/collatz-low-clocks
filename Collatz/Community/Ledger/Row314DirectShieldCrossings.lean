import Collatz.Community.Ledger.Row314BatchQuarterTransport
import Collatz.Community.Ledger.Row314CrossedH1Circuits
import Collatz.Community.Ledger.Row314PublicPairedContacts

namespace CollatzConjecture.Row314DirectShieldCrossings

set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

open Row314RepriceLower (DirectImages)
open Row314CommonRank (parent)
open Row314BatchPointed (Discounted weight)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open Original54CrossedRank (Swapped)
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private admissible from Collatz.Community.Ledger.Row314BatchQuarterTransport
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private join_eq from Collatz.Community.Ledger.Row314PublicPairedContacts
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

inductive Root where
  | row6 | row29 | row31 | row35 | row40

def Root.seed : Root → ℕ
  | .row6 => 2572170377
  | .row29 => 556006187849
  | .row31 => 693864571721
  | .row35 => 889554019145
  | .row40 => 3002641098953

def Root.stride : Root → ℕ
  | .row6 => 1289945088
  | .row29 => 330225942528
  | .row31 => 587068342272
  | .row35 => 587068342272
  | .row40 => 2348273369088

abbrev Root.p (f : Root) (v : ℕ) := f.seed+f.stride*v
abbrev Root.buyer (f : Root) (v : ℕ) := 9*f.p v+1
abbrev Root.helper (f : Root) (v : ℕ) := 2*f.p v

theorem images (f : Root) (v : ℕ) : DirectImages (f.buyer v) ∧ DirectImages (f.helper v) := by
  cases f <;> constructor
  · convert DirectImages.ray6 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray5 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray29 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray17 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray31 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray18 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray35 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray23 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray40 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega
  · convert DirectImages.ray30 v using 1 <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega

private theorem phase (f : Root) (v : ℕ) : f.buyer v%576=82 ∧ f.helper v%576=82 := by
  cases f <;> simp only [Root.buyer,Root.helper,Root.p,Root.seed,Root.stride] <;> omega

private theorem pos (f : Root) (v : ℕ) : 0 < f.p v := by
  cases f <;> simp only [Root.p,Root.seed,Root.stride] <;> omega

private theorem goal_live {b : ℕ} (phase : b%576=82) : Live b := by
  have eq : b=parent (2*(b/576)) := by unfold parent; omega
  rw [eq]
  exact Row314OwnOneTwinVariableClock.own1_live (by omega)

theorem promotion_order (f : Root) (v : ℕ) (E : ℕ → Prop) (L : ℕ) :
    Row314MiddleRaise.weight E L (f.helper v) < Row314MiddleRaise.weight E L (f.buyer v) := by
  obtain ⟨bp,cp⟩ := phase f v
  exact Row314CrossedH1Circuits.ownOne_shield_weight_lt E L bp cp (goal_live bp) (goal_live cp)
    (Row314CarrySixShield.direct (images f v).2) (by simp only [Root.buyer,Root.helper]; omega)

private noncomputable local instance : DecidablePred Discounted :=
  fun b => Classical.propDecidable (Discounted b)

theorem batch_order (f : Root) (v : ℕ) (unmarked : ¬Discounted (f.buyer v)) :
    weight (f.helper v) < weight (f.buyer v) := by
  have old := promotion_order f v (fun _ => False) scale
  rw [empty_promotion] at old
  exact Row314UnmarkedPurchases.strict_at_unmarked admissible (Nat.succ_pos _)
    (fun h _ => positive (parent h)) unmarked _ old

def formB (f : Root) (r k : ℕ) : TriplingLowerAffineForm :=
  ⟨f.buyer r,9*f.stride*2^k⟩

def formC (f : Root) (r k : ℕ) : TriplingLowerAffineForm :=
  ⟨f.helper r,2*f.stride*2^k⟩

def Certified (f : Root) (r k j : ℕ) : Prop :=
  (formB f r k).upper.Joins (formC f r k) j (j+1) ∧
  (formB f r k).Joins (formC f r k).upper j (j+1)

instance (f : Root) (r k j : ℕ) : Decidable (Certified f r k j) := by
  unfold Certified
  infer_instance

theorem contacts {f : Root} {r k j : ℕ} (ok : Certified f r k j) (z : ℕ) :
    shortcutStep^[j] (9*f.buyer (r+2^k*z)-1) = shortcutStep^[j+1] (f.helper (r+2^k*z)) ∧
    shortcutStep^[j] (f.buyer (r+2^k*z)) = shortcutStep^[j+1] (9*f.helper (r+2^k*z)-1) := by
  have eb : (formB f r k).value z=f.buyer (r+2^k*z) := by
    simp only [formB,TriplingLowerAffineForm.value,Root.buyer,Root.p]; ring
  have ec : (formC f r k).value z=f.helper (r+2^k*z) := by
    simp only [formC,TriplingLowerAffineForm.value,Root.helper,Root.p]; ring
  have pb : 0 < (formB f r k).seed := by change 0 < 9*f.p r+1; omega
  have pc : 0 < (formC f r k).seed := by change 0 < 2*f.p r; have h := pos f r; omega
  have hi := join_eq ok.1 z
  have lo := join_eq ok.2 z
  rw [upper_value pb,eb,ec] at hi
  rw [upper_value pc,eb,ec] at lo
  exact ⟨hi,lo⟩

theorem purchase {f : Root} {r k j : ℕ} (ok : Certified f r k j) (z : ℕ) {W : ℕ → ℕ}
    (price : W (f.helper (r+2^k*z)) < W (f.buyer (r+2^k*z))) : Swapped W (f.buyer (r+2^k*z)) := by
  have h := contacts ok z
  have cp := (phase f (r+2^k*z)).2
  have positive := pos f (r+2^k*z)
  refine ⟨f.helper (r+2^k*z),j,j+1,j,j+1,?_,by omega,price,h.1,h.2⟩
  simp only [Root.helper]; omega

theorem purchase_promoted {f : Root} {r k j : ℕ} (ok : Certified f r k j) (z : ℕ)
    (E : ℕ → Prop) (L : ℕ) : Swapped (Row314MiddleRaise.weight E L) (f.buyer (r+2^k*z)) :=
  purchase ok z (promotion_order f _ E L)

theorem purchase_batch {f : Root} {r k j : ℕ} (ok : Certified f r k j) (z : ℕ)
    (unmarked : ¬Discounted (f.buyer (r+2^k*z))) : Swapped weight (f.buyer (r+2^k*z)) :=
  purchase ok z (batch_order f _ unmarked)

theorem row6_cell : Certified .row6 203 11 27 := by decide +kernel
theorem row29_cell : Certified .row29 652 12 36 := by decide +kernel
theorem row31_cell : Certified .row31 44 10 38 := by decide +kernel
theorem row35_cell : Certified .row35 3536 12 40 := by decide +kernel
theorem row40_cell : Certified .row40 1560 12 42 := by decide +kernel

#print axioms row6_cell
#print axioms row40_cell
#print axioms purchase_promoted
#print axioms purchase_batch
end CollatzConjecture.Row314DirectShieldCrossings
