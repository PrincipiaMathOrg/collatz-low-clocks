import Collatz.Community.Ledger.DirectInteriorWalletPrice
import Collatz.Community.Ledger.Row314PairedSelectedEnvelope
import Collatz.Community.Ledger.Row314RebookedCrossedCells1533Fees
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Row314BatchQuarterTransport

/-!
Paired-owner stock test for direct Shield receivers.

@kelvinleung proposed the source comparison in n-10cfef8a8b and proved
the paired selector interface. We retain the graph parameter, fee limit
and stock order of the same actual buyer throughout. The final transfer
uses the Batch price. Any further omission still requires a stock path.
-/
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000

namespace CollatzConjecture.Row314DirectOwner

open FifthBatchPhysical (stock)
open Row314RepriceLower (DirectImages)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

abbrev receiver8 (u : ℕ) := 94931992018 + 77309411328*u
abbrev receiver11 (u : ℕ) := 161728380370 + 154618822656*u
abbrev receiver28 (u : ℕ) := 2399057815186 + 1391569403904*u
abbrev receiver30 (u : ℕ) := 6005282197906 + 4696546738176*u

theorem direct8 (u : ℕ) : DirectImages (receiver8 u) := .ray8 u
theorem direct11 (u : ℕ) : DirectImages (receiver11 u) := .ray11 u
theorem direct28 (u : ℕ) : DirectImages (receiver28 u) := .ray28 u
theorem direct30 (u : ℕ) : DirectImages (receiver30 u) := .ray30 u

/-- An own-one direct receipt belongs to the original Shield and keeps its
low stock fee. -/
theorem direct_stock {c : ℕ} (phase : c % 576 = 82) (direct : DirectImages c) :
    stock c = 2^30*c :=
  shield_stock phase (Row314CarrySixShield.direct direct)

theorem stock8 (u : ℕ) : stock (receiver8 u) = 2^30*receiver8 u :=
  direct_stock (by unfold receiver8; omega) (direct8 u)

theorem stock11 (u : ℕ) : stock (receiver11 u) = 2^30*receiver11 u :=
  direct_stock (by unfold receiver11; omega) (direct11 u)

theorem stock28 (u : ℕ) : stock (receiver28 u) = 2^30*receiver28 u :=
  direct_stock (by unfold receiver28; omega) (direct28 u)

theorem stock30 (u : ℕ) : stock (receiver30 u) = 2^30*receiver30 u :=
  direct_stock (by unfold receiver30; omega) (direct30 u)

end CollatzConjecture.Row314DirectOwner

namespace CollatzConjecture.Row314DirectOwner

open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)

set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

/-- Every non-Floor companion-five buyer has this lower bound at stock. -/
theorem buyer_lower {B t : ℕ} (shape : B = 2098 + 2304 * t)
    (offFloor : ¬Row314StratifiedPrice.Floor LowDonors B) :
    2^65 * B ≤ FifthBatchPhysical.stock B := by
  classical
  have five : B % 2304 = 2098 := by omega
  have live : ThreeRow224Price.Live B := shape.symm ▸ Original54CrossedRank.h2live t
  change 2^65 * B ≤ ThreeRow314Price.weight ThreeRow224Closed.scale
    (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade) _ B
  rw [ThreeRow314Price.at_open314 live (by omega)]
  apply Nat.mul_le_mul_right
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  by_cases raised : Row314OwnThreeFourFive.Raised B
  · have positive := Row314StratifiedPrice.positive LowDonors Donors grade B
    rw [Row314StratifiedPrice.at_protected grade raised, Row314FootRank.price, ite_eq_left raised] at positive ⊢
    exact Nat.le_trans (by decide : (2 : ℕ)^65 ≤ Row314FootRank.high)
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left positive))
  · exact Row314RebookedCrossedCells1533Fees.stratified_ge grade five raised offFloor

end CollatzConjecture.Row314DirectOwner

namespace CollatzConjecture.Row314DirectOwner

open DirectInteriorWalletPrice (Mark)
open FifthBatchPhysical (stock)
open Row314CommonRank (parent)
open Row314CompFiveData (header)
open Row314CompFiveGraph (Used)
open Row314CompFiveLocate (pick pick_spec)
open Row314PairedSelectedEnvelope (PairedAt paired_exact)
open Row314Selected (atN)
open ThreeHeightSixGateCertificates (value)

/-- Recover the selected claim at the physical owner of a marked terminal,
keeping the original stock comparison at that same owner. -/
theorem mark_owner {extra : ℕ → Prop} {c : ℕ} (hit : Mark extra c) :
    ∃ t z, pick t = some z ∧ header z.index = some z.claim ∧
      Used z.index z.parameter c ∧ value z.claim.form z.parameter = 2098+2304*t ∧
      c ≤ z.claim.fee*(2098+2304*t) ∧ stock (2098+2304*t) ≤ stock c := by
  obtain ⟨_,h,_,_,row,⟨z,picked,used,fit⟩,order⟩ := hit
  obtain ⟨w,found,head,physical,_⟩ := pick_spec (h/8)
  have same : w = z := Option.some.inj (found.symm.trans picked)
  subst w
  have chart : parent h = 2098+2304*(h/8) := by unfold parent; omega
  have ordered : stock (parent h) ≤ stock c := order
  rw [chart] at fit ordered
  exact ⟨h/8,z,picked,head,used,physical,fit,ordered⟩

/-- The paired envelope keeps the source parameter needed for the stock-order exclusion. -/
theorem mark_paired {extra : ℕ → Prop} {c : ℕ} (hit : Mark extra c) :
    ∃ t K, PairedAt (0,1) t c K ∧ c ≤ K*(2098+2304*t) ∧ stock (2098+2304*t) ≤ stock c := by
  obtain ⟨t,z,picked,_,used,_,fit,ordered⟩ := mark_owner hit
  exact ⟨t,z.claim.fee,(paired_exact (0,1) t c z.claim.fee).mpr
    ⟨t,z,by simp [atN],picked,used,rfl⟩,fit,ordered⟩

#print axioms mark_owner
#print axioms mark_paired
end CollatzConjecture.Row314DirectOwner

namespace CollatzConjecture.Row314DirectOwner

open DirectInteriorWalletPrice (Mark)
open Row314BatchAffordableForest (Edge Remaining)
open Row314BatchOrbitForest (Active)
open Row314BatchPointed (Discounted weight)
open Row314BatchQuarterTransport (stock)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open TriplingRankWall (Uniform)

/-- The Batch discount specializes the wallet mark to the Batch exclusions. -/
theorem batch_unmarked {b : ℕ} (clear : ∀ extra : ℕ → Prop, ¬Mark extra b) : ¬Discounted b :=
  clear Row314BatchPointed.Extra

/-- The original stock comparisons are available at the actual Batch buyer. -/
theorem stock_below {P : ℕ → Prop} {b : ℕ} (clear : ∀ extra : ℕ → Prop, ¬Mark extra b)
    (below : Below weight P b) : Below stock P b :=
  Row314BatchQuarterTransport.stock_below (batch_unmarked clear) below

/-- An original-stock path pays the same unmarked buyer in the affordable forest. -/
theorem omitted_at_stock {h : ℕ} (clear : ∀ extra : ℕ → Prop, ¬Mark extra (parent h))
    (pay : Uniform stock (parent h)) : ¬Edge h :=
  Row314BatchAffordableForest.omitted_at_stock (batch_unmarked clear) pay

/-- A family can be omitted once its active buyers have original-stock paths. -/
theorem forest_remaining_iff {ray : ℕ → Prop} {P : ℕ → Prop}
    (clear : ∀ b, ray b → ∀ extra : ℕ → Prop, ¬Mark extra b)
    (pay : ∀ h, ray (parent h) → Active h → Uniform stock (parent h)) :
    Remaining P ↔ ∀ h, Edge h → ¬ray (parent h) → Below weight P (parent h) → Q P (parent h) := by
  constructor
  · intro prior h edge _ below
    exact prior h edge below
  · intro rest h edge below
    have outside : ¬ray (parent h) := fun hit =>
      omitted_at_stock (clear (parent h) hit) (pay h hit edge.1) edge
    exact rest h edge outside below

theorem forest_open_steps_iff {ray : ℕ → Prop}
    (clear : ∀ b, ray b → ∀ extra : ℕ → Prop, ¬Mark extra b)
    (pay : ∀ h, ray (parent h) → Active h → Uniform stock (parent h)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Edge h → ¬ray (parent h) → Below weight ReachesOne (parent h) → Q ReachesOne (parent h) :=
  Row314BatchAffordableForest.open_steps_iff.trans (forest_remaining_iff clear pay)

end CollatzConjecture.Row314DirectOwner

namespace CollatzConjecture.Row314DirectOwner
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open FifthBatchPhysical (stock)
open DirectInteriorWalletPrice (Mark)
open Row314CompFiveLocate (pick)
open Row314CompFiveGraph (Used)

/-- The stock comparison is strict before any Batch scaling. -/
theorem strict_stock {t c : ℕ} (receiver : stock c = 2^30*c)
    (small : c < 2^35*(2098+2304*t)) (away : ¬Floor LowDonors (2098+2304*t)) :
    stock c < stock (2098+2304*t) := by
  rw [receiver]
  calc
    _ < 2^30 * (2^35 * (2098+2304*t)) := Nat.mul_lt_mul_of_pos_left small (by decide)
    _ = 2^65 * (2098+2304*t) := (Nat.mul_assoc (2^30) (2^35) _).symm
    _ ≤ _ := buyer_lower (t:=t) rfl away

/-- Sufficient pointwise test. The witness here is the selected source,
not an arbitrary buyer with an unrelated price. -/
theorem clear_of_pairs {c : ℕ} (receiver : stock c = 2^30*c)
    (ok : ∀ t z, pick t = some z → Used z.index z.parameter c →
      c < 2^35*(2098+2304*t) ∧ ¬Floor LowDonors (2098+2304*t))
    (extra : ℕ → Prop) : ¬Mark extra c := by
  intro hit
  obtain ⟨t,z,picked,_,used,_,_,order⟩ := mark_owner hit
  obtain ⟨small,away⟩ := ok t z picked used
  exact (Nat.not_le_of_lt (strict_stock receiver small away)) order

#print axioms direct_stock
#print axioms buyer_lower
#print axioms clear_of_pairs
#print axioms stock_below
#print axioms forest_open_steps_iff
end CollatzConjecture.Row314DirectOwner
