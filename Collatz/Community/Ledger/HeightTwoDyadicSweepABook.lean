import Collatz.Community.Ledger.HeightTwoDyadicClassBook
import Collatz.Community.Ledger.HeightTwoDyadicSweepAPages0
import Collatz.Community.Ledger.HeightTwoDyadicSweepAPages1
import Collatz.Community.Ledger.HeightTwoDyadicSweepAPages2
/-! # Dyadic split books for whole classes `q mod 2187` at row-314 height two

Each page `(r, leaves)` partitions the class `q % 2187 = r` of the literal row-314 height-two
caller `HeightTwoLiteralPrice.parent q = 946 + 1152 q` into leaves of period `2187 * 2^m`
(`m ≤ 12`); every leaf is a `HeightTwoChainKernel` chain of ordinary donors priced termwise
below the caller, so `HeightTwoChainKernel.pay` buys `Q P (parent q)` at the original price.
-/

namespace CollatzConjecture.HeightTwoDyadicSweepABook
open Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open ThreeHeightSixGateCertificates (Leaf value)
open HeightTwoChainKernel (valid source source_at)
open HeightTwoDyadicSweepKernel
open private pay_covered from Collatz.Community.Ledger.HeightTwoDyadic625Book
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

def pages : List (ℕ × List Leaf) := HeightTwoDyadicSweepAPages0.pages ++ HeightTwoDyadicSweepAPages1.pages ++ HeightTwoDyadicSweepAPages2.pages

theorem pages_ok : pages.all good = true := by
  simp only [pages, List.all_append, HeightTwoDyadicSweepAPages0.pages_ok, HeightTwoDyadicSweepAPages1.pages_ok, HeightTwoDyadicSweepAPages2.pages_ok, Bool.and_self]

def accepts (q : ℕ) : Bool := acceptsIn pages q

/-- The ternary classes `q % 2187` closed by this book. -/
def R : List ℕ := pages.map fun p => p.1

theorem R_eq : R = [19, 52, 132, 144, 222, 241, 244, 255, 262, 272, 301, 324, 354, 393, 401, 416, 418, 439, 462, 465, 477, 544, 547, 572, 581, 610, 615, 654, 691, 715, 730, 781, 835, 860, 951, 986, 999, 1001, 1028, 1073, 1083, 1095, 1130, 1145, 1147, 1225, 1228, 1231, 1244, 1275, 1298, 1354, 1390, 1401, 1420, 1459, 1463, 1501, 1510, 1539, 1589, 1602, 1775, 1782, 1812, 1823, 1851, 1859, 1874, 1876, 1890, 1897, 1920, 1935, 1936, 1945, 1965, 1984, 2068, 2112, 2149, 2180] := by decide +kernel

theorem accepts_class (q : ℕ) (h : q % 2187 ∈ R) : accepts q = true := by
  obtain ⟨p, mem, e⟩ := List.mem_map.mp h
  exact List.any_eq_true.mpr ⟨p, mem, decide_eq_true e.symm⟩

def covered (b : ℕ) : Bool := decide (b % 1152 = 946) && accepts (b / 1152)

theorem covered_parent (q : ℕ) : covered (HeightTwoLiteralPrice.parent q) = accepts q := by
  unfold covered HeightTwoLiteralPrice.parent
  have rem : (946 + 1152 * q) % 1152 = 946 := by omega
  have quo : (946 + 1152 * q) / 1152 = q := by omega
  simp only [rem, quo, decide_true, Bool.true_and]

theorem pay_covered' {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) (hit : covered b = true) : Q P b := by
  obtain ⟨physical, hit⟩ := Bool.and_eq_true_iff.mp hit
  have rem : b % 1152 = 946 := of_decide_eq_true physical
  have addr : b = HeightTwoLiteralPrice.parent (b / 1152) := by
    unfold HeightTwoLiteralPrice.parent
    omega
  have hitq : acceptsIn pages (b / 1152) = true := hit
  have paid := pay_pages pages_ok inv hitq (addr ▸ below)
  rw [addr]
  exact paid

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q : ℕ}
    (hit : q % 2187 ∈ R)
    (below : TriplingAgreementBelowWith W P (HeightTwoLiteralPrice.parent q)) :
    Q P (HeightTwoLiteralPrice.parent q) :=
  pay_covered' inv below (by rw [covered_parent]; exact accepts_class q hit)

def root (b : ℕ) := covered b || HeightTwoDyadicClassBook.root b
def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

private theorem root_eq : root = fun x =>
    (covered x || (HeightTwoDyadicClassBook.covered x || (HeightTwoDyadic625Book.covered x || HeightTwoWideFrontier.extra x))) ||
      HeightTwoLargeFrontier.root x := by
  funext x
  simp only [root, HeightTwoDyadicClassBook.root, HeightTwoDyadic625Book.root, HeightTwoWideFrontier.root, Bool.or_assoc]

/-- The added root check works with any funded callback menu at this rank. -/
theorem extend {F : IndependentParentFrontier.Menu} (funded : IndependentParentFrontier.Refines
    ScaledResidualRecursion.frontier F) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d ∈ BoundedRepresentativePurchase.guarded root F ReverseTypedFrontier.size b, Q P d) := by
  rw [root_eq]
  exact HeightTwoLargeFrontier.extend funded inv
    (fun x => covered x || (HeightTwoDyadicClassBook.covered x || (HeightTwoDyadic625Book.covered x || HeightTwoWideFrontier.extra x)))
    fun _ _ below h => (Bool.or_eq_true_iff.mp h).elim (pay_covered' inv below)
      (fun h0 => (Bool.or_eq_true_iff.mp h0).elim (HeightTwoDyadicClassBook.pay_covered' inv below)
        (fun h1 => (Bool.or_eq_true_iff.mp h1).elim (pay_covered inv below)
          (fun h2 => (Bool.or_eq_true_iff.mp h2).elim (HeightTwoWideBook.pay inv below)
            (HeightTwoChainBook.pay inv below))))

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d ∈ frontier b, Q P d) :=
  extend (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
    (MixedSecondGuardedCriterion.refines _)) inv

theorem classes_empty (q : ℕ) (hit : q % 2187 ∈ R) :
    frontier (HeightTwoLiteralPrice.parent q) = ∅ := by
  simp [frontier, BoundedRepresentativePurchase.guarded, root, covered_parent,
    accepts_class q hit]

theorem subset (b : ℕ) : frontier b ⊆ HeightTwoDyadicClassBook.frontier b := by
  cases h : covered b <;>
    simp [frontier, HeightTwoDyadicClassBook.frontier, BoundedRepresentativePurchase.guarded,
      root, h]

#print axioms pages_ok
#print axioms R_eq
#print axioms pay
#print axioms criterion
#print axioms classes_empty
#print axioms subset

end CollatzConjecture.HeightTwoDyadicSweepABook
