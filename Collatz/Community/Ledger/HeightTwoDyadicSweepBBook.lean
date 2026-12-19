import Collatz.Community.Ledger.HeightTwoDyadicSweepABook
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages0
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages1
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages2
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages3
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages4
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages5
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages6
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages7
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages8
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages9
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages10
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages11
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages12
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages13
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages14
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages15
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages16
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages17
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages18
import Collatz.Community.Ledger.HeightTwoDyadicSweepBPages19
/-! # Dyadic split books for whole classes `q mod 2187` at row-314 height two

Each page `(r, leaves)` partitions the class `q % 2187 = r` of the literal row-314 height-two
caller `HeightTwoLiteralPrice.parent q = 946 + 1152 q` into leaves of period `2187 * 2^m`
(`m ≤ 12`); every leaf is a `HeightTwoChainKernel` chain of ordinary donors priced termwise
below the caller, so `HeightTwoChainKernel.pay` buys `Q P (parent q)` at the original price.
-/

namespace CollatzConjecture.HeightTwoDyadicSweepBBook
open Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open ThreeHeightSixGateCertificates (Leaf value)
open HeightTwoChainKernel (valid source source_at)
open HeightTwoDyadicSweepKernel
open private pay_covered from Collatz.Community.Ledger.HeightTwoDyadic625Book
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

def pages : List (ℕ × List Leaf) := HeightTwoDyadicSweepBPages0.pages ++ HeightTwoDyadicSweepBPages1.pages ++ HeightTwoDyadicSweepBPages2.pages ++ HeightTwoDyadicSweepBPages3.pages ++ HeightTwoDyadicSweepBPages4.pages ++ HeightTwoDyadicSweepBPages5.pages ++ HeightTwoDyadicSweepBPages6.pages ++ HeightTwoDyadicSweepBPages7.pages ++ HeightTwoDyadicSweepBPages8.pages ++ HeightTwoDyadicSweepBPages9.pages ++ HeightTwoDyadicSweepBPages10.pages ++ HeightTwoDyadicSweepBPages11.pages ++ HeightTwoDyadicSweepBPages12.pages ++ HeightTwoDyadicSweepBPages13.pages ++ HeightTwoDyadicSweepBPages14.pages ++ HeightTwoDyadicSweepBPages15.pages ++ HeightTwoDyadicSweepBPages16.pages ++ HeightTwoDyadicSweepBPages17.pages ++ HeightTwoDyadicSweepBPages18.pages ++ HeightTwoDyadicSweepBPages19.pages

theorem pages_ok : pages.all good = true := by
  simp only [pages, List.all_append, HeightTwoDyadicSweepBPages0.pages_ok, HeightTwoDyadicSweepBPages1.pages_ok, HeightTwoDyadicSweepBPages2.pages_ok, HeightTwoDyadicSweepBPages3.pages_ok, HeightTwoDyadicSweepBPages4.pages_ok, HeightTwoDyadicSweepBPages5.pages_ok, HeightTwoDyadicSweepBPages6.pages_ok, HeightTwoDyadicSweepBPages7.pages_ok, HeightTwoDyadicSweepBPages8.pages_ok, HeightTwoDyadicSweepBPages9.pages_ok, HeightTwoDyadicSweepBPages10.pages_ok, HeightTwoDyadicSweepBPages11.pages_ok, HeightTwoDyadicSweepBPages12.pages_ok, HeightTwoDyadicSweepBPages13.pages_ok, HeightTwoDyadicSweepBPages14.pages_ok, HeightTwoDyadicSweepBPages15.pages_ok, HeightTwoDyadicSweepBPages16.pages_ok, HeightTwoDyadicSweepBPages17.pages_ok, HeightTwoDyadicSweepBPages18.pages_ok, HeightTwoDyadicSweepBPages19.pages_ok, Bool.and_self]

def accepts (q : ℕ) : Bool := acceptsIn pages q

/-- The ternary classes `q % 2187` closed by this book. -/
def R : List ℕ := pages.map fun p => p.1

theorem R_eq : R = [0, 1, 6, 14, 16, 25, 34, 43, 70, 72, 74, 81, 94, 97, 102, 106, 112, 129, 131, 133, 178, 191, 196, 213, 257, 258, 268, 275, 284, 286, 295, 317, 322, 327, 331, 349, 352, 365, 376, 378, 382, 421, 432, 437, 448, 473, 480, 487, 500, 504, 505, 507, 509, 511, 516, 526, 529, 536, 543, 546, 554, 556, 558, 561, 567, 579, 592, 597, 601, 605, 623, 636, 637, 639, 649, 660, 680, 700, 729, 735, 736, 738, 743, 754, 772, 776, 780, 785, 799, 810, 815, 821, 841, 869, 871, 880, 892, 920, 921, 937, 942, 977, 987, 988, 991, 1002, 1009, 1014, 1015, 1026, 1046, 1049, 1056, 1060, 1069, 1078, 1081, 1087, 1094, 1096, 1111, 1116, 1135, 1144, 1150, 1161, 1166, 1168, 1175, 1176, 1177, 1191, 1202, 1216, 1229, 1234, 1249, 1255, 1262, 1265, 1287, 1301, 1302, 1310, 1312, 1321, 1334, 1337, 1342, 1348, 1352, 1357, 1362, 1368, 1393, 1414, 1422, 1429, 1435, 1438, 1464, 1472, 1488, 1528, 1544, 1546, 1560, 1563, 1564, 1570, 1572, 1581, 1587, 1591, 1597, 1621, 1642, 1649, 1654, 1663, 1666, 1670, 1671, 1672, 1680, 1681, 1692, 1716, 1717, 1720, 1726, 1730, 1731, 1738, 1741, 1753, 1755, 1769, 1771, 1798, 1805, 1807, 1809, 1810, 1838, 1840, 1852, 1864, 1875, 1882, 1895, 1906, 1923, 1931, 1938, 1944, 1950, 1953, 1958, 1962, 1963, 1987, 2004, 2016, 2019, 2023, 2029, 2030, 2031, 2039, 2059, 2063, 2077, 2081, 2083, 2094, 2097, 2107, 2110, 2122, 2135, 2136, 2138, 2158, 2164, 2167, 2178] := by decide +kernel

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

def root (b : ℕ) := covered b || HeightTwoDyadicSweepABook.root b
def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

private theorem root_eq : root = fun x =>
    (covered x || (HeightTwoDyadicSweepABook.covered x || (HeightTwoDyadicClassBook.covered x || (HeightTwoDyadic625Book.covered x || HeightTwoWideFrontier.extra x)))) ||
      HeightTwoLargeFrontier.root x := by
  funext x
  simp only [root, HeightTwoDyadicSweepABook.root, HeightTwoDyadicClassBook.root, HeightTwoDyadic625Book.root, HeightTwoWideFrontier.root, Bool.or_assoc]

/-- The added root check works with any funded callback menu at this rank. -/
theorem extend {F : IndependentParentFrontier.Menu} (funded : IndependentParentFrontier.Refines
    ScaledResidualRecursion.frontier F) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d ∈ BoundedRepresentativePurchase.guarded root F ReverseTypedFrontier.size b, Q P d) := by
  rw [root_eq]
  exact HeightTwoLargeFrontier.extend funded inv
    (fun x => covered x || (HeightTwoDyadicSweepABook.covered x || (HeightTwoDyadicClassBook.covered x || (HeightTwoDyadic625Book.covered x || HeightTwoWideFrontier.extra x))))
    fun _ _ below h => (Bool.or_eq_true_iff.mp h).elim (pay_covered' inv below)
      (fun hh => (Bool.or_eq_true_iff.mp hh).elim (HeightTwoDyadicSweepABook.pay_covered' inv below)
        (fun h0 => (Bool.or_eq_true_iff.mp h0).elim (HeightTwoDyadicClassBook.pay_covered' inv below)
        (fun h1 => (Bool.or_eq_true_iff.mp h1).elim (pay_covered inv below)
          (fun h2 => (Bool.or_eq_true_iff.mp h2).elim (HeightTwoWideBook.pay inv below)
            (HeightTwoChainBook.pay inv below)))))

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d ∈ frontier b, Q P d) :=
  extend (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
    (MixedSecondGuardedCriterion.refines _)) inv

theorem classes_empty (q : ℕ) (hit : q % 2187 ∈ R) :
    frontier (HeightTwoLiteralPrice.parent q) = ∅ := by
  simp [frontier, BoundedRepresentativePurchase.guarded, root, covered_parent,
    accepts_class q hit]

theorem subset (b : ℕ) : frontier b ⊆ HeightTwoDyadicSweepABook.frontier b := by
  cases h : covered b <;>
    simp [frontier, HeightTwoDyadicSweepABook.frontier, BoundedRepresentativePurchase.guarded,
      root, h]

#print axioms pages_ok
#print axioms R_eq
#print axioms pay
#print axioms criterion
#print axioms classes_empty
#print axioms subset

end CollatzConjecture.HeightTwoDyadicSweepBBook
