-- Community port of Collatz/Ledger/Row314BatchSquareFrontier.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314BatchRationalSquare
import Collatz.Community.Ledger.Row314RationalPositiveCycles
import Collatz.Community.Ledger.Row314PrimitiveJointFrontier

namespace CollatzConjecture.Row314BatchSquareFrontier

open Function

open Row314BatchRationalSquare (Covered)
open Row314BatchRationalReturns (Returns)
open Row314CommonRank (Guard Below parent)
open Row314CrossedFloorBatchCriterion (weight)
open Row314PrimitiveLeafCriterion (Unsupported)
open Row314FootRank (Foot)
open ThreeLowPairRank (Q)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- At the actual successor rank, positive nonempty cycles on both anchors
    suffice, independently of their entry clocks, periods and odd counts. -/
theorem positive_cycles {a stride d j k p r o s : ℕ} {v : ℤ}
    (positive : 0<d) (primeToSix : Nat.Coprime d 6)
    (lower : Returns d ((d:ℤ)*a+(stride:ℤ)*v) j p o)
    (upper : Returns d (9*((d:ℤ)*a+(stride:ℤ)*v)-d) k r s)
    (le : 0<(shortcutRationalNumeratorStep d)^[j] ((d:ℤ)*a+(stride:ℤ)*v))
    (ue : 0<(shortcutRationalNumeratorStep d)^[k] (9*((d:ℤ)*a+(stride:ℤ)*v)-d))
    (lp : 0<p) (up : 0<r)
    (apos : 0<a) (step : 0<stride) (ray : ∀ b, (a+stride*b)%576=82) :
    ∃ M u : ℕ, ∀ z : ℕ, Covered weight (a+stride*(u+2^M*z)) := by
  have hd : 0<(d:ℤ) := by exact_mod_cast positive
  obtain ⟨M,u,every⟩ := Row314BatchRationalSquare.cylinder positive primeToSix lower upper
    (Row314RationalPositiveCycles.eventual hd le lp lower)
    (Row314RationalPositiveCycles.eventual hd ue up upper) apos step ray
  exact ⟨M,u,fun z => every z Extra⟩

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) →
    ¬Row314BatchJointFrontier.Quarter (parent h) → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    (Foot (parent h) ∨ Unsupported (parent h)) → ¬Covered weight (parent h) →
    Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314PrimitiveJointFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro old h gd cb paid seed ray floor mixed quarter whole unsupported _ below
    exact old h gd cb paid seed ray floor mixed quarter whole unsupported below
  intro rest h gd cb paid seed ray floor mixed quarter whole unsupported below
  by_cases sq : Covered weight (parent h)
  · exact Row314BatchRationalSquare.pay inv sq below
  exact rest h gd cb paid seed ray floor mixed quarter whole unsupported sq below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314PrimitiveJointFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms positive_cycles
#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchSquareFrontier
