import Collatz.Community.Ledger.Row314BatchCallerAvoid
import Collatz.Community.Ledger.Row314BatchSeedCriterion
import Collatz.Community.Ledger.Row314CrossedFamilyPurchases
import Collatz.Community.Ledger.Row314WideShieldPurchases

namespace CollatzConjecture.Row314WideBatchFrontier

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

open Row314CommonRank (parent Guard Below Paid)
open Row314BatchPointed (weight Callback Discounted)
open Row314CrossedFamilyPurchases (index physical callback_purchase)
open Row314BatchCrossedShield (buyer)
open Row314CrossedCarryCore (Risk)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem unmarked (u : ℕ) : ¬Discounted (buyer u) := by
  have eq : buyer u=82+576*(1857434765+9663676416*u) := by
    change 1069882424722+5566277615616*u=_
    omega
  rw [eq]
  apply Row314BatchCallerAvoid.of_cofactor
  omega

/-- Every active caller on the physical progression outside the single
unmatched cheap gate has a strictly cheaper crossed comparison at Batch weight. -/
theorem cover {u : ℕ} (cb : Callback (index u)) (safe : ¬Risk u)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : Below weight P (parent (index u))) : Q P (parent (index u)) := by
  rw [physical] at below ⊢
  exact Original54CrossedRank.buy inv (callback_purchase cb safe (unmarked u)) below

theorem wide_unmarked (t : ℕ) : ¬Discounted (Row314CrossedBinaryBook.buyer t) := by
  have eq : Row314CrossedBinaryBook.buyer t=82+576*(649475213+1207959552*t) := by
    simp only [Row314CrossedBinaryBook.buyer,Row314CrossedBinaryBook.p]; omega
  rw [eq]; apply Row314BatchCallerAvoid.of_cofactor; omega

def Covered (h : ℕ) : Prop :=
  ∃ t, h=Row314BatchBinaryCrossedPurchases.index t ∧
    Row314WideShieldPurchases.Crossed t ∧ ¬Row314WideCarryTransfer.Risk t

theorem risk_on_narrow (u : ℕ) : Row314WideCarryTransfer.Risk (1+8*u) ↔ Risk u := by
  constructor
  · rintro ⟨z,eq,cheap⟩
    refine ⟨z/8,by omega,?_⟩
    have addr : 837776818+859963392*(z/8)=85308850+107495424*z := by omega
    rwa [addr]
  · rintro ⟨z,eq,cheap⟩
    refine ⟨7+8*z,by omega,?_⟩
    have addr : 85308850+107495424*(7+8*z)=837776818+859963392*z := by omega
    rwa [addr]

theorem narrow_covered {u} (safe : ¬Risk u) : Covered (index u) := by
  refine ⟨1+8*u,?_,?_,fun risk => safe ((risk_on_narrow u).mp risk)⟩
  · unfold index Row314BatchBinaryCrossedPurchases.index; omega
  · apply Row314WideShieldPurchases.crossed_of_book
    refine ⟨⟨1,3⟩,List.Mem.head _,?_⟩
    change (1+8*u)%8=1; omega

theorem covered {h : ℕ} (hit : Covered h) (cb : Callback h) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (below : Below weight P (parent h)) : Q P (parent h) := by
  obtain ⟨t,rfl,cell,safe⟩ := hit
  rw [Row314BatchBinaryCrossedPurchases.physical] at below ⊢
  exact Original54CrossedRank.buy inv (Row314WideShieldPurchases.callback_purchase cb cell safe (wide_unmarked t)) below

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Covered h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    Row314BatchSeedCriterion.Remaining P ↔ Remaining P := by
  constructor
  · intro old h guard cb unpaid unseeded _ below
    exact old h guard cb unpaid unseeded below
  · intro rest h guard cb unpaid unseeded below
    by_cases hit : Covered h
    · exact covered hit cb inv below
    · exact rest h guard cb unpaid unseeded hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchSeedCriterion.open_steps_iff.trans (remaining_iff invariant)

#print axioms unmarked
#print axioms covered
#print axioms narrow_covered
#print axioms open_steps_iff
end CollatzConjecture.Row314WideBatchFrontier
