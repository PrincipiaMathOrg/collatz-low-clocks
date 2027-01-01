import Collatz.Community.Ledger.Row314CrossedRiskCarry
import Collatz.Community.Ledger.Row314CrossedRiskDonors
import Collatz.Community.Ledger.Row314CrossedCarryCore
import Collatz.Community.Ledger.Row314WideBatchFrontier

namespace CollatzConjecture.Row314CrossedRiskClasses

open Row314CrossedRiskCore (srcVal riskClasses InRiskClasses sixImages_miss)
open Row314CrossedRiskCarry (carrySix_miss)
open Row314CrossedRiskDonors (sixDonor_in_classes)
open Row314CommonRank (parent Guard Below Paid)
open Row314BatchPointed (weight Callback)
open Row314CrossedFamilyPurchases (index)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem cheapSix_implies_classes {z : ℕ}
    (cheap : Row314TwoFamilyIndependentFootprints.CheapSix (srcVal z)) : InRiskClasses z := by
  rcases cheap with donor | ⟨_, a, edge⟩ | img
  · exact sixDonor_in_classes donor
  · exact (carrySix_miss z a edge).elim
  · exact (sixImages_miss z img).elim

theorem risk_implies_classes {u : ℕ} (risk : Row314CrossedCarryCore.Risk u) :
    ∃ z, u = 710 + 729 * z ∧ InRiskClasses z := by
  obtain ⟨z, rfl, cheap⟩ := risk
  exact ⟨z, rfl, cheapSix_implies_classes cheap⟩

theorem not_risk_of_not_classes {u : ℕ}
    (safe : ∀ z, u = 710 + 729 * z → ¬ InRiskClasses z) :
    ¬ Row314CrossedCarryCore.Risk u := by
  intro risk
  obtain ⟨z, eq, hcls⟩ := risk_implies_classes risk
  exact safe z eq hcls

/-- Every active narrow-chart H1 caller outside the 21 explicit dyadic classes
on u = 710 + 729*z is paid at the literal Batch weight. -/
theorem narrow_complement_pay {u : ℕ} (cb : Callback (index u))
    (safe : ∀ z, u = 710 + 729 * z → ¬ InRiskClasses z)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (parent (index u))) : Q P (parent (index u)) :=
  Row314WideBatchFrontier.cover cb (not_risk_of_not_classes safe) inv below

theorem narrow_outside_risk_covered {u : ℕ}
    (safe : ∀ z, u = 710 + 729 * z → ¬ InRiskClasses z) :
    Row314WideBatchFrontier.Covered (index u) :=
  Row314WideBatchFrontier.narrow_covered (not_risk_of_not_classes safe)

/-- Complement purchase at `Row314MiddleRaise.weight E L` for arbitrary `E` and `L`. -/
theorem buyer_complement_purchase {u : ℕ}
    (sh : Row314TwoFamilyIndependentFootprints.Shield (Row314BatchCrossedShield.buyer u))
    (safe : ∀ z, u = 710 + 729 * z → ¬ InRiskClasses z) (E : ℕ → Prop) (L : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleRaise.weight E L) (Row314BatchCrossedShield.buyer u) :=
  Row314CrossedFamilyPurchases.buyer_purchase sh (not_risk_of_not_classes safe) E L

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314WideBatchFrontier.Covered h →
    (∀ u, h = index u → ∃ z, u = 710 + 729 * z ∧ InRiskClasses z) →
    Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Row314WideBatchFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro old h guard cb unpaid unseeded wide _ below
    exact old h guard cb unpaid unseeded wide below
  · intro rest h guard cb unpaid unseeded wide below
    by_cases onChart : ∃ u, h = index u
    · obtain ⟨u, rfl⟩ := onChart
      by_cases safe : ∀ z, u = 710 + 729 * z → ¬ InRiskClasses z
      · exact (wide (narrow_outside_risk_covered safe)).elim
      · have hrisk : ∃ z, u = 710 + 729 * z ∧ InRiskClasses z := by
          by_contra no
          apply safe
          intro z eq hz
          exact no ⟨z, eq, hz⟩
        exact rest (index u) guard cb unpaid unseeded wide (fun u' eq => by
          have hu : u' = u := by unfold index at eq; omega
          subst hu; exact hrisk) below
    · exact rest h guard cb unpaid unseeded wide (fun u eq => (onChart ⟨u, eq⟩).elim) below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314WideBatchFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms cheapSix_implies_classes
#print axioms risk_implies_classes
#print axioms not_risk_of_not_classes
#print axioms narrow_complement_pay
#print axioms buyer_complement_purchase
#print axioms open_steps_iff

end CollatzConjecture.Row314CrossedRiskClasses
