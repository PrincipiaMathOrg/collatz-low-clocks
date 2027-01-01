import Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314PointedSeedCriterion

open Row314CommonRank (parent Below Paid Guard)
open Row314PositiveSeedNeighborhoods (Family Ready)
open Row314TwoFamilyIndependentPointed (fee Keep weight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314SeedLapDescent (buyer helper)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private loop_of_cycle live_shift from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

private noncomputable abbrev marked := Row314CostedPointed.Discounted
  Row314FootRank.high fee Shield Keep Checked
private noncomputable local instance : DecidablePred marked := fun c => Classical.propDecidable (marked c)
private noncomputable abbrev rate := Row314OwnTwoLift.subsetFee marked fee Row314CostedPointed.K

private theorem bounds (x : ℕ) : 0<rate x ∧ rate x≤2^1137 := by
  have prior := Row314TwoFamilyPrice.protected_tariff
    Row314TwoFamilyIndependentFootprints.CheapSix Shield Row314LocalizedFootprints.LowDonors
    Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
  have cap : fee x≤2^807 := (prior.bounded x).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)
  have pos : 0<fee x := Row314TwoFamilyPrice.positive _ _ _ _ _ x
  have Kpos : 0<Row314CostedPointed.K := Nat.succ_pos _
  have Kcap : Row314CostedPointed.K≤2^330 := by decide +kernel
  unfold rate Row314OwnTwoLift.subsetFee
  split
  · exact ⟨by decide, by decide +kernel⟩
  · exact ⟨Nat.mul_pos Kpos pos,(Nat.mul_le_mul Kcap cap :
      Row314CostedPointed.K*fee x ≤ 2^330*2^807)⟩

private theorem actual {h : ℕ} (live : Live (parent h)) :
    weight (parent h) = rate (parent h)*parent h := by
  change ThreeRow314Price.weight _ rate _ _ = _
  exact ThreeRow314Price.at_open314 live (by unfold parent; omega)

def Covered (h : ℕ) : Prop := ∃ a j t : ℕ, Family a ∧ 3≤j ∧ parent a≤288*2^j ∧
  Ready a j ∧ h=a+2^(j+6828)*t

theorem cover {h : ℕ} (hit : Covered h) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (below : Below weight P (parent h)) : Q P (parent h) := by
  obtain ⟨a,j,t,fam,hj,size,ready,rfl⟩ := hit
  rcases Nat.eq_zero_or_pos t with z|ht
  · simpa [z] using Row314PositiveSeedNeighborhoods.centre ready inv
  apply Row314CommonRank.pay inv _ below
  let r : ℕ := 3414
  change Paid weight (buyer a j r t)
  apply Row314SeedLapDescent.bounded a j 1137 t ht size (loop_of_cycle ready.1)
    (loop_of_cycle ready.2) weight r rfl
  · unfold buyer
    rw [actual (live_shift fam (by omega : 3≤j+2*r) t)]
    exact Nat.le_mul_of_pos_left _ (bounds _).1
  · unfold helper
    rw [actual (live_shift fam hj (3^r*t))]
    exact Nat.mul_le_mul_right _ (bounds _).2

/-- An exact single-rank remaining callback, with positive seed neighborhoods
removed even when the buyer was discounted by the selected DAG. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Row314CostlyTerminalLift.Callback
    (Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Checked) marked h →
    ¬Paid weight h → ¬Covered h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    Row314TwoFamilyIndependentPointed.Remaining P ↔ Remaining P := by
  constructor
  · intro all h guard callback unpaid _ below
    exact all h guard callback unpaid below
  · intro rest h guard callback unpaid below
    by_cases hit : Covered h
    · exact cover hit inv below
    · exact rest h guard callback unpaid hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314TwoFamilyIndependentPointed.open_steps_iff.trans (remaining_iff invariant)

theorem collatz_iff : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314TwoFamilyIndependentPointed.collatz_iff.trans (remaining_iff invariant)

#print axioms cover
#print axioms open_steps_iff
#print axioms collatz_iff
end CollatzConjecture.Row314PointedSeedCriterion
