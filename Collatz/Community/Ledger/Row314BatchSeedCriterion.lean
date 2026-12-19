import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314PositiveSeedTable

namespace CollatzConjecture.Row314BatchSeedCriterion

open Row314CommonRank (parent Guard Below Paid)
open Row314BatchPointed (Callback Discounted weight)
open Row314TwoFamilyIndependentPointed (fee)
open Row314PositiveSeedNeighborhoods (Family Ready)
open Row314SeedLapDescent (buyer helper)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private loop_of_cycle live_shift from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods
open private forms from Collatz.Community.Ledger.Row314SeedLapDescent
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

private noncomputable local instance : DecidablePred Discounted := fun c => Classical.propDecidable (Discounted c)
private noncomputable abbrev rate := Row314OwnTwoLift.subsetFee Discounted fee Row314CostedPointed.K

private theorem bounds (x : ℕ) : 0<rate x ∧ rate x≤2^1137 := by
  have cap : fee x≤2^807 := (tariff.bounded x).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)
  have Kpos : 0<Row314CostedPointed.K := Nat.succ_pos _
  have Kcap : Row314CostedPointed.K≤2^330 := by decide +kernel
  unfold rate Row314OwnTwoLift.subsetFee
  split
  · exact ⟨by decide, by decide +kernel⟩
  · exact ⟨Nat.mul_pos Kpos (positive x),(Nat.mul_le_mul Kcap cap :
      Row314CostedPointed.K*fee x ≤ 2^330*2^807)⟩

private theorem actual {h : ℕ} (live : Live (parent h)) :
    weight (parent h) = rate (parent h)*parent h := by
  change ThreeRow314Price.weight _ rate _ _ = _
  exact ThreeRow314Price.at_open314 live (by unfold parent; omega)

def Covered (h : ℕ) : Prop := ∃ a j t : ℕ, Family a ∧ 3≤j ∧ parent a≤288*2^j ∧
  Ready a j ∧ h=a+2^(j+5480)*t

/-- Seed comparisons survive the change in which height-one donors are discounted. -/
theorem cover {h : ℕ} (hit : Covered h) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (below : Below weight P (parent h)) : Q P (parent h) := by
  obtain ⟨a,j,t,fam,hj,size,ready,rfl⟩ := hit
  rcases Nat.eq_zero_or_pos t with z|ht
  · simpa [z] using Row314PositiveSeedNeighborhoods.centre ready inv
  apply Row314CommonRank.pay inv _ below
  let r : ℕ := 2740
  change Paid weight (buyer a j r t)
  apply Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2)
  have clive : Live (parent (helper a j r t)) := live_shift fam hj _
  have blive : Live (parent (buyer a j r t)) := live_shift fam (by omega : 3≤j+2*r) _
  rw [actual clive,actual blive]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (bounds _).2)
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (bounds _).1)
  rw [(forms a j r t).1,(forms a j r t).2]
  let D := 288*2^j*t
  have head : parent a ≤ D := size.trans (Nat.le_mul_of_pos_right _ ht)
  have gap : 2^1137*(1+3^r) ≤ 4^r := by decide +kernel
  have base : 0<parent a := by unfold parent; omega
  change 2^1137*(parent a+3^r*D) < parent a+4^r*D
  calc
    2^1137*(parent a+3^r*D) ≤ 2^1137*(D+3^r*D) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right head _)
    _ = (2^1137*(1+3^r))*D := by rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    _ ≤ 4^r*D := Nat.mul_le_mul_right _ gap
    _ < parent a+4^r*D := by omega

/-- All 640 eligible seeds below 1024 give entire binary cylinders on the revised rank. -/
theorem covered_small {a : ℕ} (ha : a<1024) (fam : Row314PositiveSeedNeighborhoods.Family a)
    (t : ℕ) : Covered (a+2^5716*t) :=
  ⟨a,236,t,fam,by decide,by unfold parent; omega,
    Row314PositiveSeedTable.ready_table ⟨a,ha⟩ fam,rfl⟩

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Covered h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    Row314BatchPointed.Remaining P ↔ Remaining P := by
  constructor
  · intro all h safe callback unpaid _ below
    exact all h safe callback unpaid below
  · intro rest h safe callback unpaid below
    by_cases hit : Covered h
    · exact cover hit inv below
    · exact rest h safe callback unpaid hit below

theorem collatz_iff : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314BatchPointed.collatz_iff.trans (remaining_iff invariant)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchPointed.open_steps_iff.trans (remaining_iff invariant)

#print axioms covered_small
#print axioms cover
#print axioms collatz_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchSeedCriterion
