import Collatz.Community.Ledger.Row314PairedFrontier

/-!
A failure of the implication at a fixed label retains Below. Such a failure is
unique even if no Source filters are specified. For a raw disagreement at a
Live caller, the analogous uniqueness requires a common ordinary component
and the nonempty interval hypothesis. Neither theorem supplies a payment.
-/

namespace CollatzConjecture.Row314SingleFailure
open Relation (EqvGen)
open Row314CommonRank (Below)
open Row314ResidualBuyerRank (Live rank live_facts)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (intervalCost)
open Row314FundedBasin (Path of_meets supports_iff_path)
open Row314CriticalTransfer (Valid Inv Active)
open Row314CriticalOriginal (old original_distinct)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8192

def Failure (P : ℕ → Prop) (b : ℕ) : Prop :=
  Valid b ∧ Below rank P b ∧ ¬Q P b

variable {P : ℕ → Prop} {b c m : ℕ}

theorem Failure.original (f : Failure P b) (inv : Inv P) : Below old P b := by
  by_contra no
  exact f.2.2 ((Row314CriticalHead.step inv b).mp (fun low => (no low).elim) f.2.1)

theorem Failure.active (f : Failure P b) (inv : Inv P) : Active old b :=
  ⟨f.1, P, inv, f.original inv, f.2.2⟩

/-- The old tariff is injective on active comparisons. Transport the
failed implication at the same predicate before using this fact. -/
theorem unique (inv : Inv P) (f : Failure P b) (g : Failure P c) : b = c := by
  apply original_distinct (f.active inv) (g.active inv)
  exact le_antisymm
    (le_of_not_gt (fun h => g.2.2 (f.original inv c g.1.1 g.1.2 h)))
    (le_of_not_gt (fun h => f.2.2 (g.original inv b f.1.1 f.1.2 h)))

private theorem valid_live (live : Live b) : Valid b := by
  have h := (live_facts live).1
  exact ⟨by omega, by omega⟩

private theorem payment (live : Live b) :
    Row314CertifiedBudgetRank.Supports rank b (rank b) ↔
    Path previous (previous b) b (9*b-1) :=
  (Row314BudgetRankFusion.budget_iff (W:=previous) (M:=fun c => ¬Live c)
    (b:=b) (x:=b) (not_not_intro live)).trans (supports_iff_path ..)

/-- Even an unordered second failure, if produced uniformly at this
caller, has exactly the strength of the original path obligation. -/
theorem propagate_iff (live : Live b) :
    (∀ R : ℕ → Prop, Inv R → Failure R b → ∃ d, Failure R d ∧ d ≠ b) ↔
    Path previous (previous b) b (9*b-1) := by
  refine Iff.trans ?_ (payment live)
  constructor
  · intro more R inv below
    by_contra bad
    have f : Failure R b := ⟨valid_live live, below, bad⟩
    obtain ⟨d,g,ne⟩ := more R inv f
    exact ne (unique inv g f)
  · intro pay R inv f
    exact (f.2.2 (pay R inv f.2.1)).elim

/-- Ordinary contacts in either orientation, with independent clocks. -/
def Anchored (b m : ℕ) : Prop :=
  (Meets b 1 ∧ Meets (9*b-1) m) ∨ (Meets b m ∧ Meets (9*b-1) 1)

/-- This bound also works if the interval is empty. -/
theorem component_bound (live : Live b) (mp : 0 < m) (touch : Anchored b m) :
    b ≤ previous b ∧ previous b < intervalCost * m := by
  obtain ⟨one,gap,_⟩ := live_facts live
  have le : 1 ≤ m := mp
  refine ⟨Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra one),
    lt_of_not_ge ?_⟩
  intro fit
  apply Row314ExternalFrontier.gap_iff.mp gap
  rcases touch with ⟨l,r⟩ | ⟨l,r⟩
  · refine ⟨1,m,of_meets l,of_meets r,Nat.one_pos,mp,?_⟩
    rw [max_eq_right le, ← Nat.mul_assoc]
    exact fit
  · refine ⟨m,1,of_meets l,of_meets r,mp,Nat.one_pos,?_⟩
    rw [max_eq_left le, ← Nat.mul_assoc]
    exact fit

private theorem active_of_anchor (live : Live b) (big : intervalCost ≤ previous b)
    (touch : Anchored b m) : Active old b := by
  apply (Row314CriticalHead.active_iff b).mpr
  refine ⟨valid_live live, ?_⟩
  by_contra no
  have join := (payment live).mp (by
    intro R inv below
    by_contra bad
    exact no ⟨R,inv,below,bad⟩)
  have l : Path previous (previous b) b 1 := by
    rcases touch with ⟨hit,_⟩ | ⟨_,hit⟩
    · exact of_meets hit
    · exact EqvGen.trans _ _ _ join (of_meets hit)
  have r : Path previous (previous b) (9*b-1) 1 :=
    EqvGen.trans _ _ _ (EqvGen.symm _ _ join) l
  apply Row314ExternalFrontier.gap_iff.mp (live_facts live).2.1
  refine ⟨1,1,l,r,Nat.one_pos,Nat.one_pos,?_⟩
  rw [max_self, Nat.mul_one]
  exact big

private theorem labels (inv : Inv P) (touch : Anchored b m) : Q P b ↔ (P 1 ↔ P m) := by
  have go {x y : ℕ} (meet : Meets x y) : P x ↔ P y :=
    Row314FundedBasin.label (W:=fun _ => 0) (B:=0) inv
      (fun d _ _ fee => (Nat.not_lt_zero 0 fee).elim) (of_meets meet)
  unfold Q
  rcases touch with ⟨l,r⟩ | ⟨l,r⟩
  · rw [go l,go r]
  · rw [go l,go r]
    exact iff_comm

/-- Without any Below assumption, an anchored Live comparison above the
interval threshold is cheapest at the old rank among all such contacts. -/
theorem cheapest (live : Live b) (big : intervalCost ≤ previous b)
    (touch : Anchored b m) (vc : Valid c) (other : Anchored c m) : old b ≤ old c := by
  obtain ⟨_,R,inv,below,bad⟩ := active_of_anchor live big touch
  exact le_of_not_gt (fun lt => bad ((labels inv touch).mpr
    ((labels inv other).mp (below c vc.1 vc.2 lt))))

theorem component_unique (lb : Live b) (lc : Live c)
    (bb : intervalCost ≤ previous b) (bc : intervalCost ≤ previous c)
    (tb : Anchored b m) (tc : Anchored c m) : b = c :=
  original_distinct (active_of_anchor lb bb tb) (active_of_anchor lc bc tc)
    (le_antisymm (cheapest lb bb tb (valid_live lc) tc) (cheapest lc bc tc (valid_live lb) tb))

#print axioms unique
#print axioms propagate_iff
#print axioms component_bound
#print axioms cheapest
#print axioms component_unique

end CollatzConjecture.Row314SingleFailure
