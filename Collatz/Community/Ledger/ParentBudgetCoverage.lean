import Collatz.Community.Ledger.ParentBudgetScreen
import Collatz.Community.Ledger.EveryHeightThreeCut

namespace CollatzConjecture.ParentBudgetCoverage
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open AllDyadicPhysicalGates (gate)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000

/-- The physical cutoff uses a five-halves upper endpoint on 224 and 314,
and a five-thirds upper endpoint on 303. -/
def denominator (b : ℕ) := if b%144=91 then 3 else 2

private theorem width {b : ℕ} (bottom : Bottom b) (large : 2^770 ≤ b) :
    2*((5*196609*b)/(denominator b))+1430 ≤ 196609*ScaledOuterTrajectories.top b := by
  rcases bottom with h224|h303|h314
  · let k:=b/288
    have eq : b=244+288*k := by dsimp [k];omega
    have reach:=ScaledOuterTrajectories.low224 k
    rw [←eq] at reach
    have phase : b%144≠91 := by omega
    have clk : ScaledOuterTrajectories.clock b=4 := by unfold ScaledOuterTrajectories.clock;exact ite_eq_right phase
    unfold denominator ScaledOuterTrajectories.top;rw [ite_eq_right phase,clk];omega
  · let i:=b/144
    have eq : b=91+144*i := by dsimp [i];omega
    have reach:=ScaledOuterTrajectories.low303 i
    rw [←eq] at reach
    have clk : ScaledOuterTrajectories.clock b=3 := by unfold ScaledOuterTrajectories.clock;exact ite_eq_left h303
    unfold denominator ScaledOuterTrajectories.top;rw [ite_eq_left h303,clk];omega
  · let k:=b/288
    have eq : b=82+288*k := by dsimp [k];omega
    have reach:=ScaledOuterTrajectories.low314 k
    rw [←eq] at reach
    have phase : b%144≠91 := by omega
    have clk : ScaledOuterTrajectories.clock b=4 := by unfold ScaledOuterTrajectories.clock;exact ite_eq_right phase
    unfold denominator ScaledOuterTrajectories.top;rw [ite_eq_right phase,clk];omega

/-- A successful 16-bit residue certificate cuts the actual current menu
strictly on the whole arithmetic class of original bottom callers. -/
theorem all {F : ℕ → Finset ℕ} (keep : ∀ b n,n∈ScaledResidualRecursion.frontier b →
    n%3456≠298 → n∈F b) {b : ℕ} (bottom : Bottom b) (large : 2^770 ≤ b)
    (ok : ParentBudgetScreen.wins (denominator b) 5 (b%65536)=true) :
    ((F b).filter fun k => k<196609*IndependentParentEndpoints.cap b) ⊂ F b := by
  have row : b%65536≠0 := by
    rcases bottom with h|h|h <;> omega
  have degree : denominator b=3 ∨ denominator b=2 := by unfold denominator;split <;> omega
  have opt:=ParentBudgetScreen.all_lifts (v:=b/65536) (by omega) (by omega : 0<b%65536) ok
  rw [Nat.mod_add_div] at opt
  let x:=5*196609*b/(denominator b)
  have fit : 196609*IndependentParentEndpoints.cap b ≤ x := by rcases degree with h|h <;> dsimp [x] <;> rw [h] at opt ⊢ <;> omega
  have low : gate 769<x := by unfold gate;dsimp [x];rcases degree with h|h <;> rw [h] <;> omega
  have wb:=cap_rank 1 b (by decide)
  rw [ThreeOriginalPrices.rank_bottom b bottom] at wb
  change W b ≤ 2097152000*b at wb
  have rank : W b ≤ ExactEvenGatePrice.rate*x := by
    apply wb.trans
    have pos : b ≤ x := by dsimp [x];rcases degree with h|h <;> rw [h] <;> omega
    exact Nat.mul_le_mul (by decide +kernel) pos
  obtain ⟨n,was,_,out⟩:=EveryHeightThreeCut.window keep low fit rank (width bottom large)
  exact (Finset.ssubset_iff_of_subset (filter_subset ..)).mpr ⟨n,was,out⟩

#print axioms width
#print axioms all
end CollatzConjecture.ParentBudgetCoverage
