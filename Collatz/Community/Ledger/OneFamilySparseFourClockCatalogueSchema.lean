import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeSchema
import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparseFourClockCatalogue
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

open private coeff contact from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

abbrev Chart := OneFamilySparse16345IntervalCharge.Chart

def Port (b s a d x xs h : ℕ) : Prop :=
  0 < x ∧ 196609*x ≤ b ∧ 196609*xs ≤ s ∧ 2^4 ∣ d ∧
    2^h ∣ xs ∧ coeff x xs h = coeff a d 4

instance (b s a d x xs h : ℕ) : Decidable (Port b s a d x xs h) := by
  unfold Port
  infer_instance

def valid (c : Chart) : Bool :=
  decide (0 < c.b ∧ c.s = 2^c.two*3^c.three ∧
    Port c.b c.s c.b c.s c.x c.xs c.hx ∧
    Port c.b c.s (9*c.b-1) (9*c.s) c.y c.ys c.hy)


private theorem rank_floor (B : ℕ) : B ≤ V B := by unfold V rank; split <;> omega

/-- A verified affine port buys its label at the caller's original Sparse budget. -/
theorem paidPort {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b s a d x xs h j : ℕ) (ok : Port b s a d x xs h)
    (below : TriplingAgreementBelowWith V P (b+s*j)) : P (a+d*j) ↔ P 1 := by
  obtain ⟨pos,baseFee,strideFee,divA,divX,path⟩ := ok
  have same : shortcutStep^[4] (a+d*j) = shortcutStep^[h] (x+xs*j) :=
    contact divA divX path.symm j
  have cash : 196609*(x+xs*j) ≤ b+s*j := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add baseFee (Nat.mul_le_mul_right j strideFee)
  have funded := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (Nat.add_pos_left pos (xs*j)) (cash.trans (rank_floor _))
  exact (move (h:=4) (j:=h) (x:=a+d*j) (y:=x+xs*j) inv same).trans funded


#print axioms paidPort
end CollatzConjecture.OneFamilySparseFourClockCatalogue
