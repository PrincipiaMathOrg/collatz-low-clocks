import Collatz.Community.Ledger.Row314SparseForward
import Collatz.Community.Ledger.Row314JointCut

namespace CollatzConjecture.MinimumFourAddress
open Row314CriticalTransfer (Inv Same)
open Row314SparseForward (Four Pivot)
open private transport from Collatz.Community.Ledger.Row314SparseForward
open private same_inv from Collatz.Community.Ledger.Row314CriticalTransfer

private theorem pivot_of_first {P : ℕ → Prop} (inv : Inv P) {u : ℕ} (pos : 0<u)
    (apart : ¬Four P u) (prior : ∀ v, 0<v → v<u → Four P v) : Pivot P u := by
  refine ⟨⟨⟨pos,?_,?_⟩,?_⟩,apart,prior⟩
  · rintro ⟨q,eq⟩
    have qp : 0<q := by omega
    apply apart
    rw [eq]
    exact transport inv (fun _ hp => ForwardThreeTransfer.three_iff hp q qp)
      (prior (2*q) (by omega) (by omega))
  · intro t eq
    exact apart (ForwardOnE.merge_iff inv u t eq)
  rintro ⟨a,n,odd,crest,eq⟩
  have positive : 0<2^a*n := Nat.mul_pos (by positivity) (by omega)
  apply apart
  rw [eq]
  exact transport inv (fun _ hp => ForwardFreeHalving.rule_iff_half hp odd crest)
    (prior (2^a*n) positive (by omega))

/-- The least positive true label determines the exact least failed Four
comparison whenever the least label has address 64u-1. -/
theorem pivot_of_minimum {P : ℕ → Prop} (inv : Inv P) {u : ℕ} (pos : 0<u)
    (self : P (64*u-1)) (least : ∀ z, 0<z → P z → 64*u-1≤z) :
    Pivot P u := by
  have outside (z : ℕ) (zp : 0<z) (lt : z<64*u-1) : ¬P z :=
    fun hit => (Nat.not_le_of_gt lt) (least z zp hit)
  apply pivot_of_first inv pos
  · exact fun equal => outside (4*u-1) (by omega) (by omega) (equal.mpr self)
  · intro v vp smaller
    exact iff_of_false (outside (4*v-1) (by omega) (by omega))
      (outside (64*v-1) (by omega) (by omega))

/-- The predicate and both budgets are those of the original joint cut. -/
theorem barrier_pivot {U V : ℕ → ℕ} {b y m u : ℕ}
    (cut : Row314JointCut.Barrier U b V y m) (address : m=64*u-1) :
    Pivot (Same U b V y m) u := by
  have pos : 0<u := by have := cut.large; omega
  apply pivot_of_minimum (same_inv U V b y m) pos
  · simpa only [←address] using Row314JointCut.reflexive U b V y m
  · intro z zp hit
    simpa only [←address] using cut.least z zp hit

#print axioms pivot_of_minimum
#print axioms barrier_pivot
end CollatzConjecture.MinimumFourAddress
