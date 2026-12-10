import Collatz.Community.Ledger.SparseWallJointTransfer
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Both original labels on the exponent refinements

The paid representatives from the joint signed-wall construction both lie
in the interval supplied by the original sparse Below. The old symmetric
search already accepts these subprogressions and hence excludes them from
its historical Residual4. Ordinary pair reduction remains a separate
unconditional equivalence on the same parents.
-/

namespace CollatzConjecture.SparseWallJointBelow

open SparseWallJointTransfer (parent index PaidAt)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)
open TriplingPhysicalBitHorizonWords (itinerary)

theorem outside {m : ℕ} {l u : List Bool} (site : PaidAt m l u) :
    ¬TriplingFullHorizonResidual.Residual4 (parent m) := by
  have ix : parent m / 144=index m := by dsimp [parent];omega
  unfold TriplingFullHorizonResidual.Residual4 TriplingFullHorizonResidual.test4
  rw [ix]
  simp [TriplingSymmetricResidual.test,site.fixedSearch]

/-- Only the weak original paid interval is needed once the physical
ordinary paths have been supplied. -/
theorem from_wallet {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m : ℕ} {l u : List Bool} (site : PaidAt m l u)
    (wallet : ∀ x, 0<x → 196609*x ≤ parent m → (P x ↔ P 1)) :
    (P (parent m) ↔ P 1) ∧ (P (9*parent m-1) ↔ P 1) ∧ Q P (parent m) := by
  obtain ⟨y,z,yp,zp,cost,_,ly,uz,_⟩ := site.representatives
  have left := OneFamilyChainEndToEnd.label_iterate hp l.length y
  have right := OneFamilyChainEndToEnd.label_iterate hp u.length z
  rw [(itinerary ly).1] at left
  rw [(itinerary uz).1] at right
  have lo := left.symm.trans (wallet y yp ((Nat.mul_le_mul_left _ (le_max_left y z)).trans cost.le))
  have hi := right.symm.trans (wallet z zp ((Nat.mul_le_mul_left _ (le_max_right y z)).trans cost.le))
  exact ⟨lo,hi,lo.trans hi.symm⟩

theorem original_below {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m : ℕ} {l u : List Bool} (site : PaidAt m l u) (below : TriplingAgreementBelowWith V P (parent m)) :
    (P (parent m) ↔ P 1) ∧ (P (9*parent m-1) ↔ P 1) ∧ Q P (parent m) :=
  from_wallet hp site (fun _ => OneFamilyStepBridge.labels_of_sparse_below hp site.sparse below)

/-- At every ternary precision on the exponent, an entire cofinal
subprogression pays the original pair, at this exact original rank. -/
theorem every_prefix (s c N : ℕ) :
    let D:=36*(s+4)+332
    ∃ a>N, ∃ l u : List Bool, ∀ j, let m:=a+3^D*j
      m≡c [MOD 3^s] ∧ PaidAt m l u ∧ ¬TriplingFullHorizonResidual.Residual4 (parent m) ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) → TriplingAgreementBelowWith V P (parent m) →
        (P (parent m) ↔ P 1) ∧ (P (9*parent m-1) ↔ P 1) ∧ Q P (parent m) := by
  obtain ⟨a,large,l,u,_,all⟩ := SparseWallJointTransfer.every_prefix s c N
  exact ⟨a,large,l,u,fun j => ⟨(all j).1,(all j).2,outside (all j).2,
    fun _ inv below => original_below inv (all j).2 below⟩⟩

end CollatzConjecture.SparseWallJointBelow
